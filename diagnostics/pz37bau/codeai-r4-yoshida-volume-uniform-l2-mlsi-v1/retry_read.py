#!/usr/bin/env python3
"""Retry only transient idempotent GET transport failures; never change evidence."""
import http.client
import runpy
import socket
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

DELAYS = (1, 3)
TRANSIENT = (http.client.RemoteDisconnected, ConnectionResetError,
             ConnectionAbortedError, BrokenPipeError, TimeoutError)

def transient(exc):
    if isinstance(exc, urllib.error.HTTPError):
        return False
    if isinstance(exc, urllib.error.URLError):
        return isinstance(exc.reason, TRANSIENT)
    return isinstance(exc, TRANSIENT)

def retry_get(open_once, request, data=None, timeout=socket._GLOBAL_DEFAULT_TIMEOUT,
              sleep=time.sleep):
    method = request.get_method() if isinstance(request, urllib.request.Request) else ("GET" if data is None else "POST")
    for attempt in range(len(DELAYS)+1):
        try:
            return open_once(request, data, timeout)
        except (OSError, http.client.HTTPException) as exc:
            if method != "GET" or data is not None or not transient(exc) or attempt == len(DELAYS):
                raise
            print("BAU_TRANSPORT_RETRY", type(exc).__name__, "attempt", attempt+1,
                  "delay", DELAYS[attempt], flush=True)
            sleep(DELAYS[attempt])

def self_test():
    req = urllib.request.Request("https://example.invalid")
    calls = []
    def once(r, data, timeout):
        assert r is req
        calls.append(r)
        if len(calls) < 3:
            raise http.client.RemoteDisconnected("synthetic")
        return b"exact"
    assert retry_get(once, req, sleep=lambda _: None) == b"exact" and len(calls)==3
    for err, request, expected in (
        (urllib.error.HTTPError(req.full_url,404,"synthetic",{},None), req, 1),
        (urllib.error.HTTPError(req.full_url,302,"synthetic",{},None), req, 1),
        (http.client.RemoteDisconnected("synthetic"), urllib.request.Request(req.full_url,method="POST"), 1),
        (http.client.RemoteDisconnected("synthetic"), req, 3)):
        n=[]
        def fail(r, data, timeout):
            n.append(r)
            raise err
        try:
            retry_get(fail, request, sleep=lambda _: None)
        except (OSError,http.client.HTTPException) as got:
            assert got is err and len(n)==expected
        else:
            raise AssertionError("failure was swallowed")
    print("BAU_TRANSPORT_RETRY_SELF_TEST_SUCCESS", flush=True)

if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        sys.exit(0)
    script=Path(sys.argv[1]).resolve()
    assert script.is_file() and script.is_relative_to(Path.cwd().resolve()/"diagnostics")
    assert script.name.startswith("audit_") and script.suffix==".py"
    original=urllib.request.OpenerDirector.open
    depth=0
    def open_with_retry(self, fullurl, data=None, timeout=socket._GLOBAL_DEFAULT_TIMEOUT):
        global depth
        if depth:
            return original(self,fullurl,data,timeout)
        depth+=1
        try:
            return retry_get(lambda u,d,t: original(self,u,d,t),fullurl,data,timeout)
        finally:
            depth-=1
    urllib.request.OpenerDirector.open=open_with_retry
    sys.argv=sys.argv[1:]
    sys.path.insert(0,str(script.parent))
    runpy.run_path(str(script),run_name="__main__")
