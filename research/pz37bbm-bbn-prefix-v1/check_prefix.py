"""Finite checks of BBM counting; these examples do not certify the infinite sum."""
from itertools import product, combinations
from math import comb, factorial
from fractions import Fraction

def require(ok):
    if not ok:
        raise ValueError("finite prefix check failed")

def run():
    layers = words = crossings = marked = 0
    for m in range(2, 6):
        alphabet = tuple(range(m))
        for k in range(1, m):
            # Path graph, source 0, target k. Separation radius k - 1.
            for n in range(7):
                patterns = {p for p in product(alphabet, repeat=k)
                            if p[0] == 0 and all(abs(x-y)==1 for x,y in zip(p,p[1:]))}
                require(len(patterns) <= 2**(k-1))
                totals = dict.fromkeys(patterns, 0)
                hits = witnesses = 0
                for w in product(alphabet, repeat=n):
                    words += 1
                    active = {0}
                    for x in w:
                        if x in active:
                            active.remove(x)
                            active.update(y for y in (x-1,x+1) if y in alphabet)
                    found = False
                    for slots in combinations(range(n), k):
                        p = tuple(w[i] for i in slots)
                        if p in totals:
                            totals[p] += 1
                            found = True
                            marked += 1
                    if k in active:
                        require(found)
                        hits += 1
                    witnesses += int(found)
                cap = comb(n,k)*m**(n-k) if n >= k else 0
                require(all(x == cap for x in totals.values()))
                require(hits <= witnesses <= len(patterns)*cap)
                if n >= k:
                    for t in (Fraction(0), Fraction(1,17), Fraction(3,2)):
                        require(cap*t**n/factorial(n) ==
                                t**k/factorial(k)*(m*t)**(n-k)/factorial(n-k))
                layers += 1
                crossings += hits
    print(dict(layers=layers, words=words, crossings=crossings, marked=marked))

if __name__ == "__main__":
    run()
