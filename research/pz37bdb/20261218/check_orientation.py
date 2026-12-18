"""Check the signed permutation action on one oriented unit square in Z^4.

This finite audit treats each link as a letter with a sign. It performs no
matrix sampling, measure calculation, or proof of reflection positivity.
"""
from collections import Counter
from itertools import combinations, permutations, product
import json

axes = tuple(range(4))
origin = (0, 0, 0, 0)

def step(x, i, amount=1):
    return tuple(y + (amount if j == i else 0) for j, y in enumerate(x))

def face(x, i, j):
    if i >= j:
        raise ValueError('axis pair must be increasing')
    return [(x, i, 1), (step(x, i), j, 1),
            (step(x, j), i, -1), (x, j, -1)]

def endpoints(letter):
    x, i, direction = letter
    pair = (x, step(x, i))
    return pair if direction == 1 else pair[::-1]

def transform(x, p, signs):
    out = [0] * 4
    for i in axes:
        out[p[i]] = x[i] * signs[i]
    return tuple(out)

def image(link, p, signs):
    x, i, d = link
    y = transform(x, p, signs)
    if signs[i] < 0:
        y = step(y, p[i], -1)
    return (y, p[i], d * signs[i])

def inverse_word(w):
    return [(x, i, -d) for x, i, d in reversed(w)]

def check(condition, detail):
    if not condition:
        raise ValueError(detail)

def audit():
    counts = Counter()
    classes = {}
    for p in permutations(axes):
        ip = tuple(p.index(i) for i in axes)
        for signs in product((-1, 1), repeat=4):
            invsigns = tuple(signs[ip[i]] for i in axes)
            counts['signed_permutations'] += 1
            parity = sum(p[i] > p[j] for i, j in combinations(axes, 2))
            if (parity + signs.count(-1)) % 2 == 0:
                counts['determinant_plus_one'] += 1
            for i, j in combinations(axes, 2):
                word = face(origin, i, j)
                moved = [image(a, p, signs) for a in word]
                for a, b in zip(word, moved):
                    check(endpoints(b) == tuple(transform(x, p, signs) for x in endpoints(a)),
                          ('orientation', p, signs, a))
                    check(image(b, ip, invsigns) == a, ('roundtrip', p, signs, a))
                    counts['edge_endpoint_and_roundtrip_checks'] += 1
                u, v = sorted([p[i], p[j]])
                y = origin
                for k in (i, j):
                    if signs[k] == -1:
                        y = step(y, p[k], -1)
                target = face(y, u, v)
                reversed_plane = signs[i] * signs[j] * (1 if p[i] < p[j] else -1) < 0
                if reversed_plane:
                    target = inverse_word(target)
                shifts = [k for k in axes if target[k:] + target[:k] == moved]
                check(len(shifts) == 1, ('cyclic word', p, signs, i, j))
                key = str((signs[i], signs[j], p[i] > p[j]))
                answer = dict(invert_word=reversed_plane, rotate_left=shifts[0])
                check(classes.setdefault(key, answer) == answer, ('inconsistent class', key))
                counts['face_words'] += 1
                counts['inverted_then_cyclic' if reversed_plane else 'cyclic'] += 1
    check(counts['signed_permutations'] == 384 and counts['face_words'] == 2304
          and len(classes) == 8, 'coverage')
    # Removing the time-link correction or the inversion must change the endpoints.
    p, signs = axes, (-1, 1, 1, 1)
    expected = tuple(transform(x, p, signs) for x in endpoints((origin, 0, 1)))
    for wrong in [(origin, 0, -1), (step(origin, 0, -1), 0, 1)]:
        check(endpoints(wrong) != expected, ('missed negative control', wrong))
        counts['wrong_time_edges_rejected'] += 1
    return dict(status='FINITE_ORIENTATION_CHECK_ONLY', counts=counts, classes=classes,
                key_order=['source_axis_i_sign', 'source_axis_j_sign', 'target_axes_swapped'])
if __name__ == '__main__':
    print(json.dumps(audit(), indent=2, sort_keys=True))
