"""Finite INV-52 regression. One fixed address trace, all cyclic offsets."""
from collections import Counter
from itertools import product


def scores(heads, size, width, cap):
    """Return (crossings, internal snapshots) by shift in linear counter work."""
    if min(size, width, cap) <= 0 or size % width:
        raise ValueError("require positive size, width and cap, with width dividing size")
    plus = [0] * (width + 1)
    minus = [0] * (width + 1)
    freq = [0] * (2 * size)
    load = 0
    last = None
    for h in heads:
        if not 0 <= h < size:
            raise ValueError("address outside RAM")
        freq[h] += 1
        freq[h + size] += 1
        load += h < width
        if last is not None and size != width:
            a, b = min(last, h), max(last, h)
            d = b - a
            if d > size - d:
                a, d = b, size - d
            u = a % width + 1
            v = u + min(d, width)
            # Prefix sum of these four marks gives the arc indicator.
            plus[0] += 1
            plus[u] += 1
            minus[min(width, v)] += 1
            minus[max(0, v - width)] += 1
        last = h

    cuts = [0] * width
    for s in range(size):
        cuts[s % width] += max(0, load - 1) // cap
        load += freq[s + width] - freq[s]
    out = []
    x = 0
    for r in range(width):
        x += plus[r] - minus[r]
        out.append((x, cuts[r]))
    return out


def direct(heads, size, width, cap):
    """Explicit owner table, no difference marks or rolling counts."""
    out = []
    for r in range(width):
        owner = {(r + start + j) % size: start
                 for start in range(0, size, width) for j in range(width)}
        route = [owner[h] for h in heads]
        x = sum(a != b for a, b in zip(route, route[1:]))
        k = sum(len(range(cap, n, cap)) for n in Counter(route).values())
        out.append((x, k))
    return out


def main():
    cases = 0
    for size in range(1, 9):
        for width in range(1, size + 1):
            if size % width:
                continue
            for n in range(5):
                for heads in product(range(size), repeat=n):
                    for cap in (1, 2, 4):
                        if scores(heads, size, width, cap) != direct(heads, size, width, cap):
                            raise AssertionError((heads, size, width, cap))
                        cases += 1
    print("INV-52 all shifts: PASS", cases, "finite cases")


if __name__ == "__main__":
    main()
