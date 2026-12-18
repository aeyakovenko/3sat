"""One charge per cut group. Compare a difference array to explicit partitions."""
from itertools import accumulate

def all_shifts(s, width, groups):
    changes = [0] * (width + 1)
    volume = 0
    for x, targets in groups:
        left = right = 0
        for y in targets:
            d = (y - x) % s
            if d <= s - d:
                right = max(right, d)
            else:
                left = max(left, s - d)
        length = min(width, left + right)
        volume += length
        start = (x - left + 1) % width
        end = start + length
        changes[start] += 1
        changes[min(width, end)] -= 1
        if end > width:
            changes[0] += 1
            changes[end - width] -= 1
    return list(accumulate(changes[:-1])), volume

def test(s, width, groups):
    expected = []
    for r in range(width):
        owner = {}
        for bank in range(s // width):
            for j in range(width):
                owner[(r + bank * width + j) % s] = bank
        expected.append(sum(any(owner[x] != owner[y] for y in ys) for x, ys in groups))
    counts, mass = all_shifts(s, width, groups)
    assert expected == counts and sum(expected) == mass, (s, width, groups)
    return width

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    n = rows = 0
    for s in range(2, 11):
        for width in range(1, s // 2 + 1):
            if s % width:
                continue
            for x in range(s):
                for mask in range(1 << s):
                    targets = [i for i in range(s) if mask & (1 << i)]
                    rows += test(s, width, [(x, targets)])
                    n += 1
    demo = [(0, [1, 1, 1]), (1, [2]), (3, [0])]
    test(4, 2, demo)
    assert all_shifts(4, 2, demo) == ([2, 1], 3)
    assert all_shifts(4, 2, [(x, [y]) for x, ys in demo for y in ys]) == ([2, 3], 5)
    print('PASS', n, 'single groups,', rows, 'shift checks, plus reuse example')
