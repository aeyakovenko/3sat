"""Version groups (source, targets). Each remote target uses one slot.
One packet serves at most capacity slots in one group. No pooling across groups.
For address pricing pass distinct targets per group. Repeats count as extra slots.
"""
import itertools

def prices(size, width, groups, capacity):
    """All offsets, O(width + groups + slots) time and auxiliary words on word RAM."""
    if capacity < 1 or width < 1 or size < 2*width or size % width:
        raise ValueError("need b,L > 0, L dividing S and S >= 2L")
    events = [[] for _ in range(width)]
    counts = []
    for i, (x, targets) in enumerate(groups):
        if not 0 <= x < size:
            raise ValueError("invalid source")
        m = 0
        for y in targets:
            if not 0 <= y < size:
                raise ValueError("invalid target")
            m += x // width != y // width
            d = (y - x) % size
            if d == 0 or min(d, size-d) >= width:
                continue
            start, end = (x, y) if d < width else (y, x)
            for r, delta in (((start+1) % width, 1), ((end+1) % width, -1)):
                if r:  # offset zero already accounted for directly
                    events[r].append((i, delta))
        counts.append(m)
    def charge(m):
        return (m + capacity - 1) // capacity
    total = sum(map(charge, counts))
    ans = []
    for bucket in events:
        for i, delta in bucket:
            old = counts[i]
            counts[i] += delta
            total += charge(counts[i]) - charge(old)
        ans.append(total)
    return ans

def direct(s, width, groups, b):
    result = []
    for r in range(width):
        bank = {}
        for j in range(s//width):
            for k in range(width):
                bank[(r+j*width+k) % s] = j
        total = 0
        for x, ys in groups:
            remote = [y for y in ys if bank[y] != bank[x]]
            total += len(range(0, len(remote), b))
        result.append(total)
    return result

def realize(z):
    n = len(z)
    s = 2*((n+4)//2)
    coeff = [0]*(n+1)
    g = []
    for m in range(n, 0, -1):
        coeff[m] = z[m-1] - sum(coeff[m+m::m])
        special = s-1 if coeff[m] > 0 else 1
        for _ in range(abs(coeff[m])):
            g.append((0, [special, *range(2,m+2)]))
    return s, g

def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    cases = entries = 0
    for s in range(2,11):
        for w in range(1, s//2+1):
            if s % w:
                continue
            for x in range(s):
                for mask in range(1 << s):
                    ys = [y for y in range(s) if mask >> y & 1]
                    gs = [(x, ys)]
                    for b in range(1, max(1,len(ys))+1):
                        actual = prices(s,w,gs,b)
                        assert actual == direct(s,w,gs,b)
                        cases += 1
                        entries += w
    print('single-group capacity cases',cases,'shift checks',entries)
    seen = checks = 0
    for n in range(9):
        for z in itertools.product((-1,0,1), repeat=n):
            s, gs = realize(z)
            assert all(len(set(ys)) == len(ys) and all(0 < y < s for y in ys) for x,ys in gs)
            for b, goal in enumerate((*z,0,0),1):
                u,v = direct(s,2,gs,b)
                assert [u,v] == prices(s,2,gs,b) and u-v == goal
                checks += 1
            seen += 1
    print('target sequences',seen,'capacity checks',checks)
    s,gs = realize([-1,1,-1])
    assert (s,gs) == (6,[(0,[1,2,3,4]),(0,[5,2,3]),(0,[1,2])])
    demo = [prices(s,2,gs,b) for b in range(1,5)]
    assert demo == [[7,8],[5,4],[3,4],[3,3]]
    print('example',demo)
    for b in range(1,16):
        g = [(4, [5,5,8,9,11]),(0,[11,1,2,2,4]),(9,[])]
        assert prices(12,4,g,b) == direct(12,4,g,b)
    print('PASS')
if __name__ == '__main__':
    main()
