"""Exact supplementary checks for the finite calculations in multiplicities.tex.

Only the Python standard library is used. Rows of binary matrices and the
indices of free coordinate assignments are stored as nonnegative integers.
"""
from collections import Counter
from itertools import combinations, product
from math import prod


def demand(ok, context):
    if not ok:
        raise ArithmeticError(context)


def invertible(rows):
    basis = {}
    for x in rows:
        while x:
            top = x.bit_length()
            if top not in basis:
                basis[top] = x
                break
            x ^= basis[top]
        if not x:
            return False
    return True


def alternating(d, positions, bits):
    rows = [0]*d
    for pos, (i,j) in enumerate(positions):
        if bits >> pos & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows


def matching(rows, indices):
    if not indices:
        return 1
    i, *others = indices
    parity = 0
    for j in others:
        if rows[i] >> j & 1:
            parity ^= matching(rows, [a for a in others if a != j])
    return parity


def all_masks(k):
    """For each subset of free entries compute the full list of fiber sizes.

    At each step either keep a coordinate, or sum the sections at its two
    values. Every coordinate mask appears once and all its fibers are kept.
    """
    d = 2*k
    pairs = list(combinations(range(d), 2))
    values = []
    for word in range(1 << len(pairs)):
        rows = alternating(d, pairs, word)
        bit = int(invertible(rows))
        demand(bit == matching(rows, list(range(d))), ("matching", d, word))
        values.append(bit)
    perfect = sum(values)
    expected = 2**(k*(k-1))*prod(2**(2*i-1)-1 for i in range(1,k+1))
    demand(perfect == expected, "transitive orbit")
    n_masks = n_fibers = mixed = largest = largest_odd = 0
    sizes = set()

    def walk(counts, num, free):
        nonlocal n_masks, n_fibers, mixed, largest, largest_odd
        if num:
            walk(counts, num-1, free)
            step = 1 << (num-1)
            compressed = []
            for i in range(0, len(counts), 2*step):
                compressed.extend(a+b for a,b in
                                  zip(counts[i:i+step], counts[i+step:i+2*step]))
            walk(compressed, num-1, free+1)
            return
        n_masks += 1
        n_fibers += len(counts)
        demand(sum(counts) == perfect, "partition")
        distinct = set(counts)-{0}
        odd = {n for n in distinct if n % 2}
        if free >= k and odd:
            demand(free == k and all(n % 2 for n in counts), "uniform parity")
        if odd and distinct-odd:
            mixed += 1
            largest = max(largest, max(distinct))
        if odd:
            largest_odd = max(largest_odd, max(odd))
        sizes.update(distinct)

    walk(values, len(pairs), 0)
    demand(n_masks == 2**len(pairs) and n_fibers == 3**len(pairs), "coverage")
    if k >= 2:
        demand(largest == 2**(k-1) and largest_odd == 2**k-1, "sharpness")
        demand(set(range(1,2**k+1)) <= sizes, "all prescribed values")
    print(f"F2^{d}  {len(values)} forms, {perfect} perfect, {n_masks} masks,"
          f" {n_fibers} fibers, {mixed} mixed masks")
    print(f"  largest in mixed family {largest}, largest odd {largest_odd},"
          f" {len(sizes)} distinct nonzero counts")


def arrow(k, n, bottom_free):
    """Use first-zero positions, independently of the complement recursion."""
    if bottom_free:
        demand(n % 2 == 1, "odd prescription")
        payload = (n-1)//2
    else:
        payload = n
    # The first zero in x_i contributes weight 2^(k-2-i) to the
    # fixed-bottom count. With free bottom this weight doubles, and
    # the all-ones assignment contributes one success.
    fixed = [0] * k
    free = [(i,i+1) for i in range(k-1)]
    for i in range(1,k):
        fixed[i] |= 1 << i
    prefix = 0
    for i in range(k-1):
        weight = 1 << (k-2-i)
        value = int(payload >= weight)
        payload -= value*weight
        fixed[i] |= prefix ^ value
        prefix = value
    if bottom_free:
        demand(payload == 0, "payload")
        free.append((k-1,0))
    else:
        demand(payload in (0,1), "tail")
        fixed[k-1] |= prefix ^ payload
    return fixed, free


def individual(k, n):
    if n % 2:
        return arrow(k, n, True)
    if k == 2:
        if n == 2:
            return [1,2], [(0,1)]
        demand(n == 4, "base")
        return [1,0], [(0,1),(1,0),(1,1)]
    fixed, free = individual(k-1, n//2)
    return fixed + [1 << (k-1)], free + [(0,k-1)]


def count_box(k, box, compare_block):
    fixed, free = box
    demand(len(fixed) == k and len(free) == len(set(free)), "positions")
    demand(all(i < k and j < k and not (fixed[i] >> j & 1)
               for i,j in free), "free slots")
    rows = list(fixed)
    count = 0
    # Gray enumeration changes one position at a time.
    for u in range(1 << len(free)):
        if u:
            i,j = free[(u & -u).bit_length()-1]
            rows[i] ^= 1 << j
        good = invertible(rows)
        if compare_block:
            other = [sum(((row >> j) & 1) << i for i,row in enumerate(rows))
                     for j in range(k)]
            demand(invertible([x << k for x in rows]+other) == good, "block")
        count += good
    return count


def prescriptions():
    total = tests = 0
    for k in range(2,10):
        for mode, ns in (("same", range(2**(k-1)+1)),
                         ("odd", range(1,2**k,2)),
                         ("single", range(1,2**k+1))):
            positions = set()
            for n in ns:
                box = individual(k,n) if mode=="single" else arrow(k,n,mode=="odd")
                demand(count_box(k,box,k<=6) == n, (mode,k,n))
                positions.add(tuple(box[1]))
                tests += 1
                total += 1 << len(box[1])
            if mode != "single":
                demand(len(positions)==1, "parallel fibers")
    print(f"k=2..9  {tests} requested counts, {total} matrix assignments")


def cyclic_pairs():
    # Actual shift/diagonal operators on C^d. On the x-th basis vector
    # (a,b) moves the index by a, with phase exp(2 pi i s b x / d).
    from math import gcd
    tests = classes = 0
    for d in (2,3,4,5,6,8,9,10,12,15):
        units = [s for s in range(d) if gcd(s,d)==1]
        for s in units:
            words = list(product(range(d), repeat=2))
            for a,b in words:
                order = d//gcd(a,b,d)
                # Count eigenvalues by cycles of the monomial operator,
                # in units of a d^2-th root of unity.
                length = d//gcd(a,d)
                exponents = Counter()
                for root in range(gcd(a,d)):
                    phase = sum(s*b*((root+j*a)%d) for j in range(length)) % d
                    for i in range(length):
                        exponents[(phase+d*i)*(d//length)] += 1
                first = min(exponents)
                relative = Counter({(i-first)%(d*d):m for i,m in exponents.items()})
                demand(relative == Counter({j*d*d//order:d//order for j in range(order)}),
                       "projective spectra")
                tests += 1
            for (a,b),(u,v) in product(words,repeat=2):
                # Check the scalar commutator on every basis vector.
                comm = s*(b*u-v*a) % d
                for x in range(d):
                    lhs = s*(v*x + b*((x+u)%d))
                    rhs = s*(b*x + v*((x+a)%d))
                    demand((lhs-rhs)%d == comm, "commutator")
            # The character pairing with every element yields each
            # self twist exactly once.
            demand(len({(s*b%d, -s*a%d) for a,b in words}) == d*d, "dual")
        for t in range(d):
            # Test plane generated by (1,0),(0,t), including nonfree
            # proper subgroups. Count actual equality of restrictions.
            fibers = Counter((t*s)%d for s in units)
            sub = list(product(range(d),range(0,d,gcd(d,t))))
            for s in units:
                same = [r for r in units if all((s-r)*b%d==0 for _,b in sub)]
                demand(len(same)==fibers[t*s%d], "plane restrictions")
                classes += 1
    print(f"Cyclic pairs  {tests} exact projective spectra, {classes} restriction counts")


def walsh(k):
    # Full characters of all coordinate spaces through dimension k.
    for j in range(k+1):
        n = 1 << j
        for a in range(n):
            s = sum((-1)**(bin(a & b).count('1') % 2) for b in range(n))
            demand(s == (n if a==0 else 0), "Walsh orthogonality")
    cols = (0,1,2)
    table = [[(-1)**(bin(x & y).count('1') % 2) for y in cols] for x in range(4)]
    demand(table == [[1,1,1],[1,-1,1],[1,1,-1],[1,-1,-1]], "four rows")
    for z in product(range(-3,4), repeat=3):
        f = [sum(a*b for a,b in zip(row,z)) for row in table]
        demand(f[0]-f[1]-f[2]+f[3]==0, "omitted column")
        demand([sum(row[i]*v for row,v in zip(table,f)) for i in cols] ==
               [4*u for u in z], "inverse")
    print(f"Walsh orthogonality through dimension {k}, all 343 coefficient triples"
          " in the four-row test")


if __name__ == "__main__":
    for k in (1,2,3):
        all_masks(k)
    prescriptions()
    cyclic_pairs()
    walsh(10)
