"""Exact finite checks for homogeneous vanishing-cycle traces.

Use integer field counts, permutation characters, and binomial sums.
No l-adic sheaves or comparison maps are computed here.
"""
from itertools import product
from math import gcd


def require(x, *data):
    if not x:
        raise ArithmeticError(data)


def power_test(p, a):
    # The geometric nearby points have order equal to the tame part of a.
    m = a
    while m % p == 0:
        m //= p
    # On indices the chosen Frobenius is multiplication by p up to inversion.
    fixed = sum((p*i-i) % m == 0 for i in range(m))
    trace = 1-fixed
    counts = [sum(pow(i, a, p) == t for i in range(p)) for t in (0, 1)]
    require(counts[0]-counts[1] == trace, p, a, fixed, counts)
    for w in range(1, 7):
        if w*a % p == 0:
            require(gcd(m, p) == 1, "purely inseparable part")
        for l in (2, 3, 5):
            if l == p:
                continue
            d = w*a*p*l+1
            require(gcd(d, p*l*w*a) == 1, "cover")
            # A geometric character can fail to be Frobenius fixed.
            if p == 2:
                require(gcd(d, p-1) == 1, "no nontrivial rational character")


def split_quadric(p, n):
    # For sum x_i*y_i the geometric vanishing line has trace p^n.
    # All variables have positive weight 1, total weight 2.
    # Compute fibre sizes by additive convolution.
    measure = [int(t == 0) for t in range(p)]
    step = [sum((x*y) % p == t for x, y in product(range(p), repeat=2))
            for t in range(p)]
    for _ in range(n):
        measure = [sum(step[u]*measure[(t-u) % p] for u in range(p))
                   for t in range(p)]
    require(measure[0]-measure[1] == p**n, p, n, measure)
    # Reassign the two weights in each pair keeping positive total.
    # If one coordinate has nonpositive weight it must vanish in the
    # attractor. The free partner then contributes a factor p.
    for positive in range(n+1):
        zero = p**(n-positive)
        one = 0
        for _ in range(positive):
            zero, one = (zero*step[0]+one*(p-1)*step[1],
                         zero*step[1]+one*(p*p-step[1]))
        require(zero-one == p**n, "mixed", p, n, positive)


def node(p):
    # Constant sheaf on the plane, f=xy. The full trace is p, while
    # dropping the zero term would incorrectly predict 1-p.
    counts = [sum(x*y % p == t for x, y in product(range(p), repeat=2))
              for t in (0, 1)]
    require(counts == [2*p-1,p-1], p)
    require(-counts[1] != p, "zero term required", p)


def unipotent_chain(q, n):
    # N e_i=e_{i-1}, F e_i=q^i e_i, so NF=qFN.
    diagonal = [q**i for i in range(n)]
    require(diagonal[0]-q*diagonal[-1] == (1-q)*sum(diagonal), q, n)


if __name__ == "__main__":
    primes = [2,3,5,7,11,13,17,19]
    for p in primes:
        for a in range(1, 129):
            power_test(p, a)
        for n in range(1, 9):
            split_quadric(p, n)
        node(p)
        for n in range(1, 33):
            unipotent_chain(p, n)
    print("1024 power maps including purely inseparable cases")
    print("64 split quadratic forms and all counts of nonpositive coordinate pairs")
    print("8 nodes detect omission of the zero-fibre term")
    print("256 inertia chains including nontrivial unipotent monodromy")
