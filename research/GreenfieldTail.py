"""Two-value terminal blocks for Greenfield and Greenfield, Conjecture 3."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def block(n, u):
    assert 0 <= u < n
    low = 3*n-2-u
    rows = [(i,i+n) for i in range(n)]
    rows.extend((i+n,(i+1)%n) for i in range(n))
    result = []
    center_seen = False
    for a,b in rows:
        s = a+b
        if s == 2*n-1:
            t = low-s + n*int(center_seen)
            center_seen = True
        elif s < 2*n-1:
            t = (low-s)%n+n
        else:
            t = (low-s)%n
        result.append((a,b,t))
    for column in zip(*result):
        assert sorted(column)==list(range(2*n))
    assert {sum(row) for row in result} == {low,low+n}
    return result


def tail(k, p, q):
    assert prime(p) and prime(q) and p < q and p > 2
    n = (q-p)//2
    offset = 3*(k-2*n)
    mean = 18*(k-n)
    assert offset >= 0 and p < mean < q
    rows = block(n, (mean-p-1)//2)
    out = [tuple(2*(offset+2*n*j+i)+1 for j,i in enumerate(row)) for row in rows]
    assert sorted(x for row in out for x in row) == list(range(2*offset+1,6*k,2))
    assert {sum(row) for row in out} == {p,q}
    return out


def bridge():
    # Each verified prime p covers real x in [128*p/129,p).
    x = 3280
    count = 0
    while x < 396738:
        p = next(y for y in range(129*x//128, x, -1) if prime(y))
        assert x < p and 128*p <= 129*x
        count += 1
        x = p
    print("intervals", count, "covered up to", x)


def build(limit):
    solved = {
        0: [],
        2: [(1,3,9), (5,7,11)],
        3: [(1,3,7), (5,9,15), (11,13,17)],
        4: [(1,3,7), (5,9,15), (11,13,19), (17,21,23)],
    }
    primes = {x for x in range(3,18*limit+1,2) if prime(x)}
    for k in range(2,limit+1):
        if k not in solved:
            p,q = next((p,p+d) for d in range(2,k+1,2) if k-d in solved
                       for p in range(18*k-10*d+1,18*k-9*d,2)
                       if p in primes and p+d in primes)
            solved[k] = solved[k-(q-p)] + tail(k,p,q)
            if k in (6,8):
                print("whole block", k, p, q)
        rows = solved[k]
        assert len(rows) == k
        assert sorted(x for row in rows for x in row) == list(range(1,6*k,2))
        assert all(prime(sum(row)) for row in rows)
    print("all partitions verified from 2 to",limit)


if __name__=="__main__":
    for n in range(1,101):
        for u in range(n):
            block(n,u)
    print("5050 parameter pairs passed")
    build(327)
    bridge()
