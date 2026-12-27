#!/usr/bin/env python3
"""Exact independent integer checks for the revised Narayana manuscript. Python 3.10+."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import factorial
from pathlib import Path
import time


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


@lru_cache(None)
def box(a, b):
    # G(a,b) = G(a,b-1) + q^b G(a-1,b)
    if a == 0 or b == 0:
        return (1,)
    p, r = box(a, b-1), box(a-1, b)
    u = list(p) + [0]*a
    for i, v in enumerate(r):
        u[b+i] += v
    return tuple(u)


def rectangles():
    steps = []
    for a in range(8, 16):
        for b in range(8, 16):
            p = box(a, b)
            require(len(p) == a*b+1 and p == p[::-1] and p[0:2] == (1, 1), (a, b))
            steps.extend(p[k]-p[k-1] for k in range(2, a*b//2+1))
    require(len(steps) == 4160 and min(steps) == 1, "8..15 rectangles")
    print("RECTANGLES_OK: 64 rectangles, 4160 strict differences, minimum 1.")


def low():
    # Construct C^2/A as a truncated signed polynomial, without any word encoding.
    n = 1765
    h = [1]+[0]*(n-1)
    for j in range(2,109):
        for i in range(j,n):
            h[i] += h[i-j]
    c2 = [1]+[0]*(n-1)
    for j in range(110,n):
        for _ in range(2):
            for i in range(n-1,j-1,-1):
                h[i] -= h[i-j]
                c2[i] -= c2[i-j]
    require(h[1] == 0 and min(h[2:]) > 0 and h[0] == 1 and max(h) < 2**160, "low signs")
    p = h.copy()
    for j in range(108,1,-1):
        for i in range(n-1,j-1,-1):
            p[i] -= p[i-j]
    require(p == c2, "A H != C^2")
    print("LOW_OK: 1765 coefficients, only h[1] is zero. A H = C^2 mod q^1765.")
    print("h[0:12] =",h[:12], "h[1764] =",h[-1], "maximum bits =",max(h).bit_length())


def mass(m, a, b):
    f = factorial
    x, r = divmod(f(2*m)*f(a+b)*f(m+a+b), f(m)*f(a)*f(b)*f(m+a)*f(m+b))
    require(r == 0, (m, a, b, "non-integral mass"))
    return x


def tally():
    pairs = triples = steps = 0
    lo, hi = 10**9, 0
    for m in range(1,108):
        for a in range(1,max(63,m-1)+1):
            width = mass(m,a,a).bit_length()+1
            lo, hi = min(lo,width), max(hi,width)
            pairs += 1
            triples += a
            steps += a*(m*m//2) + a*a*(a+1)//2
    require((pairs,triples,steps,lo,hi)==(7687,289500,1206078026,4,499),"coverage")
    print("COUNT_OK:", pairs,"pairs,",triples,"triples,",steps,"steps, widths",lo,"to",hi)


def advance(z, num, den, w, mask, bits):
    # Work in Z / 2^bits.  1/(1-B^den) = product_{s>=0} (1+B^(den*2^s)).
    z = (z - (z << (w*num))) & mask
    shift = w*den
    while shift < bits:
        z = (z + (z << shift)) & mask
        shift *= 2
    return z


def lengths(L,w):
    mask = (1 << (L*w))-1
    rep = mask // ((1<<w)-1)
    high = rep << (w-1)
    return mask, high, high-rep


def check_m(m):
    # Fixed width for all a,b at this m, using the largest mass. P is
    # symmetric in a,b and its mass increases with either parameter.
    top = max(63,m-1)
    w = mass(m,top,top).bit_length()+1
    mid = m*m//2
    nmax = mid+top*top+1
    mask, high, bias = lengths(nmax,w)
    z0 = 1
    for j in range(1,m+1):
        z0 = advance(z0,m+j,j,w,mask,nmax*w)
    pairs = triples = steps = 0
    exceptions = []
    for a in range(1,top+1):
        n = mid+a*a+1
        bits = n*w
        rowmask = (1<<bits)-1
        z = z0 & rowmask
        pairs += 1
        for b in range(1,a+1):
            z = advance(z,a+b,b,w,rowmask,bits)
            z = advance(z,m+a+b,m+b,w,rowmask,bits)
            k = mid+a*b
            length = w*(k+1)
            # The bits below 'length' depend only on the low k+1 digits.
            guard = high & ((1 << length)-1)
            missing = guard & ~(z - (z<<w) + (bias & rowmask))
            if missing:
                require((m,a,b) == (3,1,1) and missing == 1 << (6*w-1), (m,a,b,"guard"))
                coeff = [(z >> (i*w)) & ((1<<w)-1) for i in range(k+1)]
                require(coeff == [1,2,3,5,7,7], coeff)
                exceptions.append((m,a,b,5))
            require((z & ((1<<w)-1)) == 1, (m,a,b,"constant"))
            triples += 1
            steps += k
    return m,pairs,triples,steps,exceptions


def full(jobs):
    start = time.monotonic()
    totals = [0,0,0]
    exceptions = []
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for m,p,t,s,e in pool.map(check_m,range(107,0,-1)):
            totals = [i+j for i,j in zip(totals,(p,t,s))]
            exceptions += e
            print(f"m={m:3}   {p:3} rows    {t:4} triples   {s:9} steps    {time.monotonic()-start:.1f}s",flush=True)
    require(totals == [7687,289500,1206078026] and exceptions == [(3,1,1,5)],(totals, exceptions))
    print("FULL_OK: counts",totals,"only equality (m,a,b,k)",exceptions[0])


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true", help="also check all finite differences")
    ap.add_argument("--jobs", type=int, default=2, help="workers in --full mode")
    args=ap.parse_args()
    require(args.jobs>=1,"jobs must be positive")
    rectangles()
    low()
    tally()
    if args.full:
        full(args.jobs)


if __name__ == "__main__":
    main()
