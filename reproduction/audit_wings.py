#!/usr/bin/env python3
"""Independent exact-arithmetic audit of the three wing estimates.

Run with Python 3.10+ or import main(). All data are embedded. Finite
decimals are rational numbers. No file access, Lean, or numerical libraries
are required. The analytic reductions, including the central denominator
bound 0.78 m, are hypotheses of this *numerical* audit. It checks their
scalar consequences and the coverage of the interval partitions.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial


def check(ok, where):
    if not ok:
        raise ArithmeticError("wing certificate failed at " + where)


def rows(n, width, text):
    data = tuple(tuple(map(Q, line.split())) for line in text.strip().splitlines())
    check(len(data) == n and all(len(row) == width for row in data),
          f"table shape, expected {n} by {width}")
    return data


# u endpoints, W minimum, S minimum, S/W minimum, p, beta, exp cap, sum E
CLOSE = rows(2, 9, """
0.86 1.2 12 10 0.778 2.07 0.54 0.315 0.3882
1.2  2   20 15 0.65  2.32 0.42 0.324 0.3429
""")

# u endpoints, amplitude/length coefficient, eta, exp(-108 eta) upper bound
NEAR_OUTER = rows(2, 5, """
0.86 1.65 3.67 0.161 0.000000029
1.65 2    1.92 0.148 0.000000115
""")

# U, V, S and 1000*d_i (i = 0,...,11)
GRID = rows(8, 15, """
2    2.04 0.7225 271 302 328 350 367 380 389 393 394 391 386 377
2.04 2.15 0.7225 280 311 336 357 373 384 390 392 390 385 376 365
2.15 2.4  0.7225 305 335 360 378 390 396 397 393 385 373 358 341
2.4  2.88 0.7225 361 391 413 425 428 424 413 397 376 352 326 298
2.88 3.66 0.7225 466 494 506 503 487 462 429 391 351 310 270 232
3.66 4.59 0.7225 620 636 626 595 549 493 432 370 311 257 209 167
4.59 5.64 0.469  758 747 701 631 547 459 374 297 231 176 132  97
5.64 6.5  0.311  855 813 732 627 515 408 312 232 169 120  84  57
""")

# p, v, d, C, sigma, E
MID_TRANSITION = rows(6, 6, """
0.38 0.43  0.0218  1.089 0.0950455 0.0766
0.43 0.5   0.02664 1.119 0.056353  0.0654
0.5  0.58  0.03349 1.157 0.0268922 0.0369
0.58 0.7   0.04107 1.221 0.0118603 0.0258
0.7  0.85  0.05113 1.313 0.0040017 0.0117
0.85 1.571 0.06034 1.863 0.00148   0.0295
""")

DEEP_TRANSITION = rows(3, 6, """
0.38 0.45 0.1337  1.097 0.060404  0.0737
0.45 0.55 0.17434 1.142 0.0257289 0.0467
0.55 0.7  0.22942 1.221 0.0080925 0.0236
""")

# i, lower bound on f2(i), upper bounds on exp(i) and exp(-i)
RECTANGLES = rows(4, 4, """
1 0.92  2.7184 0.3679
2 0.72  7.39   0.136
3 0.495 20.09  0.05
4 0.304 54.60  0.019
""")

# u endpoints (0 at the last right endpoint means infinity), R0, K,
# upper bound on exp(-u), d, sigma
FAR = rows(4, 7, """
2    2.1  51 0.505 0.1354 0.334 0.0000000402
2.1  2.5  43 0.55  0.1225 0.386 0.0000000622
2.5  3.35 32 0.638 0.0821 0.548 0.0000000244
3.35 0    21 0.787 0.0351 0.737 0.0000001907
""")

# For each of the 8 rows, first the 12 upper bounds on exp(X_i/2),
# then the 12 lower bounds on exp(Y_i/2). Units are 10^(-6).
GRID_EXP = rows(16, 12, """
1099052 1196557 1302711 1418284 1544110 1681099 1830241 1992615 2169394 2361856 2571393 2799519
2718273 2954502 3211260 3490332 3793656 4123340 4481675 4871151 5294474 5754585 6254682 6798239
1104663 1208190 1321420 1445262 1580709 1728851 1890876 2068086 2261904 2473886 2705735 2959312
2773186 3019215 3287071 3578690 3896181 4241839 4618162 5027872 5473930 5959562 6488276 7063897
1117523 1235054 1364945 1508498 1667148 1842483 2036259 2250414 2487092 2748662 3037741 3357223
2929984 3204577 3504905 3833380 4192638 4585566 5015318 5485346 5999425 6561682 7176633 7849216
1142635 1288317 1452573 1637772 1846582 2082016 2347466 2646761 2984214 3364692 3793680 4277362
3320106 3669285 4055187 4481675 4953017 5473930 6049629 6685874 7389033 8166145 9024986 9974152
1184651 1379813 1607126 1871888 2180268 2539450 2957806 3445082 4012633 4673684 5443638 6340436
4220683 4758806 5365539 6049629 6820938 7690586 8671111 9776651 11023143 12428559 14013161 15799795
1236770 1497435 1813037 2195156 2657812 3217978 3896205 4717378 5711622 6915416 8372923 10137618
6233867 7260850 8457021 9850251 11473006 13363097 15564567 18128712 21115281 24593864 28645518 33364651
1298376 1642327 2077394 2627714 3323818 4204327 5318090 6726898 8508913 10762998 13614211 17220734
9924406 12016094 14548632 17614932 21327493 25822520 31264929 37854391 45832662 55492451 67188157 81348874
1351114 1771386 2322388 3044781 3991880 5233581 6861520 8995841 11794056 15462673 20272439 26578314
16776800 21221121 26842783 33953671 42948297 54325677 68717026 86920768 109946842 139072725 175914309 222515552
""")

# p, v, c, q0, g1, g2, d, E, C, sigma, r1, r2, upper bound on exp(-q0)
BRIDGE = rows(11, 13, """
0.48 0.54 2 5.814 0.0941 0.0715 0.155 0.0436 1.137 0.03861941 0.4553 0.3924 0.00299
0.54 0.61 2 5.147 0.1159 0.0873 0.1859 0.0274 1.172 0.02018329 0.5109 0.4368 0.00582
0.61 0.7 2 4.485 0.1429 0.1062 0.2195 0.0182 1.221 0.00996676 0.5752 0.4865 0.01128
0.7 0.81 2 3.876 0.1793 0.1306 0.2594 0.0101 1.287 0.0043118 0.6568 0.5466 0.02074
0.81 0.96 2 3.27 0.2253 0.1596 0.2973 0.0067 1.387 0.00194538 0.7546 0.6134 0.03801
0.96 1.13 2 2.778 0.2888 0.1951 0.3445 0.0031 1.509 0.00072199 0.8842 0.6909 0.06217
1.13 1.36 2 2.308 0.3589 0.2261 0.3669 0.0029 1.689 0.00045107 1.0247 0.7563 0.09947
1.36 1.56 2 2.012 0.447 0.2472 0.4027 0.0014 1.853 0.00021269 1.2022 0.7999 0.13373
1.56 2.09 1.5 2 0.5153 0.395 0.4148 0.0034 2.317 0.00016497 1.3427 1.0972 0.13534
2.09 2.45 1 2 0.6516 0.6516 0.3471 0.0108 2.647 0.00068363 1.6375 1.6375 0.13534
2.45 3.15 1 2 0.7051 0.7051 0.3981 0.009 3.305 0.00023426 1.7598 1.7598 0.13534
""")

# l, q, K, A0, eta, bounds on exp(q/2), exp(-q/2), exp(-l), exp(-2l), exp(-3l)
# Upper, lower, upper, lower, upper respectively.
WINDOWS = rows(9, 10, """
0.86 1.02 0.95389 0.76052 0.161 1.66531 0.60048 0.42318 0.17905 0.07579
1.02 1.19 0.67965 0.63327 0.161 1.81305 0.55155 0.36061 0.13001 0.0469
1.19 1.36 0.50237 0.52955 0.161 1.97389 0.5066 0.30424 0.09254 0.02817
1.36 1.52 0.38751 0.44867 0.161 2.13829 0.46765 0.25668 0.06586 0.01692
1.52 1.65 0.31818 0.39266 0.161 2.2819 0.43822 0.21873 0.04782 0.01048
1.65 1.79 0.2602 0.34046 0.148 2.44735 0.40859 0.19206 0.03687 0.0071
1.79 1.89 0.22671 0.30762 0.148 2.57283 0.38866 0.16698 0.02786 0.00467
1.89 1.96 0.20639 0.28659 0.148 2.66447 0.3753 0.15109 0.02281 0.00346
1.96 2 0.19577 0.27524 0.148 2.7183 0.36786 0.14087 0.01983 0.00281
""")

# l, c, r, rho, i, j, K, C, eta, sigma, E
NEAR = rows(10, 11, """
0.86 1.2 10 0.778 0.6 0.75 0.3259 1.25 0.12536 0.2193793 0.1624
0.86 1.2 10 0.778 0.75 0.9 0.311 1.346 0.16639 0.1095755 0.0915
0.86 1.2 10 0.778 0.9 1.1 0.2953 1.487 0.20145 0.0513384 0.0665
0.86 1.2 10 0.778 1.1 1.35 0.2743 1.681 0.23728 0.0173602 0.0342
0.86 1.2 10 0.778 1.35 1.75 0.2494 2.016 0.26571 0.0041168 0.0172
0.86 1.2 10 0.778 1.75 3.66 0.2145 3.795 0.28227 0.0003763 0.0164
1.2 2 15 0.65 0.6 0.8 0.2915 1.281 0.11566 0.1232366 0.1667
1.2 2 15 0.65 0.8 1.1 0.2738 1.487 0.15698 0.0398858 0.1001
1.2 2 15 0.65 1.1 1.5 0.2459 1.803 0.19009 0.0079259 0.0358
1.2 2 15 0.65 1.5 2.62 0.2114 2.805 0.18416 0.0017618 0.0403
""")

SCALE_MIN = Q(21)       # M = m/u
ORDER_MIN = Q(108)
PI_LO, PI_HI = Q("3.14"), Q("3.142")
NEAR_END, CORE_END, DEEP_END = Q("0.6"), Q("0.38"), Q("0.7")
U0, U1, U2 = Q("0.86"), Q(2), Q("6.5")


@lru_cache(maxsize=None)
def exp_bounds(x):
    """Degree nine, with a two-sided tail bound, then a positive integer power.

    For |z| <= 1 the tail after z^9/9! is bounded by |z|^10 / 10!
    times 1/(1 - 1/11). We use the slightly larger 1/3000000.
    Choosing n >= 2|x| also gives useful precision near a tight endpoint.
    """
    check(isinstance(x, (Q, int)), "non-rational exponential argument")
    x = Q(x)
    n = max(1, ceil(2 * abs(x)))
    z = x / n
    polynomial = sum(z**j / factorial(j) for j in range(10))
    remainder = z**10 / 3000000
    lo, hi = polynomial - remainder, polynomial + remainder
    check(abs(z) <= 1 and 0 < lo <= hi, "Taylor domain or sign")
    return lo**n, hi**n


def upper(x, bound, where):
    check(exp_bounds(x)[1] <= bound, f"{where}, exp({x}) <= {bound}")


def lower(x, bound, where):
    check(bound <= exp_bounds(x)[0], f"{where}, {bound} <= exp({x})")


def pi_bounds():
    # Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    # The alternating series is below at 8 terms and above at 9 terms.
    def atan(x):
        low = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(8))
        return low, low + x**17 / 17

    a, b = atan(Q(1, 5))
    c, d = atan(Q(1, 239))
    check(PI_LO < 16*a - 4*d <= 16*b - 4*c < PI_HI, "Machin enclosure")


def cover(table, start, end, where):
    """Contiguous closed intervals, with an optional unbounded last interval."""
    check(bool(table) and table[0][0] == start, where + " left endpoint")
    for i, row in enumerate(table):
        l, r = row[:2]
        if i:
            check(table[i-1][1] == l, f"{where} gap or overlap before row {i+1}")
        if end is None and i == len(table) - 1:
            check(r == 0, where + " unbounded end")
        else:
            check(l < r, f"{where} reversed row {i+1}")
    if end is not None:
        check(table[-1][1] == end, where + " right endpoint")


def common():
    pi_bounds()
    check(Q(11, 10*factorial(10)) < Q(1, 3000000), "Taylor tail constant")
    check(0 < U0 < U1 < U2 and U0 <= ORDER_MIN/SCALE_MIN, "radial interval")
    # Each of two grids contributes at most M/(1/2) to the radial deficit.
    check((2*1765 - 1)/(2*SCALE_MIN) - 4*SCALE_MIN == Q(1, 42), "outer saddle sign")
    check(1/(2*SCALE_MIN) <= Q("0.025"), "amplitude angle")
    check(1 - Q("0.025")**2/2 >= Q("0.999"), "amplitude real part")
    check(1 + Q("0.025")**2 <= Q("1.01")**2, "amplitude imaginary part")
    # After multiplying the derivative of the log envelope error by
    # 1-z^2, it is z^2 * (3*0.85*(1-z^2) - 2).
    upper(-U0, Q("0.424"), "log envelope domain")
    check(3*Q("0.85")*(1-Q("0.424")**2) >= 2, "log envelope derivative")
    upper(-2*U1, Q("0.02"), "numerator cubic term")
    check(2 + Q("0.85")*Q("0.02") <= Q("2.02"), "large numerator constant")
    check(2*U2 <= 13 and 12 <= 13, "W <= 13 M")


def weight(x, w):
    return Q("0.999") - (x**6/18 + Q("1.01")*x**4/3)/w


def core(w, radius, gamma, target, where):
    # t^2 <= radius^2/w. Integrate P7(gamma*x^2) + B_w(x) - 1.
    check(0 < radius**2 < w and 1 <= 2*gamma*(1-radius**2/w),
          where + " Gaussian majorant for L")
    check(0 <= weight(radius, w) <= 1, where + " core weight")
    poly = sum((-gamma)**j * radius**(2*j+1) / ((2*j+1)*factorial(j))
               for j in range(8))
    integral = poly - Q("0.001")*radius - (radius**7/126 + Q("1.01")*radius**5/15)/w
    check(integral >= target, where + " integrated polynomial")
    return target


def gain(w, radius, c, beta, end, amp, sigma, base, target, where):
    check(0 < radius <= c and c**2 <= end**2*w and end <= 1,
          where + " integration endpoints")
    check(weight(c, w) >= 0 and beta > 0, where + " nonnegative extension")
    check(amp > 0 and amp**2 >= 1 + end**2, where + " amplitude")
    upper(-beta*c**2/2, sigma, where + " Gaussian tail")
    check(base - amp*sigma/(beta*c) >= target, where + " positive area")
    return target


def piece(p, v, d, C, sigma, E, K, r0, w_scale, where):
    # W <= w_scale * R, R >= r0. On this range R exp(-d R) decreases.
    check(0 <= p < v and C > 0 and C**2 >= 1 + v**2, where + " amplitude")
    check(r0 > 0 and K > 0 and 0 < w_scale <= K**2*r0, where + " square root")
    check(d*r0 >= 1, where + " monotone tail")
    upper(-d*r0, sigma, where + " local exponent")
    check((v-p)*K*C*r0*sigma <= E, where + " integrated error")
    return E


def outer(K, C, d, r0, sigma, w_scale, limit, where):
    # Both arc length and amplitude are <= C*R. Thus the power of R is 3.
    check(r0 > 0 and K > 0 and C > 0 and 0 < w_scale <= K**2*r0,
          where + " square root")
    check(d*r0 >= 3, where + " cubic tail monotonicity")
    upper(-d*r0, sigma, where + " exponent")
    check(K*C**2*r0**3*sigma <= limit, where + " long arc error")
    return limit


def near_wing():
    # In 0.15*V(n)-U(n), the coefficients of n^3,n^2,n are
    # a, -b, -c. Drop the b-parameter cube and use b <= m on deficits.
    a = Q("0.15")*Q(7, 3) - Q(1, 3)
    b = Q(1, 2) - Q("0.15")*Q(3, 2)
    c = (1-Q("0.15"))/6
    check(min(a, b, c) > 0 and a >= 2*b/ORDER_MIN + 2*c/ORDER_MIN**2,
          "square sum cancellation")
    check(Q("0.15")*4/12 == Q("0.05"), "relative cancellation")
    check(NEAR_END*U1 <= PI_LO and ORDER_MIN >= 1, "near arc order")
    cover(CLOSE, U0, U1, "near main ranges")
    base = core(Q(12), Q("1.5"), Q("0.62"), Q("0.96"), "near")
    gains, sums = [], []
    for n, (l, c, w, r, rho, p, beta, sigma, expected) in enumerate(CLOSE):
        tag = f"near range {n+1}"
        check(w >= 12 and min(r, rho) > 0, tag + " positive bounds")
        # W bound increases with s = u^2. After clearing the denominator
        # the S bound is a concave quadratic in s, so test both endpoints.
        for s in (l**2, c**2):
            W = Q(7, 3)*ORDER_MIN*s/(12 + 4*s)
            ratio = Q("0.85") - Q("0.05")*s
            check(W >= w and ratio >= rho and W*ratio >= r, tag + " spread")
        check(beta*(1+NEAR_END**2) <= rho*(1-c**2*NEAR_END**2/12), tag + " beta")
        gains.append(gain(w, Q("1.5"), p, beta, NEAR_END, Q("1.17"), sigma,
                          base, Q("0.56"), tag))
        bands = [row[4:] for row in NEAR if row[:4] == (l, c, r, rho)]
        check(len(bands) == (6, 4)[n], tag + " band count")
        cover(bands, NEAR_END, (Q("3.66"), Q("2.62"))[n], tag + " bands")
        check(bands[-1][1]*l >= PI_HI, tag + " clipped endpoint pi/u")
        total = Q(0)
        for j, (i, v, K, C, eta, s0, E) in enumerate(bands, 1):
            name = tag + f" band {j}"
            a0 = l**2*i**2/12
            bonus = ORDER_MIN*a0*(1-c**2/12)
            z = i**2*(1-c**2*i**2/24)**2
            check(0 <= a0 <= 3 and c**2*i**2 <= 24 and bonus >= 0, name + " domain")
            check(2*eta*(1+a0) <= z/(1+z), name + " decay")
            total += piece(i, v, eta, C, s0, E, K, r+bonus, 1/rho, name)
        check(total == expected <= Q("0.4"), tag + " sum")
        sums.append(total)

    cover(WINDOWS, U0, U1, "near long windows")
    cover(NEAR_OUTER, U0, U1, "near long arc cases")
    lower(Q("1.56"), Q("4.75"), "near tangent point")
    check((exp_bounds(Q(1, 2))[0]-exp_bounds(Q(-1, 2))[1])/2 >= Q("0.52"),
          "near sinh(1/2) lower bound")
    for j, (l, q, K, A, eta, x, y, z, v, w) in enumerate(WINDOWS, 1):
        name = f"near long window {j}"
        check(q >= 1 and 0 <= K <= 1 and l >= U0, name + " domain")
        upper(q/2, x, name)
        lower(-q/2, y, name)
        check(x >= y and K*((x-y)/2)**2 <= Q("0.52")**2, name + " shrink")
        upper(2*A, 1+Q("3.75")*K, name + " denominator")
        # The negative term needs a LOWER bound. Dropping -exp(-6*l)
        # from the cubic term only enlarges the numerator upper bound.
        upper(-l, z, name)
        lower(-2*l, v, name)
        upper(-3*l, w, name)
        check(2*(z-v)/l + Q("0.85")*w/(3*l) <= A-eta, name + " numerator")
        check(any(L <= l < q <= H and eta == d for L, H, _, d, _ in NEAR_OUTER),
              name + " outer decay selection")
    tail = Q(0)
    for l, q, C, eta, sigma in NEAR_OUTER:
        check(1/ORDER_MIN + PI_HI/l <= C, "near long length")
        tail = max(tail, outer(Q("0.137"), C, eta, ORDER_MIN, sigma, 2,
                               Q("0.09"), "near long arc"))
    check(max(sums) <= Q("0.4") <= Q("0.44"), "near rounded budget")
    result = min(gains) - Q("0.44") - tail
    check(result == Q("0.03") > 0, "near wing margin")
    print("Near    2 gains, 6+4 bands (0.3882, 0.3429), 9 windows, 2 outer cases")
    return result


def medium_grid():
    cover(GRID, U1, U2, "middle grid")
    # In a block, j = 1 + floor((i*m+h)/12) with 0 <= h < m.
    # Hence i/12 <= j/m <= (i+1)/12 + 1/108. The repeated list
    # assigns each point exactly 12 times. No integrality of m/12 is used.
    def rat(x, a):
        return (x/(a-1/a))**2

    check(len(GRID_EXP) == 2*len(GRID), "grid exponent count")
    for n, (L, H, S, *weights) in enumerate(GRID):
        name = f"grid row {n+1}"
        check(S > 0 and (Q("0.85")**2 <= S or PI_HI**2 <= S*L**2),
              name + " cap on z^2")
        cells = []
        for i, value in enumerate(weights):
            tag = name + f" cell {i+1}"
            x = H*(Q(i+1, 12) + 1/ORDER_MIN)
            y = L*(1 + Q(i, 12))
            A = GRID_EXP[2*n][i]/10**6
            B = GRID_EXP[2*n+1][i]/10**6
            check(0 < x < y and min(A, B) > 1, tag + " domain")
            # rat(x,a) decreases in a. Subtracting the second term
            # requires the opposite rounding direction.
            upper(x/2, A, tag + " X")
            lower(y/2, B, tag + " Y")
            d = value / 1000
            check(0 <= d <= rat(x, A)-rat(y, B), tag + " gap")
            cells.append((d, x))
        # The comparison polynomial is affine in s. Keep signed terms,
        # even when the crude estimate 1-X_i^2*s/12 becomes negative.
        for s in (Q(0), S):
            cost = sum(d*(1-x*x*s/12) for d, x in cells)/12
            check(cost >= Q("0.36")-Q("0.1")*s, name + f" endpoint {s}")
    check(CORE_END <= Q("0.48") <= PI_LO/U2 and PI_HI/U1 <= Q("1.571"),
          "middle clipped transition")
    check((Q("0.36")-Q("0.1")*CORE_END**2)/(1+CORE_END**2) >= 2*Q("0.15"),
          "middle beta")


def deep_bounds():
    upper(Q(-4), Q("0.02"), "deep envelope")
    check(Q("1.05")*Q("0.98")**2 >= 1, "deep f2 envelope")
    check(Q("1.02") <= 2*Q("0.53")*Q("0.98") and
          Q("0.53")*Q("1.05") <= Q("0.56"), "deep f3 envelope")
    upper(Q(-5), Q("0.007"), "deep cubic envelope")
    check(Q("0.56")*6**3*Q("0.007") <= Q("0.9"), "deep cubic constant")
    check(4 + 1/SCALE_MIN + Q("0.9")/Q("0.5") <= 6, "deep two grid sums")
    upper(-U2, Q("0.00151"), "deep numerator")
    check(Q("0.00151") <= Q("0.00153") and Q("0.16")*U2 >= 1,
          "deep tangent bound")
    check(Q("1.05")*U2**2*Q("0.00153") <= Q("0.068") and
          1-2*Q("0.16") == Q("0.68") and Q("0.068")/Q("0.68") == Q("0.1"),
          "deep quadratic exponential sum")
    check(Q("2.02")*Q("0.00151") <= Q("0.0031"), "deep unweighted sum")
    check(4 <= U2 and 1-1/SCALE_MIN >= Q(20, 21), "deep floor count")
    check(4*DEEP_END <= PI_LO and (4*DEEP_END)**2 <= 12,
          "deep sine domain and nonnegative damping")
    values = []
    for n, (i, v, A, B) in enumerate(RECTANGLES, 1):
        tag = f"deep rectangle {n}"
        check(i == n and v > 0, tag + " index and sign")
        upper(i, A, tag)
        upper(-i, B, tag)
        check(0 < v*(A+B-2) <= i**2, tag + " f2")
        values.append((i, v))
    check(Q(20, 21)*sum(v for _, v in values) >= Q("2.32") and
          Q(20, 21)*sum(v*i**2/12 for i, v in values) <= Q("1.05"),
          "deep affine envelope")
    check((Q("2.32")-Q("1.05")*CORE_END**2)/(1+CORE_END**2) >= Q("1.89"),
          "deep core denominator")
    check(Q("1.89")-Q("0.1") == Q("1.79") >= 12*Q("0.149"), "deep beta")
    check(PI_HI/U2 <= DEEP_END <= PI_LO, "deep bridge start")


def transitions():
    medium_grid()
    deep_bounds()
    check(2*ORDER_MIN == 216 and 12*SCALE_MIN == 252, "central weight minima")
    base = core(Q(216), Q(2), Q("0.51"), Q("1.16"), "middle/deep")
    mid_gain = gain(Q(216), Q(2), Q("3.72"), Q("0.15"), CORE_END,
                    Q("1.07"), Q("0.3543"), base, Q("0.48"), "middle")
    deep_gain = gain(Q(252), Q(2), Q("3.83"), Q("0.149"), CORE_END,
                     Q("1.07"), Q("0.3353"), base, Q("0.52"), "deep")
    cover(MID_TRANSITION, CORE_END, Q("1.571"), "middle transition")
    cover(DEEP_TRANSITION, CORE_END, DEEP_END, "deep transition")
    mid, deep = Q(0), Q(0)
    for i, (p, v, d, C, sigma, E) in enumerate(MID_TRANSITION, 1):
        name = f"middle transition {i}"
        check(0 <= p <= Q("0.85") and
              d <= p**2*(Q("0.36")-Q("0.1")*p**2)/(2*(1+p**2)),
              name + " decay")
        mid += piece(p, v, d, C, sigma, E, Q("0.137"), ORDER_MIN, 2, name)
    for i, (p, v, d, C, sigma, E) in enumerate(DEEP_TRANSITION, 1):
        name = f"deep transition {i}"
        check(d <= p**2*(Q("2.32")-Q("1.05")*p**2)/(2*(1+p**2))-Q("0.0031"),
              name + " decay")
        deep += piece(p, v, d, C, sigma, E, Q("0.756"), SCALE_MIN, 12, name)
    check(mid == Q("0.2459") <= Q("0.25"), "middle transition total")
    check(deep == Q("0.144") <= Q("0.15"), "deep transition total")
    print("Middle  8 x 12 cells, 192 one-sided exp bounds, 16 endpoints, 6 bands (0.2459)")
    print("Deep    4 rectangles, 2 exponential envelopes, 3 bands (0.144)")
    return mid_gain-Q("0.25"), deep_gain-Q("0.15")


def bridge():
    # On the last interval only t <= pi is needed, since c = 1 there.
    cover(BRIDGE, Q("0.48"), Q("3.15"), "bridge")
    check(DEEP_END >= BRIDGE[0][0] and BRIDGE[-1][1] >= PI_HI,
          "bridge clipping")
    caps = {Q(1): Q("0.522"), Q("1.5"): Q("0.823"), Q(2): Q("1.176")}
    for c, bound in caps.items():
        check((exp_bounds(c/2)[1]-exp_bounds(-c/2)[0])/2 <= bound,
              f"bridge sinh at {c}/2")
    total = Q(0)
    for i, (p, v, c, q, g1, g2, d, E, C, sigma, r1, r2, s) in enumerate(BRIDGE, 1):
        name = f"bridge row {i}"
        check(1 <= c <= U1 and (c == 1 or v*c <= PI_LO), name + " sine range")
        check(0 < q <= max(U1, PI_LO/v), name + " lower angle")
        check(0 <= g2 <= g1, name + " column weights")
        for length, ratio, g in ((Q(1), r1, g1), (c, r2, g2)):
            x = p*length/2
            check(0 <= ratio*caps[length] <= x - x**3/6, name + " column sine")
            upper(2*g, 1+ratio**2, name + " column loss")
        # floor(M) >= (1-1/21)*M and floor(cM) >= (c-1/21)*M.
        counted = (1-1/SCALE_MIN)*(g1-g2) + (c-1/SCALE_MIN)*g2
        check(counted == Q(20, 21)*g1 + (c-1)*g2, name + " floor adjustment")
        upper(-q, s, name + " shifted numerator")
        check(d <= counted - Q("2.02")*s, name + " decay")
        total += piece(p, v, d, C, sigma, E, Q("0.787"), SCALE_MIN, 13, name)
    check(total == Q("0.1366") <= Q("0.14"), "bridge sum")
    return Q("0.14")


def remote():
    cover(FAR, U1, None, "remote cases")
    check(1 - 1/SCALE_MIN >= Q("0.95") and (1+Q("0.95"))/2 >= Q("0.975"),
          "remote radius and first factor")
    check(Q("1.57")/SCALE_MIN <= Q("0.075") and 2*Q("1.57") <= PI_LO and
          Q("1.57")*(1-Q("0.075")**2/6) >= Q("1.56"), "remote sine")
    z = 4*Q("0.95")*Q("1.56")**2
    check(z/(1+z) >= Q("0.902") and Q("0.975")*Q("0.902") >= Q("0.879"),
          "remote harmonic")
    check(2+Q("2.02") == Q("4.02") and PI_HI + 1/SCALE_MIN <= Q("3.2"),
          "remote arc size")
    errors = []
    for i, (l, r, r0, K, s, d, sigma) in enumerate(FAR, 1):
        name = f"remote case {i}"
        check(r0 <= (max(SCALE_MIN, ORDER_MIN/r) if r else SCALE_MIN), name + " M minimum")
        upper(-l, s, name + " numerator")
        check(d <= Q("0.879") - Q("4.02")*s, name + " decay")
        errors.append(outer(K, Q("3.2"), d, r0, sigma, 13, Q("0.035"), name))
    # Exactly one applicable u case suffices, even at a shared endpoint.
    return max(errors)


def main():
    """Run every check. Return exact margins as a dict of Fractions."""
    if not __debug__:
        raise RuntimeError("Run without -O, -OO or PYTHONOPTIMIZE")
    common()
    near = near_wing()
    mid, deep = transitions()
    shared = bridge() + remote()
    check(shared == Q("0.175"), "shared error budget")
    check(mid - shared == Q("0.055") > 0, "middle wing margin")
    check(deep - shared == Q("0.195") > 0, "deep wing margin")
    print("Shared  11 bridge bands (0.1366), 4 alternative remote cases (each <= 0.035)")
    print("Scope   Exact scalar bounds and interval coverage, conditional on analytic lemmas")
    print("WINGS_OK  near >= 0.03, middle >= 0.055, deep >= 0.195")
    return {"near": near, "middle": mid - shared, "deep": deep - shared}


if __name__ == "__main__":
    main()
