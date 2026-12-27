"""Exact checks for the constants in 中心与近翼, sections 1–5.

Run with Python 3.10+ (including python -O). No input files, network, Lean,
or third-party packages are needed. Importing the module does not run main().

The analytic reductions (e.g. positivity of the integral measure, convexity,
and integration by parts) are those in the proof. This script checks the
algebraic identities indicated below and the numerical implications of those
reductions. It does not approximate the contour by quadrature.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial


M = 108                       # smallest m, not the auxiliary wing scale m/u
V = 18                        # smallest v
U = Q("0.86")
Z = Q("0.23")
T = Q("1.3")
T_THIN = Q("1.6")
U_THIN = Q("0.2")
PI_LO, PI_HI = Q("3.1415"), Q("3.1416")
ROOT, INV = Q("0.079"), Q("1.34")
GAUSS = Q("0.315")


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def ceil_decimal(x, digits=8):
    """Upward rounding for displaying nonnegative upper bounds only."""
    require(x >= 0, "negative display value")
    scale = 10**digits
    whole, frac = divmod(-((-x.numerator * scale) // x.denominator), scale)
    return f"{whole}.{frac:0{digits}d}"


def atan_inverse(n):
    """The first eight terms end with a negative term, the ninth is positive."""
    require(n >= 2, "atan range")
    lower = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(8))
    return lower, lower + Q(1, 17*n**17)


@lru_cache(maxsize=None)
def exp_bounds(x):
    """Enclose exp(x) by rational Taylor bounds with a positive lower base.

    With |z| <= 1 the absolute tail from degree 10 on is at most
    |z|^10 / 10! * (1 - 1/11)^(-1) <= z^10 / 3000000. We use |z| <= 1/2
    for extra precision. Raising both bounds to the nth power is then safe.
    """
    require(isinstance(x, (int, Q)), "exp requires an exact argument")
    x = Q(x)
    n = max(1, -((-2*abs(x.numerator)) // x.denominator))
    z = x / n
    require(2*abs(z) <= 1, "exp subdivision")
    p = sum(z**j / factorial(j) for j in range(10))
    err = z**10 / 3000000
    require(0 < p-err <= p+err, "exp lower base")
    return (p-err)**n, (p+err)**n


def exp_lo(x):
    return exp_bounds(x)[0]


def exp_hi(x):
    return exp_bounds(x)[1]


def sinh_hi(x):
    # The exponential being subtracted must be rounded down.
    return (exp_hi(x) - exp_lo(-x)) / 2


def cosh_hi(x):
    return (exp_hi(x) + exp_hi(-x)) / 2


def decaying_cap(power, rate, start, cap):
    """For x >= start, x^power exp(-rate*x) <= start^power * cap."""
    require(start > 0 and 0 < power <= rate*start, f"decay at {rate}")
    require(exp_hi(-rate*start) <= cap, f"exponential cap at {rate}")
    return start**power * cap


def check_parameters():
    # Machin's formula: tan(2a) = 5/12, tan(4a) = 120/119 for a=atan(1/5).
    # Subtracting atan(1/239) gives tangent 1 in the first quadrant.
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    t = Q(1, 5)
    t = 2*t / (1-t*t)
    t = 2*t / (1-t*t)
    require((239*t-1) / (239+t) == 1 and 0 < 4*a-d < 4*b < 1, "Machin")
    require(PI_LO < 16*a-4*d < 16*b-4*c < PI_HI, "pi bounds")
    require(Q(11, 10*factorial(10)) <= Q(1, 3000000), "Taylor tail")

    # Sections 1–3. In units of 1/m the differences of the endpoints
    # recover D. The difference of their squares gives 12*m^2*v.
    # After subtraction each summand is affine in j. Splitting at j=b,
    # both sums are polynomials of multidegree <= (3,2,2) in (m,a,b).
    for m, a, b in product(range(6, 10), range(3, 6), range(1, 4)):
        pairs = [(j, m+j+(a if j <= b else 0)) for j in range(1, m+1)]
        pairs += [(j, a+j) for j in range(1, b+1)]
        degree = m*m+2*a*b
        require(sum(y-x for x, y in pairs) == degree, "centering degree")
        variance = 2*m**3 + m**2 + 2*a*b*(m+a+b+1)
        require(sum(y*y-x*x for x, y in pairs) == variance, "variance identity")
        A, B = Q(a, m), Q(b, m)
        v = Q(m, 6)*(1+A*B*(1+A+B)) + (1+2*A*B)/12
        require(12*m*m*v == variance, "normalized variance")
    # Endpoints and the moments of a single pair (x,y).
    require((3/(2*PI_LO))**2 <= Z and Z*T_THIN**2 < 1, "safe window")
    require(4*6 == 24 and 2*16*90 == 2880, "pair moment denominators")
    require(Q(1**2+3**2, 2880) <= Q(1, 12*24), "first moment")
    require(Q(M, 6) >= V, "variance lower bound")
    # (1+2AB)/(24m) <= 3/(24*108), and (1+A+B)/12 <= 1/4.
    require(Q(1, 12) + Q(3, 24*M) <= Q("0.085"), "variance constant")
    require(Q(3, 12) == Q(1, 4) and Q("0.085")+Q(1, 4) <= Q("0.335"),
            "variance slope")
    require(2*Q("0.335") <= Q("0.67"), "variance upper bound")
    require(2*Q("0.67") <= INV and Q("0.67") <= ROOT**2*M, "bounds (4)")
    require(U*(1-U**2/6) > Q("0.75"), "central saddle")
    # 1-AB(3-A-B) = (1-B)^2 + B(1-A)(2-A-B) >= 0 on the unit square.
    # Both sides have degree at most two in each variable. Exact interpolation
    # on a 3x3 grid checks the identity, without sampling a real inequality.
    for a, b in product(range(3), repeat=2):
        require(1-a*b*(3-a-b) == (1-b)**2+b*(1-a)*(2-a-b), "old middle")
    require(U < Q(M, 21) and Q(2*1765-1, 42)-4*21 == Q(1, 42),
            "outer saddle at k=1765")


def check_box():
    # RationalPart.lean. The two boxes must be kept separate.
    p_max, h_max = Q("0.171"), Q("0.59")
    h_main, p_thin = Q("0.39"), Q("0.01")
    require(Z*U**2 <= p_max and Z*T**2 <= h_main, "main box")
    require(Z*U_THIN**2 <= p_thin and Z*T_THIN**2 <= h_max, "thin box")
    require(max(3*p_max+h_main, 3*p_thin+h_max) <= 1, "r numerator")
    require(2*p_max+h_max <= 2 and h_max < 1, "i numerator and denominator")

    # Clear all denominators before testing the three polynomial identities.
    # Degrees are at most (4,2) in (p,h), so 5 x 3 exact evaluations suffice.
    for p, h in product(range(5), range(3)):
        j = (1+p-h)**2 + 4*p*h
        require(((p-h)+(p+h)**2)*(1+p)-p*j == -h*(1-3*p-h), "real part")
        require((1+p)**2-j == h*(2-2*p-h), "phase after subtraction")
        diff = 15*p**2 + 17*p**3 + 6*p**4 + (1-12*p-2*p**2+12*p**3)*h
        diff -= (1-5*p-6*p**2)*h**2
        require(1-3*p-h-(1-6*p)*(1+p)*j == diff, "r polynomial")

    # For 6p < 1, (1-5p-6p^2)=(1-6p)(1+p) >= 0. Use h^2 <= cap*h.
    for cap, intercept, slope in ((h_main, Q("0.61"), Q("10.05")),
                                  (h_max, Q("0.41"), Q("9.05"))):
        require(1-cap == intercept and 12-5*cap == slope and 6*cap-2 >= 0,
                "box linear lower bound")
    require(Q("0.41")-Q("9.05")*p_thin >= 0, "thin linear lower bound")
    # If 0.61-10.05p < 0 use h=0.39, p^3 >= 0.03p-0.002 from
    # (p-0.1)^2(p+0.2) >= 0. Subtract 15(p-0.114)^2 from the result.
    x = Q("0.114")
    require(3*Q("0.1")**2 == Q("0.03") and 2*Q("0.1")**3 == Q("0.002"),
            "cubic tangent")
    require(17*Q("0.03")-h_main*Q("10.05")+30*x >= 0, "square residual slope")
    require(h_main*Q("0.61")-17*Q("0.002")-15*x*x >= 0, "square residual constant")


def check_main_arc():
    # LocalBounds, Pointwise, Moments and Edge. Monotonicity in t lets us
    # use the right endpoint in each phase estimate from (6).
    require(GAUSS <= (1-U**2/2)/2, "Gaussian decay")
    for t, coefficient in ((1, Q("0.29")), (T, Q("0.45")), (T_THIN, Q(1))):
        require(1 <= 6*coefficient*(1-Z*t*t)**2, f"phase at {t}")
    small = Q("0.008")
    require(1 <= T_THIN <= 2*M*small, "small prefactor arguments")
    require(cosh_hi(small) <= Q("1.005") <= Q("1.01"), "sinh and cosh")
    require(1-small**2/2 >= Q("0.99"), "cos lower bound")
    require(Q("0.29")*U <= Q("0.25"), "quadratic phase")
    require(Q("1.01")/2 <= Q("0.51") and Q("1.01")*Q("0.29") <= Q("0.30"),
            "trigonometric error")
    require(1 <= 2*Q("0.51")*(1-Z/V), "X on [0,1/sqrt(v)]")
    require(Q("0.99")*exp_lo(Q("-0.51")) >= Q("0.59"), "positive core")
    moment0 = Q("1.58")
    require(PI_HI <= 4*GAUSS*moment0**2, "zeroth moment")
    require(2*GAUSS == Q("0.63"), "moment recursion")
    moment4 = 3*moment0/(2*GAUSS)**2
    moment6 = 5*moment4/(2*GAUSS)
    cost = Q("0.51")*Q("0.25")**2*moment6 + Q("0.30")*moment4
    require(cost <= Q("6.61"), "integrated error")
    require(Q("0.59")-Q("6.61")/V >= Q("0.22"), "inner gain")

    require(Q("1.01")*Q("0.45")*T**4 <= Q("1.31"), "edge coefficient")
    require(Q("1.01")/V + Q("1.31") <= Q("1.37"), "edge linear bound")
    require(V <= Q("4.25")**2 and GAUSS*V >= Q(1, 2), "sqrt(v) decay")
    require(exp_hi(-GAUSS*V) <= Q("0.00345"), "edge exponential")
    edge = Q("1.37")*Q("4.25")*Q("0.00345")/(2*GAUSS)
    require(edge <= Q("0.034") and Q("0.22")-Q("0.034") >= Q("0.18"),
            "first leg")
    return cost, edge


def check_second():
    # Shift.lean, (7). Multidegrees <= (3,4,1) after clearing denominators.
    for s, u, z in product(range(4), range(5), range(2)):
        left = (s*s-u*u)*(1+z*u*u)-2*u*(s-u)*(1+z*s*s)
        require(left == (s-u)**2*(1-z*u*(u+2*s)), "real-axis shift")
    require(Q("1.005")**2 + PI_HI**2 <= 4**2, "short prefactor")
    # Second.lean and JoinConstants.lean. The logarithmic gap reduces to a
    # convex sum of two exponentials on [0,1]. Use upper bounds for BOTH.
    rows = (
        (U, T, Q("1.35"), Q("1.69"), Q("0.044"), Q("0.081"), Q("0.083")),
        (U_THIN, T_THIN, Q("6.9"), Q("2.56"), Q("0.1"), Q("0.2"), Q("0.2")),
    )
    for u, t, q, lam, a, b, gap in rows:
        x = t/2
        require(q*sinh_hi(u/2) <= x-x**3/6, f"ratio at {u}, {t}")
        require(t*t == lam and Q(1, 4) <= exp_lo(-lam/4), "past the first sine zero")
        for j in (0, 1):
            g = a+b*j
            cost = exp_hi(2*g) + q*q*exp_hi(2*g-lam*(1+2*j)/12)
            require(cost <= 1+q*q, f"gap endpoint at u={u}, x={j}")
        require(a+b/2 >= gap and b >= 0, "sum of linear gaps")

    # TailBudget.lean. These are alternative pointwise estimates, not a sum.
    require(1/U_THIN <= 5, "wide reciprocal")
    wide = 4*5*ROOT*decaying_cap(1, Q("0.083"), M, Q("0.000128"))
    thin = 4*INV*ROOT*decaying_cap(3, Q("0.2"), M, Q("0.00000000042"))
    require((1-U_THIN**2/2)/2 >= Q("0.49") and Q("0.49")*T**2 >= Q("0.82"),
            "narrow decay")
    require(Q("1.01")*T_THIN**4 <= Q("6.7"), "narrow phase error")
    require(1 <= Q("0.24")**2*V and Q("1.01")/V+Q("6.7") <= 7, "narrow factors")
    narrow = 7*Q("0.24")*decaying_cap(2, Q("0.82"), V, Q("0.00000039"))
    require(max(wide, thin, narrow) <= Q("0.025"), "second leg pointwise")
    require(T < T_THIN < PI_LO and PI_HI-T < 2 and 2*Q("0.025") <= Q("0.05"),
            "second leg length")
    return wide, thin, narrow


def check_third():
    # Third.lean. For the leading third sin(pi/6)=1/2, for the rest
    # sin(pi/2)=1. In a denominator use the LOWER bound on pi.
    require(Q("2.9")*sinh_hi(Q(1, 6)) <= Q(1, 2), "first third ratio")
    require(Q("1.9")*sinh_hi(Q(1, 2)) <= 1, "remaining ratio")
    require(Q(1, 2) <= 2/PI_HI and 2/(PI_LO*Q(4, 3)) <= Q(1, 2),
            "ordinary ratio caps")
    for q, ratio, gain in ((Q("2.9"), 2/PI_LO, Q("0.379")),
                           (Q("1.9"), Q(1, 2), Q("0.442")),
                           (Q("2.9"), Q("0.4"), Q("0.68"))):
        require(exp_hi(2*gain)*(1+(q*ratio)**2) <= 1+q**2, f"pi gap {gain}")
    require(Q("0.442")-(Q("0.442")-Q("0.379"))/3 >= Q("0.421"), "ordinary loss")
    require(Q("0.421")-Q("0.085")-Q("0.6")/4 >= Q("0.17"), "AB <= 0.6")
    # AB >= 0.6 forces both A,B >= 0.6. The two linear comparisons
    # pi*|y/2-1| <= 0.4 y only need endpoints on either side of y=2.
    require(Q("0.6") >= Q(1, 3) and 1+Q("0.6") >= Q("1.6"), "boosted block")
    for y in (Q("1.6"), Q(2), Q("2.5")):
        require(PI_HI*abs(y/2-1) <= Q("0.4")*y, f"boosted sine at y={y}")
    require(1 <= Q("0.4")*Q("2.5"), "boosted sine for y >= 2.5")
    extra = Q("0.68")-Q("0.442")
    # floor(m/3)/m >= (1-2/m)/3 >= (1-2/108)/3.
    require(extra == Q("0.238") and Q("0.442")+extra*Q(M-2, 3*M) >= Q("0.51"),
            "boosted loss")
    require(Q("0.51")-Q("0.335") >= Q("0.17"), "AB >= 0.6")


def check_denominator():
    # Head.lean. The stronger head ratio uses sin(pi/3)=sqrt(3)/2.
    q, high = Q("1.9"), Q("2.54")
    require(0 < 2*high*sinh_hi(Q(1, 3)) <= Q("1.73") and Q("1.73")**2 <= 3,
            "strong head ratio")
    gain = Q("0.24")
    e = exp_hi(2*gain)
    require(e*(1+q*q) <= 1+high**2 and e*q*q <= high**2, "head gain, r >= 1")
    # n >= h-1 and floor(2n/3) >= (2n-2)/3.
    bonus, rounding = Q("0.16"), Q("0.32")
    require(2*gain/3 == bonus and 4*gain/3 == rounding, "head rounding")

    # HeadFunction.lean. Lower bounds on logarithms use upper bounds on exp,
    # and upper bounds on logarithms use lower bounds on exp.
    r0, target = Q(5, 3), Q("0.78")
    h1, h0, h3 = Q("0.76"), Q("1.20"), Q("1.75")
    for r, h in ((1, h1), (r0, h0), (3, h3)):
        require(exp_hi(2*h) <= 1+(q*r)**2, f"H lower bound at {r}")
    require(q**2 >= 1 and h1 >= Q("0.72") and h0 >= Q("0.72")*r0,
            "concavity and endpoints")
    # Divide the lower bounds by m, replacing any negative c/m by c/108.
    small = Q("0.72")*(1-r0/M) + bonus/r0 - rounding/M
    require(small >= target, "r in [1,5/3]")
    require((q*r0)**2 >= 3, "derivative of H - 3 log(2r)/4")
    require((4-q**2)*r0**2 >= 1, "H <= log(2r)")
    l0, l3, lmax = Q("1.205"), Q("1.8"), Q("5.4")
    for arg, cap in ((2*r0, l0), (6, l3), (2*M, lmax)):
        require(arg <= exp_lo(cap), f"log upper bound at {arg}")
    penalty0, penalty3 = Q("-0.204"), Q("-0.10")
    require(h0-Q(1, 2)-Q(3, 4)*l0 >= penalty0, "penalty at 5/3")
    require(h3-Q(1, 2)-Q(3, 4)*l3 >= penalty3, "penalty at 3")
    log2 = Q("0.69314718")
    require(exp_hi(log2) <= 2, "log(2) lower bound")
    leading = (1+log2)/2
    # The h coefficient is negative in the middle interval, positive later.
    require(penalty0+bonus <= 0 <= penalty3+bonus, "signs of h terms")
    medium = leading + (penalty0+bonus)/r0 - (Q("1.25")*l3+rounding)/M
    require(medium >= target, "r in [5/3,3]")
    # For r >= 3, log(2r) <= log(216) + m/108 - 1, with 5.4 > 1.
    require(lmax > 1, "sign of the remaining intercept")
    large = leading - (Q("1.25")*lmax+rounding)/M
    require(large >= target, "r in [3,m]")


def check_numerator():
    # WallUpper.lean and Numerator.lean. The derivative comparison reduces
    # to z^4 (0.35 - 2.35 z^2) >= 0 after multiplying by 1-z^2.
    z = Q("0.368")
    require(exp_hi(-1) <= z < 1 and 5*Q("0.47") == Q("2.35"), "wall domain")
    require(Q("2.35")*z*z <= Q("0.35"), "wall derivative")
    total = 0
    for c, coefficient, cap in ((1, Q(2), Q("0.233")), (3, Q(2, 3), Q("0.017")),
                                (5, Q("0.47"), Q("0.0014"))):
        # Integral over [1,2]. Use a lower bound for the subtracted term.
        require((exp_hi(-c)-exp_lo(-2*c))/c <= cap, f"wall integral c={c}")
        total += coefficient*cap
    require(total <= Q("0.48"), "wall sum")
    require(exp_hi(2) <= 8, "e^(2-x)/4 <= 1/sinh(x)")
    require(2*(M-1)+1 <= 2*M, "a+b+1 <= 2m")
    require(cosh_hi(Q("1.5")) <= Q("2.355"), "oscillation denominator")
    require(4*Q("0.045")*Q("2.355")**2 <= 1, "oscillatory saving")
    require(Q("0.48")-Q("0.045")*(1-Q(2, 8)) <= Q("0.447"), "r >= 8")
    return total


def check_tail():
    # Tails.lean. The AB/4 numerator saving cancels the AB/4 shift cost.
    require(8 <= M and Q("1.005")**2 + (8*PI_HI)**2 <= 26**2, "middle prefactor")
    require((Q("1.005")/M)**2 + 4 <= Q("2.01")**2, "remote prefactor")
    require(Q("0.78")-Q("0.48")-Q("0.085") >= Q("0.215"), "middle decay")
    require(Q("0.78")-Q("0.447")-Q("0.085") >= Q("0.248"), "remote decay")
    # TailBudget.lean. Use powers 3, 3, 5 after multiplying by sqrt(v)/u.
    third = 4*decaying_cap(3, Q("0.17"), M, Q("0.000000011"))
    middle = 26*8*PI_HI*decaying_cap(3, Q("0.215"), M, Q("0.000000000083"))
    remote = Q("2.01")*PI_HI*decaying_cap(5, Q("0.248"), M, Q("0.0000000000024"))
    tail = INV*ROOT*(third+middle+remote)
    require(tail < Q("0.05"), "combined third and fourth legs")
    require(Q("0.18")-Q("0.05")-tail > Q("0.08") > 0, "normalized contour")
    return tail


def main():
    check_parameters()
    check_box()
    cost, edge = check_main_arc()
    wide, thin, narrow = check_second()
    check_third()
    check_denominator()
    wall = check_numerator()
    tail = check_tail()
    print("PASS center: m >= 108, v >= 18. Displayed upper bounds round upward.")
    print(f"  Leg 1: moment constant <= {ceil_decimal(cost)}, edge <= {ceil_decimal(edge)}")
    print("  Leg 2: pointwise caps (wide, thin, narrow) <=",
          ", ".join(ceil_decimal(x) for x in (wide, thin, narrow)))
    print(f"  Leg 3: decay >= 0.17. Leg 4: denominator/m >= 0.78, wall/m <= {ceil_decimal(wall)}")
    print(f"  Legs 3+4: normalized loss <= {ceil_decimal(tail)} < 0.05")
    print("  Normalized contour > 0.18 - 0.05 - 0.05 = 0.08")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
