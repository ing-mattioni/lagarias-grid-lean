"""Exact rational checks for both routes. No external packages or float comparisons."""
from fractions import Fraction as Q


def check(condition):
    if not condition:
        raise ArithmeticError("A required comparison failed")


def small_log(v):
    # For 1 <= v <= 2 the positive series has ratio below z².
    v = Q(v)
    check(1 <= v <= 2)
    z = (v - 1) / (v + 1)
    lo = 2 * sum(z**i / i for i in range(1, 13, 2))
    return lo, lo + 2 * z**13 / (13 * (1 - z*z))


def log_bounds(v):
    v = Q(v)
    check(v >= 1)
    k = 0
    while v >= 2:
        v /= 2
        k += 1
    a, b = small_log(2)
    c, d = small_log(v)
    return k*a + c, k*b + d


def atan_recip(n):
    # Alternating series at 1/n. Last index in s is odd.
    s = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(8))
    return s, s + Q(1, 17*n**17)


def verify():
    a = 74500
    Llo, Lhi = log_bounds(a)
    check(Q(56, 5) <= Llo and Lhi <= Q(1123, 100))
    check(272**2 < a and a * Q(31, 200)**6 > 1)
    # Machin's identity. Bound gamma by H_n - log(n) at n = 1024.
    A, B = atan_recip(5)
    C, D = atan_recip(239)
    pi_lo, pi_hi = 16*A - 4*D, 16*B - 4*C
    n = 1024
    gamma_hi = sum(Q(1, j) for j in range(1, n+1)) - log_bounds(n)[0]
    check(2 + gamma_hi - log_bounds(4*pi_lo)[0] < Q(47, 1000))
    check(log_bounds(2*pi_hi)[1] < Q(46, 25) < 2)
    q = Q(5, 56)
    written = 2 + Q(31, 100) - Q(200, 1523) + Q(47, 1000)*(1+q+4*q*q) + Q(2, 272)
    check(written == Q(45442925523, 20298544000))
    check(written < Q(2239, 1000) < Q(56, 25))
    # Positive-root comparisons checked after clearing the fractional powers.
    for p, d, b in [(2,15,Q(9,40)), (1,12,Q(2,5)), (1,6,Q(31,200)),
                    (7,30,Q(3,40)), (1,6,Q(1549,10000))]:
        check(a**p * b**d >= 1)
    check(Q(1123, 100)*Q(1549, 10000) <= Q(87, 50))
    cost = Q(3, 2) + Q(5, 4)*Q(9, 40)
    for k, b in [(2, Q(2, 5)), (3, Q(31, 200)), (5, Q(3, 40))]:
        cost += (k + Q(k, 9) + Q(4*k*k, (2*k-1)*81)) * b / 20
    check(cost < Q(15, 8))
    linear = Q(1,20) - 2 + Q(15,8)*Q(87,50)
    check(linear > 0)
    formal = 2 + Q(1,20) + linear*q + (8 + Q(4,20))*q*q + Q(46,25)/272
    check(formal < Q(56, 25))
    # The inequality m² >= 270² (m+1) holds at a and its difference increases.
    check(a*a >= 270**2*(a+1) and 2*a > 270**2)
    check(Q(11,10)/270 < Q(41,10000))
    check(max(Q(3,8)*Q(1123,100)/272, Q(3,194)) < Q(155,10000))
    margin = Q(113,50) - Q(56,25) - Q(41,10000) - Q(155,10000)
    check(margin == Q(1,2500))
    print("Written scalar bound:", written)
    print("Prime-power coefficient before rounding:", cost)
    print("Lean route scalar bound:", formal)
    print("Strict normalized grid margin exceeds", margin)


if __name__ == "__main__":
    verify()
