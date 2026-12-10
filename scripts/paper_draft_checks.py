"""Exact checks of numbers and algebraic identities displayed in the paper
"Minimum variance near complete mixability: a sharp cubic law for a mixture of two uniforms".

Each check recomputes a value or identity shown in the paper with sympy, in exact
arithmetic, and prints PASS or FAIL. The comments name the statement of the paper that
each check refers to. Run from the repository root:  python3 scripts/paper_draft_checks.py
Labels: C3.1 is Construction 3.2 and L3.2 is Lemma 3.1 (P) in the paper; F1.2 is Proposition 1.2;
I1 is the introduction (G_0 at the Wang-Wang boundary, the heuristic density); D2.1 is the
sentence after Definition 2.1 (dual value); SPLIT is the equality remark after Lemma 2.4.
"""
import sympy as sp

d, lam, sig, u, t, x, L = sp.symbols('delta lambda sigma u t x Lambda', real=True)
R = sp.Rational
results = []


def check(name, cond):
    """Record and print one check. cond must be a Python bool (exact)."""
    ok = bool(cond)
    results.append(ok)
    print(('PASS' if ok else 'FAIL'), name)


def zero(expr):
    return sp.simplify(sp.together(expr)) == 0


# ---------------------------------------------------------------- Section 1
# Introduction: G_0 has density 1/3 + (2/3)*2 = 5/3 on [0,1/2] and 1/3 on (1/2,1], so it is
# decreasing; its mean is 1/3 = a + (b-a)/3 with [a,b] = [0,1], n = 3 (WW11 Cor 2.9 boundary).
check('I1: G_0 density 5/3 on [0,1/2], 1/3 after (decreasing)', R(1, 3) + R(2, 3) * 2 == R(5, 3) and R(5, 3) > R(1, 3))
g0_mean = sp.integrate(R(5, 3) * x, (x, 0, R(1, 2))) + sp.integrate(R(1, 3) * x, (x, R(1, 2), 1))
check('I1: G_0 mean = 1/3 = 0 + (1-0)/3', g0_mean == R(1, 3) and R(0) + R(1, 3) == g0_mean)
check('I1: G_0 total mass 1', R(5, 3) / 2 + R(1, 3) / 2 == 1)
check('Def1.1: density on [d, 1/2-d] = 1/3 + (2/3)/(1/2-2d) = 1/3 + 4/(3(1-4d))',
      zero(R(1, 3) + R(2, 3) / (R(1, 2) - 2 * d) - (R(1, 3) + 4 / (3 * (1 - 4 * d)))))
check('Def1.1: delta < 1/8 gives a nonempty inner interval (1/2 - 1/8 > 1/8) inside [0,1]', R(1, 2) - R(1, 8) > R(1, 8))
check('I1: G_delta mean = 1/3 for all delta', zero(R(1, 3) * R(1, 2) + R(2, 3) * R(1, 4) - R(1, 3)))
check('I1: density on [delta,1/2-delta] tends to 5/3',
      sp.limit(R(1, 3) + 4 / (3 * (1 - 4 * d)), d, 0) == R(5, 3))

# Fact 1.2: G_0 mixable. Row (1-U, U/2, U/2) in random order: each coordinate is
# (1/3)Unif[0,1] + (2/3)Unif[0,1/2], i.e. G_0, and the row sum is 1.
check('F1.2a: (1-U) + U/2 + U/2 = 1', zero((1 - u) + u / 2 + u / 2 - 1))
# Proposition 1.2 (0 < delta < 1/8), counting argument in its proof: for 0 < t < delta,
# 3 G((1-t,1]) = t and 3 G([0,t]) = t (both inside density-1/3 zones); 2 - 2t > 1 since t < 1/2.
tt_ = sp.symbols('tt_', positive=True)
check('F1.2: (1 - t) - (1/2 - delta) = 1/2 + delta - t > 0 for t < delta (so (1-t,1] has density 1/3); [0,t] in [0,delta)',
      sp.expand((1 - tt_) - (R(1, 2) - d) - (R(1, 2) + d - tt_)) == 0)
check('F1.2: 3 G((1-t,1]) = 3*(1/3)*t = t and 3 G([0,t]) = t', 3 * R(1, 3) * tt_ == tt_)
check('F1.2: two entries above 1-t sum to more than 2-2t > 1 for t < 1/2', sp.simplify((2 - 2 * tt_) - 1 - (1 - 2 * tt_)) == 0 and 1 - 2 * R(1, 2) == 0)
check('F1.2: count E[N] >= 2t vs E[N] = t forces t <= 0', sp.solve(sp.Eq(2 * tt_, tt_), tt_) == [])

Lfun = 144 * d**3 * (5 - 82 * d) / (125 * (1 - 4 * d))
# Main theorem: remainder of the lower bound and the combined constant.
check('Thm1.3: L = (144/25)d^3 - (8928/125) d^4/(1-4d)',
      zero(Lfun - (R(144, 25) * d**3 - R(8928, 125) * d**4 / (1 - 4 * d))))
check('Thm1.3: (8928/125)*(1/(1-4/26)) = 116064/1375',
      R(8928, 125) / (1 - R(4, 26)) == R(116064, 1375))

# ---------------------------------------------------------------- Section 2
alpha = sp.Piecewise((12 - 12 * lam / 5, lam <= 2), ((8 - lam)**2 / 5, lam <= 8), (0, True))
beta = sp.Piecewise((R(168, 25) - 12 * sig / 5, sig <= R(8, 5)), ((4 - sig)**2 / 2, sig <= 4), (0, True))
# Lemma 2.2: joins of beta.
b1 = R(168, 25) - 12 * sig / 5
b2 = (4 - sig)**2 / 2
check('L2.2: beta value match at 8/5 (72/25)', b1.subs(sig, R(8, 5)) == b2.subs(sig, R(8, 5)) == R(72, 25))
check('L2.2: beta slope match at 8/5 (-12/5)', sp.diff(b1, sig) == sp.diff(b2, sig).subs(sig, R(8, 5)) == R(-12, 5))
# Lemma 2.3: min of F(u) = (u-lam)^2 + 2 beta(u/2) equals alpha(lam) on each piece.
F1 = (u - lam)**2 + 2 * b1.subs(sig, u / 2)
F2 = (u - lam)**2 + 2 * b2.subs(sig, u / 2)
us1 = sp.solve(sp.diff(F1, u), u)[0]
us2 = sp.solve(sp.diff(F2, u), u)[0]
check('L2.3: u* = lam + 6/5 on [0,2]', zero(us1 - (lam + R(6, 5))))
check('L2.3: u* = (4 lam + 8)/5 on [2,8]', zero(us2 - (4 * lam + 8) / 5))
check('L2.3: F(u*) = 12 - 12 lam/5 on [0,2]', zero(F1.subs(u, us1) - (12 - 12 * lam / 5)))
check('L2.3: F(u*) = (8-lam)^2/5 on [2,8]', zero(F2.subs(u, us2) - (8 - lam)**2 / 5))
check('L2.3: second derivatives 2 and 5/2', sp.diff(F1, u, 2) == 2 and sp.diff(F2, u, 2) == R(5, 2))
# Sentence after Definition 2.1: limit dual value int alpha dlam - int beta dmu = 168/5 - 696/25 = 144/25,
# with mu = supply (density 1 on [0,1), 5 on [1,inf)); equals the minimum cost of Proposition 4.1.
int_alpha = sp.integrate(12 - 12 * lam / 5, (lam, 0, 2)) + sp.integrate((8 - lam)**2 / 5, (lam, 2, 8))
int_beta = (sp.integrate(b1, (sig, 0, 1)) + 5 * sp.integrate(b1, (sig, 1, R(8, 5)))
            + 5 * sp.integrate(b2, (sig, R(8, 5), 4)))
check('D2.1: beta >= 0 (dual feasibility for the supply inequality): min of beta on [0,4] is beta(4) = 0',
      sp.minimum(b1, sig, sp.Interval(0, R(8, 5))) == R(72, 25) and sp.minimum(b2, sig, sp.Interval(R(8, 5), 4)) == 0)
check('D2.1: int alpha = 168/5', int_alpha == R(168, 5))
check('D2.1: int beta dmu = 696/25', int_beta == R(696, 25))
check('D2.1: 168/5 - 696/25 = 144/25', int_alpha - int_beta == R(144, 25))
# Lemma 2.4 two-high step: a^2/5 - alpha = (lam-2)^2/5 on [0,2] (a = 8 - lam), and alpha = a^2/5 on [2,8].
check('L2.4: a^2/5 - (12 - 12 lam/5) = (lam-2)^2/5', zero((8 - lam)**2 / 5 - (12 - 12 * lam / 5) - (lam - 2)**2 / 5))
# Lemma 2.4, two-high case: 1/delta - 16 >= 6 when delta <= 1/22; three-high: (44-24)^2 = 400.
check('L2.4: 22 - 16 = 6 and (44 - 24)^2 = 400 > 36 = 3*alpha(0)', 22 - 16 == 6 and (44 - 24)**2 == 400 and 3 * 12 == 36)
# Equality remark after Lemma 2.4: for 0 <= lam <= 2 and s + t = lam + 6/5 with s, t in [0, 8/5],
# (x1+x2+x3-1)^2 = phi(x1)+phi(x2)+phi(x3) at x = (1 - d lam, d s, d t), for EVERY split.
s_, t_ = sp.symbols('s t', real=True)
check('SPLIT: symbolic (s+t-lam)^2 = alpha - beta(s) - beta(t) when s+t = lam+6/5, beta linear',
      zero(((s_ + t_ - lam)**2 - ((12 - 12 * lam / 5) - b1.subs(sig, s_) - b1.subs(sig, t_))).subs(t_, lam + R(6, 5) - s_)))
from fractions import Fraction as Fr


def alpha_f(l):
    return 12 - Fr(12, 5) * l if l <= 2 else ((8 - l)**2 / 5 if l <= 8 else Fr(0))


def beta_f(z):
    return Fr(168, 25) - Fr(12, 5) * z if z <= Fr(8, 5) else ((4 - z)**2 / 2 if z <= 4 else Fr(0))


def phi_f(xx, dd):
    """phi_delta of Definition 2.1, exactly as defined on [0,1]."""
    if xx >= 1 - 8 * dd:
        return dd**2 * alpha_f((1 - xx) / dd)
    if xx <= 4 * dd:
        return -dd**2 * beta_f(xx / dd)
    return Fr(0)


n_tri, n_eq = 0, 0
for dd in (Fr(1, 22), Fr(1, 26), Fr(1, 100), Fr(1, 1000)):
    for i in range(0, 21):                     # lam = 0, 0.1, ..., 2
        l = Fr(i, 10)
        lo, hi = max(Fr(0), l + Fr(6, 5) - Fr(8, 5)), min(Fr(8, 5), l + Fr(6, 5))
        for j in range(0, 41):                 # 41 splits across the whole admissible range
            sv = lo + (hi - lo) * Fr(j, 40)
            tv = l + Fr(6, 5) - sv
            assert 0 <= sv <= Fr(8, 5) and 0 <= tv <= Fr(8, 5)
            xv = (1 - dd * l, dd * sv, dd * tv)
            n_tri += 1
            n_eq += (sum(xv) - 1)**2 == sum(phi_f(v, dd) for v in xv)
print(f'   SPLIT grid: {n_eq}/{n_tri} triples with exact equality (4 deltas x 21 lambdas x 41 splits)')
check('SPLIT: exact equality on the whole grid', n_eq == n_tri)
# Control: a split with s + t != lam + 6/5 is strict (so the grid test can fail).
dd, l = Fr(1, 26), Fr(1)
xv = (1 - dd * l, dd * Fr(1, 2), dd * Fr(1, 2))
check('SPLIT: control, s + t = 1 != 11/5 gives strict inequality', (sum(xv) - 1)**2 > sum(phi_f(v, dd) for v in xv))
# Lemma 2.3 piece boundary: u = 16/5 is sigma = u/2 = 8/5; Theorem 1.3: 1/(1 - 4/26) = 13/11.
check('L2.3: piece boundary u = 16/5 corresponds to u/2 = 8/5', R(16, 5) / 2 == R(8, 5))
check('Thm1.3: 1/(1-4d) <= 13/11 on (0,1/26] (increasing; value at 1/26)', 1 / (1 - 4 * R(1, 26)) == R(13, 11))
# Lemma 2.5: exact integral 3 int phi dG = L(delta).
dens_lo = R(1, 3)
dens_mid = R(1, 3) + 4 / (3 * (1 - 4 * d))
xs = sp.symbols('xs', positive=True)
phi_small = -d**2 * b1.subs(sig, xs / d)
phi_small2 = -d**2 * b2.subs(sig, xs / d)
phi_high1 = d**2 * (12 - 12 * ((1 - xs) / d) / 5)
phi_high2 = d**2 * (8 - (1 - xs) / d)**2 / 5
I = (sp.integrate(phi_small * dens_lo, (xs, 0, d))
     + sp.integrate(phi_small * dens_mid, (xs, d, 8 * d / 5))
     + sp.integrate(phi_small2 * dens_mid, (xs, 8 * d / 5, 4 * d))
     + sp.integrate(phi_high2 * dens_lo, (xs, 1 - 8 * d, 1 - 2 * d))
     + sp.integrate(phi_high1 * dens_lo, (xs, 1 - 2 * d, 1)))
check('L2.5: 3 int phi dG_delta = L(delta)', zero(3 * I - Lfun))
pieces = [3 * sp.integrate(phi_small * dens_lo, (xs, 0, d)),
          3 * sp.integrate(phi_small * dens_mid, (xs, d, 8 * d / 5)),
          3 * sp.integrate(phi_small2 * dens_mid, (xs, 8 * d / 5, 4 * d)),
          3 * sp.integrate(phi_high2 * dens_lo, (xs, 1 - 8 * d, 1 - 2 * d)),
          3 * sp.integrate(phi_high1 * dens_lo, (xs, 1 - 2 * d, 1))]
for name_, p_ in zip(['[0,d]', '[d,8d/5]', '[8d/5,4d]', '[1-8d,1-2d]', '[1-2d,1]'], pieces):
    print('   3*int over', name_, '=', sp.factor(sp.simplify(p_)))
check('L2.5: [0,d] piece = -138/25 d^3', zero(pieces[0] + R(138, 25) * d**3))
check('L2.5: high zone gives 72/5 + 96/5 = 168/5 d^3', zero(pieces[3] + pieces[4] - R(168, 5) * d**3))
check('L2.5: [d,8d/5] piece = -54 d^3 (5-4d)/(25(1-4d))', zero(pieces[1] + 54 * d**3 * (5 - 4 * d) / (25 * (1 - 4 * d))))
check('L2.5: [8d/5,4d] piece = -288 d^3 (5-4d)/(125(1-4d))', zero(pieces[2] + 288 * d**3 * (5 - 4 * d) / (125 * (1 - 4 * d))))
check('L2.5: [1-8d,1-2d] piece = 72/5 d^3', zero(pieces[3] - R(72, 5) * d**3))
check('L2.5: [1-2d,1] piece = 96/5 d^3', zero(pieces[4] - R(96, 5) * d**3))
check('L2.5: 4d < 1/2 - d < 1 - 8d at d = 1/22', 4 * R(1, 22) < R(1, 2) - R(1, 22) < 1 - 8 * R(1, 22))

# ---------------------------------------------------------------- Section 3
eps = 16 * d / (1 - 4 * d)
rho = 5 + eps
c4 = 2 * d / 3 + 2 * d / (1 - 4 * d)
Lb = 3 * c4 / d
# c4 = G_delta([0, 4 delta])/2.
check('C3.1: c4 = G_delta([0,4d])/2', zero(c4 - (d / 3 + 3 * d * dens_mid) / 2))
check('C3.1: rho = (5-4d)/(1-4d)', zero(rho - (5 - 4 * d) / (1 - 4 * d)))
check('C3.1: mass balance 1 + 3 rho = 2 L_b', zero(1 + 3 * rho - 2 * Lb))
check('C3.1: lambda lengths 2 + 3eps/10 + 6rho/5 = L_b', zero(2 + 3 * eps / 10 + 6 * rho / 5 - Lb))
# Lemma 3.2 (P): displacements and mean condition.
pi = (1, 0, 3, 2, 7, 8, 11, 4, 5, 6, 17, 18, 9, 10, 19, 12, 13, 14, 15, 16)
disp = sorted(p - j for j, p in enumerate(pi))
check('L3.2: pi is a permutation of 0..19', sorted(pi) == list(range(20)))
check('L3.2: displacements = ten -3, two each of -1,1,3,5,7',
      disp == [-3] * 10 + [-1, -1, 1, 1, 3, 3, 5, 5, 7, 7])
check('L3.2: centers 6/5 + disp/20', sorted(set(R(6, 5) + R(k, 20) for k in disp)) ==
      [R(21, 20), R(23, 20), R(5, 4), R(27, 20), R(29, 20), R(31, 20)])
check('L3.2: displacement sum 0', sum(disp) == 0)
# Lemma 3.1: ten AB b-intervals centred at 21/20 with half-width 1/20 cover [1, 11/10]; the sums of
# the BB pairs on [11/10, 8/5] cover [11/5, 16/5]; AB sums tile [6/5, 6/5 + 20/20] = [6/5, 11/5].
check('L3.2: 21/20 -+ 1/20 = [1, 11/10]', (R(21, 20) - R(1, 20), R(21, 20) + R(1, 20)) == (1, R(11, 10)))
check('L3.2: BB sums 2*[11/10, 8/5] = [11/5, 16/5]; AB sums [6/5, 11/5]',
      (2 * R(11, 10), 2 * R(8, 5)) == (R(11, 5), R(16, 5)) and R(6, 5) + 20 * R(1, 20) == R(11, 5))
check('L3.2: member densities 10*(1/2) = 5 on [1,11/10] and 1 + 4 = 5 on [11/10, 8/5]', 10 * R(1, 2) == 5 and 1 + 4 == 5)
# Construction 3.2: the excess uses supply eps on [1, 8/5] (length 3/5) with two partners per triple,
# so its lambda-length is eps*(3/5)/2 = 3 eps/10.
check('C3.1: excess lambda-length = eps*(3/5)/2 = 3eps/10', zero(eps * R(3, 5) / 2 - 3 * eps / 10))
check('C3.1: ramp lambda-length = rho*(4-8/5)/2 = 6rho/5', zero(rho * (4 - R(8, 5)) / 2 - 6 * rho / 5))
# Lemma 3.4: regime identities and the mean condition.
check('L3.4: 1 - 3c4 = (8d^2-12d+1)/(1-4d)', zero(1 - 3 * c4 - (8 * d**2 - 12 * d + 1) / (1 - 4 * d)))
check('L3.4: 1/6 + d/3 - c4 = (8d^2-18d+1)/(6(1-4d))',
      zero(R(1, 6) + d / 3 - c4 - (8 * d**2 - 18 * d + 1) / (6 * (1 - 4 * d))))
# Quantile function Q of G_delta and the body mean M(c) = 3/(1-3c) int_{2c}^{1-c} Q.
q2 = (3 * (1 - 4 * d) * u + 4 * d) / (5 - 4 * d)
q3 = 3 * u - 2
check('L3.4: Q(2 c4) = 4 delta', zero(q2.subs(u, 2 * c4) - 4 * d))
check('L3.4: Q(1 - c4) = 1 - 3 c4', zero(q3.subs(u, 1 - c4) - (1 - 3 * c4)))
k = R(5, 6) - d / 3
M = 3 / (1 - 3 * c4) * (sp.integrate(q2, (u, 2 * c4, k)) + sp.integrate(q3, (u, k, 1 - c4)))
a_, b_ = 4 * d, 1 - 3 * c4
# Body mean condition: mean of the body law = M/3 >= a + (b-a)/3.
gap = sp.factor(sp.together(M / 3 - (a_ + (b_ - a_) / 3)))
qc = (1 + 12 * d) * 3 * c4 * (3 * c4 - 2) + 4 * d * (4 - d)
check('L3.4: q(c4) = -12 d^2 (5-4d)(16d^2-28d+3)/(1-4d)^2',
      zero(qc + 12 * d**2 * (5 - 4 * d) * (16 * d**2 - 28 * d + 3) / (1 - 4 * d)**2))
check('L3.4: body mean - (a + (b-a)/3) = -q(c4)/(3(1-3c4)(10-8d))',
      zero(M / 3 - (a_ + (b_ - a_) / 3) + qc / (3 * (1 - 3 * c4) * (10 - 8 * d))))
print('   body mean margin =', gap)
check('L3.4: m - a - (b-a)/3 = 2d^2(16d^2-28d+3)/((1-4d)(8d^2-12d+1))',
      zero(gap - 2 * d**2 * (16 * d**2 - 28 * d + 3) / ((1 - 4 * d) * (8 * d**2 - 12 * d + 1))))
check('L3.4: 4d <= 1/2 - d at d = 1/20 (needs d <= 1/10)', 4 * R(1, 20) <= R(1, 2) - R(1, 20))
# Lemma 3.5: the variance. J pieces.
tau = sp.symbols('tau', nonnegative=True)
Dex = (4 / eps - 1) * tau
Dramp = (R(6, 5) - 3 * eps / 10) + (4 / rho - 1) * t
J_plat = 2 * R(6, 5)**2
J_ex = sp.factor(sp.integrate(Dex**2, (tau, 0, 3 * eps / 10)))
J_ramp = sp.factor(sp.integrate(Dramp**2, (t, 0, 6 * rho / 5)))
J = sp.factor(sp.together(J_plat + J_ex + J_ramp))
print('   J_excess =', J_ex)
print('   J_ramp   =', J_ramp)
check('L3.5: plateau 2*(6/5)^2 = 72/25', J_plat == R(72, 25))
check('AppA: J_excess = -288 d (8d-1)^2/(125(4d-1)^3)', zero(J_ex + 288 * d * (8 * d - 1)**2 / (125 * (4 * d - 1)**3)))
check('AppA: J_ramp = 72(4d-5)(624d^2-36d+1)/(125(4d-1)^3)',
      zero(J_ramp - 72 * (4 * d - 5) * (624 * d**2 - 36 * d + 1) / (125 * (4 * d - 1)**3)))
check('L3.5: J = 144(256d^3-344d^2+24d-1)/(25(4d-1)^3)',
      zero(J - 144 * (256 * d**3 - 344 * d**2 + 24 * d - 1) / (25 * (4 * d - 1)**3)))
check('L3.5: excess end D = 6/5 - 3eps/10 (continuity with ramp start)',
      zero(Dex.subs(tau, 3 * eps / 10) - (R(6, 5) - 3 * eps / 10)))
intD = J_plat / R(6, 5) + sp.integrate(Dex, (tau, 0, 3 * eps / 10)) + sp.integrate(Dramp, (t, 0, 6 * rho / 5))
check('L3.5: E[S-1] = 0, i.e. (1-3c4)(M-1) = -delta^2 int D', zero((1 - 3 * c4) * (M - 1) + d**2 * intD))
check('L3.5: int_0^{L_b} D = 6(16d^2-20d+1)/(1-4d)^2', zero(intD - 6 * (16 * d**2 - 20 * d + 1) / (1 - 4 * d)**2))
check('L3.5: body term = d^4 (int D)^2/(1-3c4)', zero((1 - 3 * c4) * (M - 1)**2 - d**4 * intD**2 / (1 - 3 * c4)))
body = sp.factor(sp.together((1 - 3 * c4) * (M - 1)**2))
check('L3.5: body term = -36d^4(16d^2-20d+1)^2/((4d-1)^3(8d^2-12d+1))',
      zero(body + 36 * d**4 * (16 * d**2 - 20 * d + 1)**2 / ((4 * d - 1)**3 * (8 * d**2 - 12 * d + 1))))
VP = 36 * d**3 * (1792 * d**5 - 7296 * d**4 + 7504 * d**3 - 1560 * d**2 + 119 * d - 4) / (
    25 * (4 * d - 1)**3 * (8 * d**2 - 12 * d + 1))
check('L3.5: V_P = d^3 J + body', zero(d**3 * J + body - VP))
check('AppA: J = 144/25 - 1728/25 d + O(d^2)',
      sp.series(J, d, 0, 2).removeO() == R(144, 25) - R(1728, 25) * d)
check('AppA: body term = 36d^4(16d^2-20d+1)^2/((1-4d)^3(8d^2-12d+1))',
      zero(body - 36 * d**4 * (16 * d**2 - 20 * d + 1)**2 / ((1 - 4 * d)**3 * (8 * d**2 - 12 * d + 1))))
# Proposition 3.6: the gap polynomial (called R(delta) in the paper).
Rp = 256 * d**4 + 2688 * d**3 - 4560 * d**2 + 760 * d - 23
check('P3.6: (144/25)d^3 - V_P = 36 d^4 R / (25(4d-1)^3(8d^2-12d+1))',
      zero(R(144, 25) * d**3 - VP - 36 * d**4 * Rp / (25 * (4 * d - 1)**3 * (8 * d**2 - 12 * d + 1))))
check("P3.6: 760 - 9120/26 = 5320/13", R(760) - R(9120, 26) == R(5320, 13))
check('P3.6: R(1/26) = -10319/28561', Rp.subs(d, R(1, 26)) == R(-10319, 28561))
check("P3.6: R'(d) - (760 - 9120 d) = 1024 d^3 + 8064 d^2", zero(sp.diff(Rp, d) - (760 - 9120 * d) - (1024 * d**3 + 8064 * d**2)))

# ---- Derivations of the remaining displayed identities.
# Definition 2.1 / Lemma 2.2 / Lemma 2.3 leftovers.
check('Def2.1: alpha(8) = 0 and beta(4) = 0 (phi continuous)', alpha.subs(lam, 8) == 0 and beta.subs(sig, 4) == 0)
check('L2.2: at 4 both pieces of beta have value 0 and slope 0', b2.subs(sig, 4) == 0 and sp.diff(b2, sig).subs(sig, 4) == 0)
check('L2.3: F = (u-lam)^2 on u >= 8, so F\'\' = 2 and F(lam) = 0 for lam >= 8',
      sp.diff((u - lam)**2, u, 2) == 2 and ((u - lam)**2).subs(u, lam) == 0)
check('L2.3: u* = lam + 6/5 <= 16/5 iff lam <= 2; (4lam+8)/5 in [16/5, 8] iff 2 <= lam <= 8',
      sp.solve(sp.Eq(lam + R(6, 5), R(16, 5)), lam) == [2]
      and sp.solve(sp.Eq((4 * lam + 8) / 5, R(16, 5)), lam) == [2] and sp.solve(sp.Eq((4 * lam + 8) / 5, 8), lam) == [8])
# Lemma 2.4 two-high: (x1+x2+x3-1)/d = 1/d - lam - lam' + x3/d >= 1/d - 16 + a + b; (6+a+b)^2 - a^2 - b^2 >= 0.
a2, b2v, lp, x3 = sp.symbols('a2 b2v lp x3', real=True)
check('L2.4: (x1+x2+x3-1)/d = (1/d - 16 + a + b) + x3/d with a = 8-lam, b = 8-lam\'',
      zero(((1 - d * lam) + (1 - d * lp) + x3 - 1) / d - ((1 / d - 16 + (8 - lam) + (8 - lp)) + x3 / d)))
check('L2.4: (6+a+b)^2 - (a^2+b^2) = 36 + 12a + 12b + 2ab',
      sp.expand((6 + a2 + b2v)**2 - a2**2 - b2v**2 - (36 + 12 * a2 + 12 * b2v + 2 * a2 * b2v)) == 0)
check('L2.4: three high: x-sum - 1 >= 3 - 24d - 1 = 2 - 24d; (2/d - 24) at d = 1/22 is 20', 2 / R(1, 22) - 24 == 20)
# Section 3 opening and Units.
check('C3.1: numerators 8d^2-12d+1 and 8d^2-18d+1 exceed 1-18d by 8d^2+6d and 8d^2 (>= 0)',
      zero((8 * d**2 - 12 * d + 1) - (1 - 18 * d) - (8 * d**2 + 6 * d)) and zero((8 * d**2 - 18 * d + 1) - (1 - 18 * d) - 8 * d**2))
check('C3.1: 1/2 - d < 1 - 3c4 iff 1/6 + d/3 - c4 > 0', zero((1 - 3 * c4) - (R(1, 2) - d) - 3 * (R(1, 6) + d / 3 - c4)))
check('C3.1: G_delta([1-3c4, 1]) = (1/3)(3 c4) = c4 (density 1/3 above 1/2 - d)', zero(R(1, 3) * 3 * c4 - c4))
check('C3.1: units, 3 x density of G_delta on [d, 1/2-d] = rho; 3 x 1/3 = 1 on [0, d)', zero(3 * dens_mid - rho) and 3 * dens_lo == 1)
check('C3.1: L_b = 3 c4/d, so band probability 3c4 |A|/L_b = d |A|', zero(3 * c4 / Lb - d))
# Lemma 3.1: AB pair b = 6/5 + (pi(j)+j+1) l - 2a for a in [j l, (j+1) l].
aa, jj, pj, ll = sp.symbols('aa jj pj ll', real=True)
bb = R(6, 5) + (pj + jj + 1) * ll - 2 * aa
check('L3.2: a+b runs over [6/5 + pi(j) l, 6/5 + (pi(j)+1) l] as a runs over [j l, (j+1) l]',
      zero((aa + bb).subs(aa, (jj + 1) * ll) - (R(6, 5) + pj * ll)) and zero((aa + bb).subs(aa, jj * ll) - (R(6, 5) + (pj + 1) * ll)))
check('L3.2: b runs over [c_j - l, c_j + l] with c_j = 6/5 + (pi(j) - j) l, |db/da| = 2',
      zero(bb.subs(aa, jj * ll) - (R(6, 5) + (pj - jj) * ll + ll)) and zero(bb.subs(aa, (jj + 1) * ll) - (R(6, 5) + (pj - jj) * ll - ll))
      and abs(sp.diff(bb, aa)) == 2)
# Construction 3.2: D derived from the partner formulas; partner ranges and densities.
tau_, t_ = sp.symbols('tau_ t_', nonnegative=True)
sig_ex = 1 + 2 * tau_ / eps
sig_ramp = R(8, 5) + 2 * t_ / rho
check('C3.1: excess D = 2 sigma - lam = (4/eps - 1) tau', zero(2 * sig_ex - (2 + tau_) - (4 / eps - 1) * tau_))
check('C3.1: ramp D = 2 sigma - lam = 6/5 - 3eps/10 + (4/rho - 1) t',
      zero(2 * sig_ramp - (2 + 3 * eps / 10 + t_) - (R(6, 5) - 3 * eps / 10 + (4 / rho - 1) * t_)))
check('C3.1: excess sigma runs over [1, 8/5]; ramp sigma over [8/5, 4]',
      sig_ex.subs(tau_, 0) == 1 and zero(sig_ex.subs(tau_, 3 * eps / 10) - R(8, 5))
      and sig_ramp.subs(t_, 0) == R(8, 5) and zero(sig_ramp.subs(t_, 6 * rho / 5) - 4))
check('C3.1: partner density per unit sigma: 2 x eps/2 = eps (excess), 2 x rho/2 = rho (ramp)',
      zero(2 / sp.diff(sig_ex, tau_) - eps) and zero(2 / sp.diff(sig_ramp, t_) - rho))
check('L3.3: total small-partner density 1 on [0,1), 5 + eps = rho on [1, 8/5], rho on [8/5, 4]', zero(5 + eps - rho))
check('L3.3: body probability 1 - 3c4 = 1 - 2c4 - c4 = G_delta([4d, 1-3c4])', zero(1 - 2 * c4 - c4 - (1 - 3 * c4)))
check('L3.4: (a+b)/2 <= b - (b-a)/3 since difference (b-a)/6 >= 0', zero((b_ - (b_ - a_) / 3) - (a_ + b_) / 2 - (b_ - a_) / 6))

# ---------------------------------------------------------------- Section 4
w = sp.Piecewise((R(6, 5), lam <= 2), ((8 - lam) / 5, lam <= 8), (0, True))
plateau_ramp_intD = R(6, 5) * 2 + sp.integrate((8 - lam) / 5, (lam, 2, 8))
plateau_ramp_intD2 = R(6, 5)**2 * 2 + sp.integrate(((8 - lam) / 5)**2, (lam, 2, 8))
tent_intD = sp.integrate(3 * lam, (lam, 0, R(1, 2))) + sp.integrate((8 - lam) / 5, (lam, R(1, 2), 8))
tent_intD2 = sp.integrate((3 * lam)**2, (lam, 0, R(1, 2))) + sp.integrate(((8 - lam) / 5)**2, (lam, R(1, 2), 8))
check('Fig2: plateau-ramp int D = 6', plateau_ramp_intD == 6)
check('Fig2: plateau-ramp int D^2 = 144/25', plateau_ramp_intD2 == R(144, 25))
check('Fig2: tent int D = 6', tent_intD == 6)
check('Fig2: tent int D^2 = 6', tent_intD2 == 6)
# Prop 4.1: cumulative bound for 2 <= Lambda <= 8. t = (2L+4)/5, mu([0,t]) = 5t-4 = 2L,
# int_0^t sigma dmu - L^2/2 = int_0^L w.
tt = (2 * L + 4) / 5
check('P4.1: mu([0,t]) = 2 Lambda', zero(1 + 5 * (tt - 1) - 2 * L))
lhs = R(1, 2) + sp.integrate(5 * sig, (sig, 1, tt)) - L**2 / 2
rhs = sp.integrate(R(6, 5), (lam, 0, 2)) + sp.integrate((8 - lam) / 5, (lam, 2, L))
check('P4.1: int sigma d eta_Lambda - Lambda^2/2 = int_0^Lambda w', zero(lhs - rhs))
check('P4.1: w = (1/5) int_2^8 1{lam <= Lambda} dLambda',
      sp.integrate(R(1, 5), (L, 2, 8)) == R(6, 5) and zero(sp.integrate(R(1, 5), (L, lam, 8)) - (8 - lam) / 5))
check('P4.1: int w^2 = 144/25', plateau_ramp_intD2 == R(144, 25))
# Ramp supply: sigma = (2 lam + 4)/5, two partners, density 2/(2/5) = 5.
check('P4.1: ramp member density 2/(dsigma/dlam) = 5', 2 / R(2, 5) == 5)
check('P4.1: on [2,8], sigma = (2lam+4)/5 in [8/5, 4] and D = 2 sigma - lam = (8-lam)/5',
      R(8, 5) == (2 * 2 + 4) / R(5) and (2 * 8 + 4) / R(5) == 4 and zero(2 * (2 * lam + 4) / 5 - lam - (8 - lam) / 5))
check('P4.1: for lam > 8, sigma = lam/2: D = 0 and partner density 2/(1/2) = 4 <= 5', zero(2 * (lam / 2) - lam) and 2 / R(1, 2) == 4)
check('Tent: sigma = 2 lam on [0,1/2] gives D = 3 lam, partners on [0,1] with density 2/2 = 1',
      zero(2 * (2 * lam) - lam - 3 * lam) and 2 * R(1, 2) == 1 and 2 / 2 == 1)
check('Tent: sigma = (2lam+4)/5 on [1/2,8] starts at sigma = 1 and gives D = (8-lam)/5',
      (2 * R(1, 2) + 4) / 5 == 1 and zero(2 * (2 * lam + 4) / 5 - lam - (8 - lam) / 5))
# Heuristic (Section 1): band probability 3 c4 = O(delta) (3c4/delta -> 8) and the body term is O(delta^4).
check('Heur: 3 c4 / delta -> 8 (band probability O(delta))', sp.limit(3 * c4 / d, d, 0) == 8)
check('Heur: body term / delta^4 -> 36 (O(delta^4))', sp.limit(body / d**4, d, 0) == 36)
# Equal-partner comparison (Context, Appendix A): cutoff c4,
# sigma = 2 lam on [0,1/2], 1 + (2 lam - 1)/rho on [1/2, L_b]; body as in Lemma 3.4.
sEP1 = 2 * lam
sEP2 = 1 + (2 * lam - 1) / rho
check('EP: sigma(1/2) = 1 from both pieces, sigma(L_b) = 4',
      sEP1.subs(lam, R(1, 2)) == 1 and zero(sEP2.subs(lam, R(1, 2)) - 1) and zero(sEP2.subs(lam, Lb) - 4))
check('EP: partner density 2/sigma\' = 1 on [0,1) and rho on [1,4] (the supply)',
      2 / sp.diff(sEP1, lam) == 1 and zero(2 / sp.diff(sEP2, lam) - rho))
DEP1 = 2 * sEP1 - lam
DEP2 = 2 * sEP2 - lam
intD_EP = sp.integrate(DEP1, (lam, 0, R(1, 2))) + sp.integrate(DEP2, (lam, R(1, 2), Lb))
J_EP = sp.integrate(DEP1**2, (lam, 0, R(1, 2))) + sp.integrate(DEP2**2, (lam, R(1, 2), Lb))
check('EP: int D equals the plateau construction value 6(16d^2-20d+1)/(1-4d)^2', zero(intD_EP - 6 * (16 * d**2 - 20 * d + 1) / (1 - 4 * d)**2))
V_EP = sp.factor(sp.together(d**3 * J_EP + d**4 * intD_EP**2 / (1 - 3 * c4)))
print('   V_EP =', V_EP)
print('   V_EP series =', sp.series(V_EP, d, 0, 7))
check('EP: V_EP = 6d^3(512d^5-1920d^4+1888d^3-392d^2+30d-1)/((4d-1)^3(8d^2-12d+1))',
      zero(V_EP - 6 * d**3 * (512 * d**5 - 1920 * d**4 + 1888 * d**3 - 392 * d**2 + 30 * d - 1) / ((4 * d - 1)**3 * (8 * d**2 - 12 * d + 1))))
check('EP: V_EP = 6d^3 - 36d^4 + 288d^5 + 7200d^6 + O(d^7)',
      sp.series(V_EP, d, 0, 7).removeO() == 6 * d**3 - 36 * d**4 + 288 * d**5 + 7200 * d**6)
check('EP: limiting profile is the tent (rho -> 5, L_b -> 8): D -> 2 + 2(2lam-1)/5 - lam = (8-lam)/5',
      zero(sp.limit(DEP2, d, 0) - (8 - lam) / 5) and sp.limit(Lb, d, 0) == 8 and zero(DEP1 - 3 * lam))

# Non-uniqueness: only the sentence 'see the repository' remains in the paper; the alternate
# permutation and tail pairing are checked in plateau_pairing_exact.py (argument) and r2_checks.py.
# Open question: limits of ((144/25)d^3 - bound)/d^4.
check('OQ: lim ((144/25)d^3 - L)/d^4 = 8928/125', sp.limit((R(144, 25) * d**3 - Lfun) / d**4, d, 0) == R(8928, 125))
check('OQ: lim ((144/25)d^3 - V_P)/d^4 = 828/25', sp.limit((R(144, 25) * d**3 - VP) / d**4, d, 0) == R(828, 25))
# Heuristic in the introduction is not a claim and is not checked.

print()
print('ALL PASS' if all(results) else 'SOME FAIL', f'({sum(results)}/{len(results)})')
