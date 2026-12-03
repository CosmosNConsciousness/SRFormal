"""Is the HPL output on P2's lifted retract an L∞-morphism? (card 193; not run by scripts/check.sh)

Exact rational arithmetic. Sym(A[1]) as graded-commutative polynomials on a basis of A[1], with the
unshuffle coproduct. A = g ⊗ C: g the 2-dimensional non-abelian Lie algebra ("aff") or sl2; C the
cdga (k[x]/(x^N) ⊗ Λ(dx))/(x^{N-1}dx) ⊗ Λ(θ), whose SDR onto H = {1, θ} is tensored with g and
then conjugated by a random chain automorphism φ = 1 + Qh + hQ (so B is not a subalgebra).
K̂ is P2's symmetrized homotopy  π_m (Σ (ip)^{⊗r} ⊗ K ⊗ 1^{⊗s}) ι_m, i.e. on monomials
  K̂(x1⋯xm) = Σ_j ± Σ_R w(|R|) (Π_R ip x)(K x_j)(Π_rest x),  w(r) = r!(m-1-r)!/m!.
δ = coderivation of ℓ2 (décalage of the bracket), ∂ = derivation of ℓ1 = -d.
Checks: (∂+δ)² = 0; the SDR identity and K̂² = 0 on Sym; then whether i_δ, p_δ are coalgebra maps
and ∂_B^δ is a coderivation. Then the lemmas of docs/HPLCoalgebra.md: K̂·N = D_K (N the number of
factors in ker p), p_δ K̂ = 0, and i_δ = the coalgebra map of the tree recursion g_m = −K pr₁ δ G.

  usage: [PMAX=3] python3 scripts/experiments/hpl_coalgebra.py MAXM {aff|sl2} N SEED
  e.g.   python3 scripts/experiments/hpl_coalgebra.py 4 aff 2 7
"""
import itertools, math, sys
from fractions import Fraction as Fr
from collections import defaultdict

MAXM = int(sys.argv[1]) if len(sys.argv) > 1 else 4
GNAME = sys.argv[2] if len(sys.argv) > 2 else "aff"   # aff: [a,b]=b ; sl2
NX = int(sys.argv[3]) if len(sys.argv) > 3 else 2      # C = k[x]/(x^NX) ⊗ Λ(dx)

# ---- Lie algebra g ----
if GNAME == "aff":
    gdim = 2
    def gbr(u, v):  # structure constants: [e0,e1]=e1
        t = {}
        if (u, v) == (0, 1): t[1] = Fr(1)
        if (u, v) == (1, 0): t[1] = Fr(-1)
        return t
elif GNAME == "sl2":
    gdim = 3  # h, e, f
    table = {(0, 1): {1: 2}, (0, 2): {2: -2}, (1, 2): {0: 1}}
    def gbr(u, v):
        if (u, v) in table: return {k: Fr(c) for k, c in table[(u, v)].items()}
        if (v, u) in table: return {k: Fr(-c) for k, c in table[(v, u)].items()}
        return {}
else:
    raise SystemExit("g?")

# ---- cdga C = (k[x]/(x^NX) ⊗ Λ(dx)) / (x^{NX-1}dx)  ⊗  Λ(θ),  |x|=0, |dx|=|θ|=1, dθ=0 ----
Cb = [(k, 0, t) for t in (0, 1) for k in range(NX)] + [(k, 1, t) for t in (0, 1) for k in range(NX - 1)]
def Cdeg(b): return b[1] + b[2]
def Cmul(b1, b2):
    (k1, e1, t1), (k2, e2, t2) = b1, b2
    if e1 + e2 > 1 or t1 + t2 > 1: return None
    k, ee = k1 + k2, e1 + e2
    if k >= NX or (ee == 1 and k >= NX - 1): return None
    return (Fr((-1) ** (t1 * e2)), (k, ee, t1 + t2))
def Cd(b):
    k, e, t = b
    if e == 1 or k == 0: return {}
    return {(k - 1, 1, t): Fr(k)}
def CK(b):   # SDR homotopy, with the sign for A[1] (K' = -K so that 1 - ip = QK' + K'Q, Q = -d)
    k, e, t = b
    if e == 1: return {(k + 1, 0, t): Fr(-1, k + 1)}
    return {}
HC = [(0, 0, 0), (0, 0, 1)]
def Cip(b):
    return {b: Fr(1)} if b in HC else {}

# ---- A = g ⊗ C ; basis (u, c) ; degree = deg c ; parity in A[1] = deg c + 1 ----
Ab = [(u, c) for u in range(gdim) for c in Cb]
NA = len(Ab); Aidx = {b: n for n, b in enumerate(Ab)}
deg = [Cdeg(b[1]) for b in Ab]
par = [(dd + 1) % 2 for dd in deg]
def lift(f):  # map on C → map on A (id_g ⊗ f), as dict index -> {index: coeff}
    return [{Aidx[(Ab[n][0], c)]: v for c, v in f(Ab[n][1]).items()} for n in range(NA)]
dA, KA, ipA = lift(Cd), lift(CK), lift(Cip)
Hb = [n for n in range(NA) if Ab[n][1] in HC]
def brA(m, n):
    (u, c), (v, c2) = Ab[m], Ab[n]
    pr = Cmul(c, c2)
    if pr is None: return {}
    s, cc = pr
    return {Aidx[(w, cc)]: s * x for w, x in gbr(u, v).items()}
# décalage: ℓ2(sa, sb) = (-1)^{|a|} s[a,b]   (odd, graded symmetric on A[1])
def l2(m, n):
    return {k: v * (-1) ** deg[m] for k, v in brA(m, n).items()}
# ℓ1 on A[1]: s a ↦ -s da  (odd)
def l1(m):
    return {k: -v for k, v in dA[m].items()}

# ---- generic SDR: conjugate (i, p, K) by a chain automorphism φ = 1 + Qh + hQ of (A, Q) ----
import random
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 7)
def tomat(f):
    Mx = [[Fr(0)] * NA for _ in range(NA)]
    for c in range(NA):
        for r, v in f[c].items(): Mx[r][c] += v
    return Mx
def matmul(X, Y):
    return [[sum((X[r][k] * Y[k][c] for k in range(NA) if X[r][k] != 0), Fr(0)) for c in range(NA)] for r in range(NA)]
def matinv(X):
    n = NA; aug = [row[:] + [Fr(int(r == c)) for c in range(n)] for r, row in enumerate(X)]
    for c in range(n):
        pv = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if pv is None:
            raise SystemExit("the random chain map φ is singular for this seed; try another SEED")
        aug[c], aug[pv] = aug[pv], aug[c]
        piv = aug[c][c]; aug[c] = [v / piv for v in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]; aug[r] = [a - f * b for a, b in zip(aug[r], aug[c])]
    return [row[n:] for row in aug]
def tocols(Mx):
    return [{r: Mx[r][c] for r in range(NA) if Mx[r][c] != 0} for c in range(NA)]
Qm = tomat([l1(n) for n in range(NA)])
hm = [[Fr(random.randint(-1, 1)) if deg[r] == deg[c] - 1 else Fr(0) for c in range(NA)] for r in range(NA)]
phi = [[Fr(int(r == c)) + a + b for c, (a, b) in enumerate(zip(ra, rb))] for r, (ra, rb) in enumerate(zip(matmul(Qm, hm), matmul(hm, Qm)))]
phii = matinv(phi)
KA = tocols(matmul(matmul(phi, tomat(KA)), phii))
ipA = tocols(matmul(matmul(phi, tomat(ipA)), phii))
iB = {b: {r: phi[r][b] for r in range(NA) if phi[r][b] != 0} for b in Hb}          # i' = φ|_H
pB = [{b: phii[b][c] for b in Hb if phii[b][c] != 0} for c in range(NA)]           # p' = p φ^{-1}
   # B = image of ip

# bracket on A: [u⊗c, v⊗c'] = [u,v] ⊗ c c'
# ---- graded-commutative monomials ----
def sort_sign(lst):
    """sort a list of basis indices with Koszul sign; None if an odd index repeats"""
    lst = list(lst); s = 1
    for a in range(len(lst)):
        for b in range(len(lst) - 1 - a):
            if lst[b] > lst[b + 1]:
                if par[lst[b]] and par[lst[b + 1]]: s = -s
                lst[b], lst[b + 1] = lst[b + 1], lst[b]
    for a in range(len(lst) - 1):
        if lst[a] == lst[a + 1] and par[lst[a]]: return None
    return s, tuple(lst)

def prod(vecs):
    """product of a list of vectors (dicts index->coeff) in Sym(A[1])"""
    out = defaultdict(Fr)
    for combo in itertools.product(*[list(v.items()) for v in vecs]):
        c = Fr(1); idxs = []
        for k, v in combo: c *= v; idxs.append(k)
        r = sort_sign(idxs)
        if r is None: continue
        out[r[1]] += r[0] * c
    return {k: v for k, v in out.items() if v != 0}

def add(a, b, s=Fr(1)):
    out = defaultdict(Fr, a)
    for k, v in b.items(): out[k] += s * v
    return {k: v for k, v in out.items() if v != 0}

def linext(F):
    def G(el):
        out = {}
        for mono, c in el.items():
            out = add(out, F(mono), c)
        return out
    return G

def e(n): return {n: Fr(1)}

def odd_derivation(f):  # f: index -> vector, odd
    def D(mono):
        out = {}
        for j in range(len(mono)):
            s = (-1) ** sum(par[mono[l]] for l in range(j))
            vecs = [e(x) for x in mono]; vecs[j] = f(mono[j])
            out = add(out, prod(vecs), Fr(s))
        return out
    return linext(D)

def coder2(f2):  # coderivation from odd ℓ2
    def D(mono):
        out = {}
        m = len(mono)
        for a in range(m):
            for b in range(a + 1, m):
                rest = [mono[l] for l in range(m) if l not in (a, b)]
                # sign of reordering mono -> (a, b, rest)
                order = [a, b] + [l for l in range(m) if l not in (a, b)]
                s = perm_sign(order, mono)
                out = add(out, prod([f2(mono[a], mono[b])] + [e(x) for x in rest]), Fr(s))
        return out
    return linext(D)

def perm_sign(order, mono):
    s = 1
    for p in range(len(order)):
        for q in range(p + 1, len(order)):
            if order[p] > order[q] and par[mono[order[p]]] and par[mono[order[q]]]: s = -s
    return s

def Khat_mono(mono):
    m = len(mono); out = {}
    for j in range(m):
        s = (-1) ** sum(par[mono[l]] for l in range(j))
        others = [l for l in range(m) if l != j]
        for r in range(len(others) + 1):
            w = Fr(math.factorial(r) * math.factorial(m - 1 - r), math.factorial(m))
            for R in itertools.combinations(others, r):
                vecs = [ipA[mono[l]] if l in R else e(mono[l]) for l in range(m)]
                vecs[j] = KA[mono[j]]
                out = add(out, prod(vecs), w * s)
    return out
Khat = linext(Khat_mono)
d_hat = odd_derivation(lambda n: l1(n))
delta = coder2(l2)
ip_hat = linext(lambda mono: prod([ipA[x] for x in mono]))

def all_monos(m, idxs):
    out = []
    for c in itertools.combinations_with_replacement(idxs, m):
        if sort_sign(c) is not None: out.append(tuple(c))
    return out

# ---- sanity ----
ok = True
for m in range(1, 4):
    for mono in all_monos(m, range(NA)):
        x = {mono: Fr(1)}
        D = lambda y: add(d_hat(y), delta(y))
        if D(D(x)): ok = False; print("(∂+δ)² ≠ 0 on", mono); break
print("(∂+δ)²=0 on Sym^≤3:", ok)
# SDR identity on Sym: 1 - ip_hat = ∂K̂ + K̂∂ ; K̂²=0
for m in range(1, MAXM + 1):
    bad = 0
    for mono in all_monos(m, range(NA)):
        x = {mono: Fr(1)}
        lhs = add(x, ip_hat(x), Fr(-1))
        rhs = add(d_hat(Khat(x)), Khat(d_hat(x)))
        if add(lhs, rhs, Fr(-1)): bad += 1
        if Khat(Khat(x)): bad += 1000
    print("m=%d  SDR identity + K̂²=0 failures: %d" % (m, bad))

# ---- unshuffle coproduct (reduced) ----
def cop(mono):
    m = len(mono); out = defaultdict(Fr)
    for k in range(1, m):
        for S in itertools.combinations(range(m), k):
            T = [l for l in range(m) if l not in S]
            s = perm_sign(list(S) + T, mono)
            r1 = sort_sign([mono[l] for l in S]); r2 = sort_sign([mono[l] for l in T])
            if r1 is None or r2 is None: continue
            out[(r1[1], r2[1])] += s * r1[0] * r2[0]
    return {k: v for k, v in out.items() if v != 0}
def cop_el(el):
    out = defaultdict(Fr)
    for mono, c in el.items():
        for k, v in cop(mono).items(): out[k] += c * v
    return {k: v for k, v in out.items() if v != 0}
def tensor_apply(F, G, tens, degG=0):
    out = defaultdict(Fr)
    for (u, v), c in tens.items():
        s = (-1) ** (degG * sum(par[x] for x in u))
        Fu, Gv = F({u: Fr(1)}), G({v: Fr(1)})
        for a, ca in Fu.items():
            for b, cb in Gv.items(): out[(a, b)] += s * c * ca * cb
    return {k: v for k, v in out.items() if v != 0}
def tadd(a, b, s=Fr(1)):
    out = defaultdict(Fr, a)
    for k, v in b.items(): out[k] += s * v
    return {k: v for k, v in out.items() if v != 0}

def series(step, start, maxk):
    tot, cur = dict(start), dict(start)
    for _ in range(maxk):
        cur = step(cur)
        if not cur: break
        tot = add(tot, cur)
    return tot
mK = lambda y: {k: -v for k, v in Khat(delta(y)).items()}      # −K̂δ
mD = lambda y: {k: -v for k, v in delta(Khat(y)).items()}      # −δK̂
i_hat = linext(lambda mono: prod([iB[t] for t in mono]))
i_delta = lambda x: series(mK, i_hat(x), MAXM)
p_hat = linext(lambda mono: prod([pB[t] for t in mono]))
p_delta = lambda x: p_hat(series(mD, x, MAXM))
dB_delta = lambda x: p_hat(add(d_hat(x), delta(i_delta(x))))     # ∂_B + p δ i_δ  (∂_B = 0 on harmonic)

print("i_δ coalgebra map? (Δ̄ i_δ = (i_δ⊗i_δ)Δ̄ on Sym^m(B[1]))")
for m in range(2, MAXM + 1):
    bad = []
    for mono in all_monos(m, Hb):
        x = {mono: Fr(1)}
        lhs = cop_el(i_delta(x)); rhs = tensor_apply(i_delta, i_delta, cop(mono))
        if tadd(lhs, rhs, Fr(-1)): bad.append(mono)
    print("  m=%d: %d/%d monomials fail" % (m, len(bad), len(all_monos(m, Hb))), [[Ab[t] for t in b] for b in bad[:2]])
import os
PMAX = int(os.environ.get("PMAX", MAXM))
print("p_δ coalgebra map? (Δ̄ p_δ = (p_δ⊗p_δ)Δ̄ on Sym^m(A[1]))")
for m in range(2, PMAX + 1):
    bad = []
    for mono in all_monos(m, range(NA)):
        x = {mono: Fr(1)}
        lhs = cop_el(p_delta(x)); rhs = tensor_apply(p_delta, p_delta, cop(mono))
        if tadd(lhs, rhs, Fr(-1)): bad.append(mono)
    print("  m=%d: %d/%d monomials fail" % (m, len(bad), len(all_monos(m, range(NA)))), [[Ab[t] for t in b] for b in bad[:2]])
print("∂_B^δ coderivation? (Δ̄ D = (D⊗1 + 1⊗D)Δ̄ on Sym^m(B[1]))")
ident = lambda y: y
for m in range(2, MAXM + 1):
    bad = []
    for mono in all_monos(m, Hb):
        x = {mono: Fr(1)}
        lhs = cop_el(dB_delta(x))
        rhs = tadd(tensor_apply(dB_delta, ident, cop(mono)), tensor_apply(ident, dB_delta, cop(mono), 1))
        if tadd(lhs, rhs, Fr(-1)): bad.append(mono)
    print("  m=%d: %d monomials fail" % (m, len(bad)))

# ---- content: size of the corrections, by target arity ----
for m in range(2, MAXM + 1):
    cnt = defaultdict(int)
    for mono in all_monos(m, Hb):
        y = add(i_delta({mono: Fr(1)}), i_hat({mono: Fr(1)}), Fr(-1))
        for mo in y: cnt[len(mo)] += 1
    print("  i_δ − î on Sym^%d(B): nonzero terms by target arity %s" % (m, dict(cnt)))
for m in range(2, min(MAXM, 3) + 1):
    cnt = defaultdict(int)
    for mono in all_monos(m, range(NA)):
        y = add(p_delta({mono: Fr(1)}), p_hat({mono: Fr(1)}), Fr(-1))
        for mo in y: cnt[len(mo)] += 1
    print("  p_δ − p̂ on Sym^%d(A): nonzero terms by target arity %s" % (m, dict(cnt)))

# ---- the lemmas of docs/HPLCoalgebra.md (Lemma 1, Lemma 2, Prop A) ----
# N = even derivation extension of π_W = 1 − ip (counts factors in W = ker p); D_K = odd derivation of K.
piW = [add(e(n), ipA[n], Fr(-1)) for n in range(NA)]
def even_derivation(f):
    def D(mono):
        out = {}
        for j in range(len(mono)):
            vecs = [e(x) for x in mono]; vecs[j] = f(mono[j])
            out = add(out, prod(vecs))
        return out
    return linext(D)
Nop = even_derivation(lambda n: piW[n])
DK = odd_derivation(lambda n: KA[n])
bad = [0, 0, 0]
for m in range(1, MAXM + 1):
    for mono in all_monos(m, range(NA)):
        x = {mono: Fr(1)}
        if add(Khat(Nop(x)), DK(x), Fr(-1)): bad[0] += 1                    # Lemma 1: K̂ N = D_K
        if p_delta(Khat(x)): bad[1] += 1                                    # Lemma 2: p_δ K̂ = 0
print("Lemma 1 (K̂·N = D_K) failures:", bad[0], "  Lemma 2 (p_δ K̂ = 0) failures:", bad[1])
# Prop A: i_δ equals the coalgebra map G whose corestriction g satisfies the tree recursion
#   g = i on Sym¹,  g = −K pr₁ δ G on Sym^{≥2}.
from functools import lru_cache
def pr1(el): return {k: v for k, v in el.items() if len(k) == 1}
def vec_of(el): return {k[0]: v for k, v in el.items()}
@lru_cache(maxsize=None)
def g_mono(mono):
    if len(mono) == 1: return tuple(iB[mono[0]].items())
    y = vec_of(pr1(delta(dict(G_mono_t(mono, True)))))   # δ has no linear part: the one-block term drops
    out = defaultdict(Fr)
    for k, v in y.items():
        for k2, v2 in KA[k].items(): out[k2] -= v * v2
    return tuple((k, v) for k, v in out.items() if v != 0)
def partitions(s):
    if not s: yield []; return
    first, rest = s[0], s[1:]
    for p in partitions(rest):
        for j in range(len(p)): yield p[:j] + [[first] + p[j]] + p[j + 1:]
        yield [[first]] + p
@lru_cache(maxsize=None)
def G_mono_t(mono, proper=False):
    out = {}
    for P in partitions(list(range(len(mono)))):
        if proper and len(P) == 1: continue
        order = [l for B in P for l in B]
        s = perm_sign(order, mono)
        out = add(out, prod([dict(g_mono(tuple(mono[l] for l in B))) for B in P]), Fr(s))
    return tuple(out.items())
def G_mono(mono): return dict(G_mono_t(mono))
badA = 0
for m in range(1, MAXM + 1):
    for mono in all_monos(m, Hb):
        if add(i_delta({mono: Fr(1)}), G_mono(mono), Fr(-1)): badA += 1
print("Prop A (i_δ = tree-recursion coalgebra map) failures:", badA)
