# 次段階の未認証研究メモ

状態: **UNVERIFIED**

以下は次段階の検討資料。BAK R2の認証対象9定理には含まれない。
式の導出、係数の改善案、数値反例探索の記述を含むが、この記録ではLean検証・独立CI・正式統合を確認していない。
既存の認証結果から、以下の新しい目標や近似テンソル化・MLSIを認証済みとして扱うことはできない。

原メモを以下に保持する。

---

# Refinement after frozen BAK

Mathematical derivation only. No Lean theorem, CI, or GitHub state is asserted
here. BAK.lean is unchanged by these notes.

## 1. Replace the factor 2 by 1+lambda

For positive x,y,z and lambda>0, scaled Young plus the BAJ three-point identity
gives, with r=y/z,

    D(x,z) <= (1+lambda) D(x,y) + z H_lambda(r),
    H_lambda(r) = lambda r^(1+1/lambda) - (lambda+1) r + 1.

H(1)=H'(1)=0 and H''(r)=(1+1/lambda) r^(1/lambda-1). If alpha>=1 and
r lies in [alpha^-1,alpha], Taylor's integral remainder therefore gives

    H_lambda(r) <= (1/2)(1+1/lambda) alpha^|1/lambda-1| (r-1)^2.

For 0<lambda<=1, only 0<r<=alpha is needed: the segment between r and 1
has the same upper curvature bound. Actual Wilson mean ratios obey r<=Alpha
by BAH law_compare_nonneg; the reverse comparison gives the lower ratio bound
when it is needed. AZZ alpha_bounds provides Alpha>=1.

Combining this estimate with BAK law_mean_square yields the proposed refinement

    D(mean_U g,mean_V h)
      <= (1+lambda) integral D(g,h) dLaw_U
         + C(Alpha,lambda) (Alpha-1)^2 Ent_LawV(h),
    C(alpha,lambda)=(1+1/lambda) alpha^|1/lambda-1|.

At fixed lambda, C tends to 1+1/lambda as alpha tends to 1. For lambda in (0,1]
this is O(1/lambda). Writing c=alpha-1 and selecting lambda=c for 0<c<=1,
alpha^(1/c-1)<=exp(1), hence C*c^2 <= exp(1)*(c+c^2), while the first
coefficient becomes 1+c. Thus the loss can approach 1 at weak influence.

## 2. A polynomial route may be easier to formalize

Use lambda=1/n for an integer n>=1. No real-power Taylor theorem is then needed:

    r^(n+1)-(n+1)r+n
      = (r-1)^2 sum_{k=0}^{n-1} (n-k) r^k.

For 0<r<=alpha and alpha>=1, the weighted geometric sum is bounded by
alpha^(n-1)*n*(n+1)/2. The proposed scalar estimate becomes

    D(x,z) <= (1+1/n)D(x,y)
       + ((n+1)/2)*alpha^(n-1)*(y-z)^2/z.

Its law-entropy coefficient is (n+1)*alpha^(n-1)*(alpha-1)^2. n=1 recovers
frozen BAK exactly. n=2 gives factor 3/2 and error 3*alpha*(alpha-1)^2.
Taking n of order 1/(alpha-1) makes both excess coefficients of order
alpha-1. More explicitly, if c=alpha-1>0 and n=ceil(1/c), then 1/n<=c,
alpha^(n-1)<=exp(1), and the entropy-error coefficient is at most
exp(1)*(c+2*c^2). The exact weighted-polynomial identity and its upper bound are the
smallest concrete next scalar lemmas. Exp(n log r)=r^n handles the Young step.

## 3. Toward actual two-refresh entropy propagation

Assume e != f, e,f belong to the fixed finite set S, V has the fixed exterior,
and g is continuous with a positive uniform lower bound. Put

    mu = Law_f(V), nu = Law_e(V), U_eta = Patch_f(V,eta),
    g_eta(x) = g(Patch_e(U_eta,x)),
    H(x) = integral g_eta(x) dmu(eta),
    F(eta) = integral g_eta(x) dLaw_e(U_eta)(x),
    z = integral H dnu.

Use entropy<=contrast at the fixed z, then the refined two-observable bound
with g_eta and H. Density comparison and Fubini would give

    Ent_mu(F)
      <= (1+lambda)*alpha_ef * integral Ent_mu(g_.(x)) dnu(x)
         + C(alpha_ef,lambda)*(alpha_ef-1)^2*Ent_nu(H).

Joint convexity of entropy (another application of joint-mean Jensen and
Fubini) gives Ent_nu(H)<=integral Ent_nu(g_eta) dmu(eta). For each x,
Patch_e(Patch_f(V,eta),x)=Patch_f(Patch_e(V,x),eta). Then BAH entropy
comparison on the f fibre introduces alpha_fe, while comparison on the
e fibre introduces alpha_ef for the second term. This yields the credible,
not formally verified, target

    BE_f(R_e g)(V)
      <= (1+lambda)*alpha_ef*alpha_fe * R_e(BE_f g)(V)
         + C(alpha_ef,lambda)*alpha_ef*(alpha_ef-1)^2 * R_f(BE_e g)(V).

At alpha_ef=alpha_fe=1, lambda can tend to zero and the first coefficient
tends to 1, as required for the product-law commuting case. Frozen BAK alone
would supply the same route with factor 2 on the first term. The refined
family is useful because that fixed factor can obstruct iteration.

## 4. Exact remaining formal obligations

- The scalar curvature bound or the weighted-polynomial identity/bound.
- Continuity, positivity and integrability of H, F, and all contrast kernels.
- Fubini on the two compact Haar-law fibres and entropy convexity under the
  outer averaging operation.
- Actual distinct-edge patch commutation and preservation of the fixed
  exterior under each patch, with e,f in S as explicit hypotheses.
- Both directed actual-law entropy comparisons, keeping alpha_ef and
  alpha_fe distinct.

Do not integrate pairwise contrasts blindly: integral D(F(eta),F(zeta))
against two independent copies includes an extra reverse-entropy term and
does not recover the desired entropy exactly, even for product laws.

Even a proved one-step target still requires a separate contraction/matrix
argument and coefficient conditions for approximate tensorization or MLSI.
No weak-coupling/continuum extrapolation follows from this note.

## 5. Limited numerical diagnostics

With fixed random seeds, 10,000 positive scalar examples obeying the required
mean-ratio interval showed no violation of the refined triangle inequality.
Another 12,000 strictly positive 3x4 finite joint probability laws, including
near-product laws, showed no violation of the proposed two-refresh inequality
when both directed alpha values were computed from the actual conditional
probabilities. The largest observed lhs/rhs was about 0.98949. These are only
floating-point counterexample searches: they establish neither a general
theorem nor any Wilson-specific or physical conclusion.
