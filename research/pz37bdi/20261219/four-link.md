# BDI — Spatial plaquette at separation two

Analytic proof, 2026-12-19 JST. Baseline BDH R3, e6dd269c1841d57dfe684e9d282b91a8e22caa2c.
The four-link evaluation below is a mathematical argument. It is not a Lean certificate.
In particular the BDI strictness lemma takes the conditional moment as a hypothesis.

## Setting

Use the unique strong-coupling Gibbs probability μ of the repository, |β| ≤ 1/6912.
The one-face energy is E(h) = 1 − χ(h), χ = Re tr / 2 on SU(2).
Write L(h) = exp(−β E(h)). The incident-face weight is the product of L over the
finite set of incident plaquettes, counting each plaquette once. The reference
measure on the refreshed positive links is product probability Haar.
These conventions are those of specialUnitaryWilsonPlaquetteEnergy,
p4Q2PZ37AYE_action, p4Q2PZ37AYF_weight and p4Q2PZ37AYF_conditional.

Let w be the BDD spatial plaquette (directions 2,1 at the origin), m = μ(w),
x = w − m, x_n(U) = x(τ_{−n e₀} U). BDB identifies m with the unswapped
plaquette mean. BDD gives x ∘ Θ = x and σ² = μ(x²) > 0. BCX gives μ(x₁²) = σ².
The connected correlation in question is C₂ = μ(x x₂).
For the BDG realization j,A let K be the vacuum complement and B = A|K.
Then jx ∈ K and

$$C_2=\langle jx,A^2jx\rangle=\|B jx\|^2.$$

For every continuous past-local F (spatial links at times ≤ 0, temporal links starting
at times < 0), g = F ∘ Θ is front-local. Indeed a temporal link starting at t maps
to one starting at −t−1, and spatial links at t map to −t. Involutivity and BDG give

$$|\mu(F x_1)|^2 = |\langle jg,A jx\rangle|^2
 \le \|jg\|^2 C_2 \le \|F\|_\infty^2 C_2.$$

The last bound follows from the OS integral and probability normalization.

## β = 0

All conditional densities are 1. Refresh the full finite reflected support of any
centered front-local f. The two-step translate is unchanged since its support
starts at time ≥ 2 and the reflected support is at times ≤ 0. The refreshed mean
of f ∘ Θ is independent of the exterior. DLR therefore factors the two-point
integral, and the translated mean is zero. Thus C₂ = 0. Applying BDH to **all**
such f yields B = 0 and no nonzero vector in the logarithmic series domain on K.
This is compatible with σ² > 0.

## One-link calculation for either sign of nonzero β

Use probability Haar dh and set

$$ Z=\int L(h)\,dh>0,\quad r=\int \chi(h)L(h)\,dh,\quad \rho=r/Z.$$

Changing h to −h yields

$$r=e^{-\beta}\int\chi(h)\sinh(\beta\chi(h))\,dh.$$

The integrand multiplied by β is nonnegative everywhere and strictly positive
near the identity for β ≠ 0. Haar assigns positive measure to this open set.
Consequently βr > 0. In particular r⁴ > 0 even at negative β. Also |ρ| ≤ 1.
For h in SU(2), Cayley–Hamilton gives h + h⁻¹ = tr(h) I, and unitarity and
determinant one make tr(h) real. Haar inversion and L(h⁻¹)=L(h) imply

$$\int hL(h)\,dh=\int h^{-1}L(h)\,dh=rI.$$

All matrix integrals can be read entrywise. For a fixed V in SU(2), put u=hV.
Then integrating u or u⁻¹ against L(Vu⁻¹) du yields rV or rV⁻¹ respectively.

## Conditional test on the four spatial edges

Let D be the four distinct stored positive spatial links of w, and k the size
of its incident plaquette set. For e=(s,i) in D write u_e=U_e, t_s=U_(s,0) and

$$V_e=t_s U_{(s+e_0,i)}t_{s+e_i}^{-1}.$$

Each e has precisely one forward temporal face, based at s with axes (0,i).
Its boundary is V_e u_e⁻¹. These four faces are distinct and each contains
only one D link. Every other incident face is spatial at time 0 or the backward
temporal face based at s−e₀. Thus the sum R of the energies of all remaining
incident faces is past-local, including its dependence on the four refreshed
links. All V_e and x₁ are exterior to D. For exterior A the exact conditional
normalizer is

$$z(A)=\int e^{-\beta R}\prod_{e\in D} L(V_e u_e^{-1})\prod_{e\in D}du_e,
 \qquad 0<z(A)\le M=e^{2k|\beta|}.$$

Use the continuous past-local test

$$F=(w-\rho^4 m)e^{\beta R}.$$

In the conditional numerator the factor involving R cancels pointwise.
The four remaining integrations factor by Fubini and multilinearity of the
matrix product and real trace. The order of the four letters is unchanged.
Each stored letter, forward or inverse, contributes one factor r and the
corresponding V letter. In the closed word the temporal transports cancel at
each intermediate vertex, leaving conjugation at the base vertex. Its character
is w₁. The constant term integrates to ρ⁴m Z⁴ = r⁴m. Hence

$$\gamma_D F(A)=\frac{r^4(w_1(A)-m)}{z(A)}=\frac{r^4 x_1(A)}{z(A)}.$$

This is the exact additional input to p4Q2PZ37BDI_strict with g = F ∘ Θ.
In particular the subtraction in F is essential because z need not be constant.
DLR and exterior measurability yield

$$\mu(Fx_1)=r^4\mu(x_1^2/z)\ge r^4\sigma^2/M>0.$$

Since |F| ≤ 2 exp(2(k−4)|β|), the OS estimate yields the explicit bound

$$C_2\ge \frac{r^8(\sigma^2)^2}{4 M^2\exp(4(k-4)|\beta|)}>0.$$

## Surviving vector

For 0 < |β| ≤ 1/6912 let v = jx in K and P = B².
The vector y = Pv is nonzero because ⟨v,y⟩ = C₂ > 0.
BDH_series gives convergence of the logarithmic series on y. Equivalently in
ordinary spectral calculus on (ker P)ᗮ, y belongs to the operator domain of
−(1/2) log P since λ log λ extends boundedly at 0 and y has zero kernel component.
This last spectral interpretation is separate from the Lean series statement.
There is no assertion of a normalizable energy eigenvector, one-step positivity,
or a continuum limit.
