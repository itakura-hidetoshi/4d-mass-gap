# AZJ: genuine Wilson heat-bath Dirichlet and variance balance

Status: candidate, NOT certified. Parent canonical AZI: c6e1312352e71ec750bef3f4227c2a058d8983c8. Scope: finite subsets of the genuine integer-lattice SU(2) edge configuration space, fixed exterior, and continuous real-valued observables. No physical Hamiltonian or continuum claim.

## Mandatory Yoshida-type route

- N. Yoshida, The equivalence of the log-Sobolev inequality and a mixing condition for unbounded spin systems on the lattice, Ann. IHP Probab. Stat. 37 (2001), 223–243, DOI 10.1016/S0246-0203(00)01066-9. Specific ferromagnetic unbounded-spin hypotheses; not an automatic Wilson theorem.
- D. W. Stroock and B. Zegarlinski, The logarithmic Sobolev inequality for continuous spin systems on a lattice, JFA 104 (1992), 299–326, DOI 10.1016/0022-1236(92)90003-2. Compact/continuous-spin specification and mixing conditions must be verified.
- L. Wu, Poincare and transportation inequalities for Gibbs measures under the Dobrushin uniqueness condition, Ann. Probab. 34 (2006), 1960–1989, DOI 10.1214/009117906000000368, https://arxiv.org/abs/math/0611635. Dobrushin-to-spectral-gap route for the actual conditional-update dynamics.
- H. Shen, R. Zhu, X. Zhu, A stochastic analysis approach to lattice Yang–Mills at strong coupling, CMP 400 (2023), 805–851, DOI 10.1007/s00220-022-04609-1, https://arxiv.org/abs/2204.12737. Langevin dynamics, functional inequalities, strong-coupling lattice mass gap; match action normalization and distinguish Langevin, heat bath, and physical transfer matrix.
- P. Caputo, G. Menz, P. Tetali, Approximate tensorization of entropy at high temperature, AFST 24 (2015), 691–716, DOI 10.5802/afst.1460. Entropy factorization route, with exact reference-space and density assumptions to be checked.

## Exact operator-identification target
Use certified AYY/AYZ/AZF and AZI, with AYO/AYP/AYR available for later information-dissipation transport. Let mu = Single beta S A, P_D = genuine Wilson refresh R beta D, D subset S. Prove idempotence, symmetry, conditional block variance V_D = P_D(f^2)-(P_D f)^2 >= 0, integrated variance decomposition and the unnormalized rate-one-per-edge generator L_S = sum_{e in S}(P_e-I). Prove E_S(f,f) = sum_e mu(V_e) = -mu(f L_S f) >= 0. This is not yet a Poincare inequality.

## Next required coercivity targets (unproved)
1. Actual one-step coupled scan mismatch contraction from AYU–AZC, using certified q=72|beta| < 1. Need row/column or appropriate weighted oscillation bounds; verify symmetry of incidence before switching norms.
2. Rate-one-per-edge generator gap via reversible positive scan and decay of oscillations, or an equivalent variance factorization. Target Var_mu(f) <= C(q) sum_e mu(V_e), with C independent of S and exterior A. A proposed target C=1/(1-q) must be established, not assumed; random-scan normalization introduces |S|. Prove all necessary L2 extension/density separately.
3. Connect the same conditional sigma algebra, law and density to AYO/AYP/AYR. Separate bounded-density entropy decay, approximate entropy tensorization/modified LSI and differential LSI; do not infer the latter from Poincare alone. The full heat-bath jump form on a non-atomic compact group need not satisfy a classical Gross LSI with uniform constant.
4. Transport finite uniform estimates to the unique AZI infinite-volume law under justified convergence. Keep the physical transfer-matrix/Hamiltonian gap and the continuum limit as separate obligations.

## Governance
Append-only. No assumption weakening, sorry, new axioms, native_decide or warning suppression. Exact fixed Lean/mathlib/KuuOS CodeAI; actual full-source Lean MCP followed by direct Lean; independent runner before formal merge. AZI canonical cache relay must be verified before AZJ Sandbox evaluation.
