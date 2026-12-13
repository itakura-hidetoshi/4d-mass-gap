# BAO mathematical route — candidate, not certified

Do not promote before BAN separate-runner certification, merge, and published canonical cache. The current parent is only Sandbox-certified. The goal is a numerical volume-uniform budget for the *same* P/Q appearing in BAN, not the AZZ gamma/kappa directly.

Choose n = k+1 = 36 (k=35), |beta| <= 1/6912. For distinct e,f, let c_ef be the genuine shared plaquette count and x=epsilon_ef=4|beta| c_ef. Existing AYU/AZX facts: c_ef is symmetric, c_ef <= 6, sum_{f in S.erase e} c_ef <=18. Hence x <= 1/288 and sum x <= 1/96. If x>0 then c_ef >=1. BAN P and Q vanish on the diagonal and x=0.

For active e,f, alpha,b>=1, alpha,b<=exp x by AZZ and symmetry. From AZX_gamma_linear and AZZ_entry_bounds, alpha*b-1 <= (12/5)x. Thus P=(37/36)alpha*b-1 <= c_ef/36+(37/36)(12/5)x, including inactive pairs with the diagonal excluded. P is symmetric, so the incoming column sum is bounded by 18/36+(37/36)(12/5)(1/96) <=3/5.

For active e,f, exp x <= 1/(1-x) <=2, alpha-1 <=exp x-1 <=x exp x <=2x, and alpha^36 <= exp(36x) <=1/(1-36x)<=2. Therefore Q=37 alpha^36(alpha-1)^2 <=296 x^2 <=(296/288)x. The outgoing row sum is <=296/(288*96)<=1/20. Both bounds are uniform in S and exterior A. The budget sum is 13/20, margin 7/20. This explicit regime is a sufficient candidate, not an optimal threshold or certified theorem.

Use AZX_exp_rational_bound, AZX_exp_sub_one_le, AZX_count_symm/count_cap, AYU_row_count, AZX_epsilon_row and AZZ_entry_bounds; check exact Lean API before elaboration. Keep diagonal and inactive zeros explicit. No new axiom, no assumption weakening. After coefficient certification, separately prove convexity under genuine random-scan averaging, finite-volume convergence of entropy, and telescoping to approximate tensorization. The local sum estimate is not itself MLSI or the continuum physical mass gap.
