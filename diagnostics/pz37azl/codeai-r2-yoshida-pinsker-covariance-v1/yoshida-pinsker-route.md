# AZL: density-upper-bound-free Yoshida-type entropy covariance

Candidate only. Parent AZK canonical 9251b1f317af205767ab774afe1cb8537621a726. Yoshida's unbounded ferromagnetic spin-system proof architecture (2001, Lemma 3.6) remains the motivation, not a transferred theorem.

For all x>=0, the scalar target is 3(x-1)^2 <= 2(x+2) klFun(x). Subtract (3/2)(x-4+9/(x+2)) from klFun(x). The second derivative on x>0 is 1/x-27/(x+2)^3 >=0, since (x+2)^3-27x=(x-1)^2(x+8). Convexity, continuity at 0 and the zero derivative at 1 give the scalar bound. Weighted Young yields t|x-1| <= (t^2/2)(x+2)/3 + klFun(x). For a probability density r>=0 with E r=1 and finite integrable entropy, E[(r+2)/3]=1. Set t=E|r-1| to obtain the sharp Pinsker bound E|r-1| <= sqrt(2 E klFun(r)). No bound on r is assumed; the abstract result permits unbounded densities. Also specialize to Radon-Nikodym derivatives under finite KL.

Finite and cylinder-DLR Wilson covariances then use AZK centered factor, AZF/AZH centered refresh oscillation, AZG geometric separation, and q=72|beta|<1. The coefficient for bounded O supported on F is 2 M |F| q^(d+1)/(1-q), multiplied by sqrt(2 entropy). Wilson specialization remains on continuous local nonnegative normalized densities. Extension of the Wilson DLR identity to arbitrary measurable unbounded local densities requires an additional approximation argument; not claimed here.

Next: block conditional variance/entropy factorization and volume-uniform coercivity; verify row and column influence control, update-generator normalization, L2 extension, and distinguish jump MLSI, diffusion LSI, and physical Hamiltonian gap. No automatic transfer from ferromagnetic unbounded spins to nonabelian Wilson SU(2). No continuum gap claim.

Append-only, fixed source and parent receipts, real full-source Lean MCP before direct Lean, independent runner before formal merge. No sorry, new axioms, weakening or warning suppression.
