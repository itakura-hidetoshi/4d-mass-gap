# BBM and BBN proof plan after BBL R1

Status is research only. These deductions have not been checked by Lean. The pinned parent is cc6e959c9a3586ae6361a7f64d1d65317ba7bfbb. BBK and BBL supply the deterministic extraction and finite prefix cover. BBJ supplies the finite positive subseries estimate.

## BBM. Count marked positions before summing

Retain every hypothesis of p4Q2PZ37BBJ_entropy_yoshida. Put $D=B_d(F)\subseteq S$, assume $D\cap B_r(J)=\varnothing$, and write $m=|S|>0$, $k=r+1$. Use all words on $S$, including the empty word. Call a word crossing when its final tracked dependency set intersects $D$. Tracking gives a necessary condition for a nonzero residual. It can overestimate actual influence.

The finite cover from p4Q2PZ37BBL_prefix has at most $|J|18^{k-1}$ patterns of length $k$. For a fixed pattern $p$, a witness in a word of length $n$ specifies a $k$-subset of the $n$ positions via the image of the increasing time map on the first $k$ indices. The increasing enumeration of that image is unique. At fixed positions the labels are prescribed. Deleting those positions injects the compatible words into the $m^{n-k}$ free words. A prescribed label outside $S$ leaves no compatible word. Thus for $n\ge k$ the cap in p4Q2PZ37BBL_count can be taken as $\binom nk m^{n-k}$. For $n<k$ the cap is zero. Multiple witnesses only overcount.

A Lean implementation can first prove injectivity on a fixed fiber using restriction to the complement of the chosen positions. Count increasing position sets with Finset.powersetCard. Use a union bound over these sets, so no choice of a unique witness is needed. Use the finite subtype of S for total words. The product count is exact for each pattern with labels in S when marking a particular embedding.

For $t\ge0$, all word weights sum to $e^{-mt}\sum_{n\ge0}(mt)^n/n!=1$. For a single pattern the upper bound on the marked mass is

$$e^{-mt}\sum_{n\ge k}\binom nk m^{n-k}\frac{t^n}{n!}
=\frac{t^k}{k!}e^{-mt}\sum_{j\ge0}\frac{(mt)^j}{j!}=\frac{t^k}{k!}.$$

For each cutoff $N$, choose $W_N$ to contain every noncrossing word of length at most $N$. Partition the finite layers and apply BBJ before taking limits. The omitted mass is exactly the crossing mass through $N$ plus the total mass above $N$. Only the latter tends to zero by the exponential series. This avoids an infinite sum of function-valued refresh terms. The resulting scalar crossing mass satisfies

$$P_{\rm cross}\le\min\{1, |J|18^{k-1}t^k/k!\}.$$

The finite checks in check_prefix.py exhaust path graphs with two to five vertices, source zero, every positive target, and word lengths zero through six. They cover 70 layers, 96,820 words, 23,828 crossings and 59,112 marked embeddings. These graphs test counting logic only.

## BBN. Interpolate two time regimes

Put $\gamma=7/40$, $A_0=\sqrt{2H_\mu(u)}$, $X=MA_0e^{-\gamma t}$ and $Z=2M|F|q^{d+1}A_0e^{-\gamma t}/(1-q)$. For any $\lambda>0$, the exponential series gives $P_{\rm cross}\le (|J|/18)\exp(18e^\lambda t-\lambda k)$. Set $v=18e^\lambda$, $Y_0=2M|J|/18$. The BBJ limit would give the following bound for its left hand side $L$.

$$L\le \min(X,Y_0e^{vt-\lambda k}+Z)
\le Z+(MA_0)^{1-\theta}Y_0^\theta
  e^{-[\gamma-\theta(\gamma+v)]t-\theta\lambda k}.$$

Use $\min(x,y+z)\le z+\min(x,y)$ and $\min(x,y)\le x^{1-\theta}y^\theta$ for nonnegative arguments. Handle zero factors directly. Any $0<\theta<\gamma/(\gamma+v)$ works. Taking $\theta=\gamma/(2(\gamma+v))$ leaves time exponent $7/80$. Optimize only after checking the admissible block radius. For example, if graph distance is $R\ge1$ and the required block fits in S, take $d=\lfloor(R-1)/2\rfloor$ and $r=R-1-d$. The disjointness follows by concatenation of paths in the undirected interaction graph. Both $d+1$ and $k$ are at least $R/2$. The graph interpretation and the available boundary buffer must be established in Lean before this corollary is used.

For continuous bounded local $f$ with $|f|\le L_f$ and $L_f>0$, take $u=1+(f-\mu f)/(2L_f)$. Then $0\le u\le2$, mass is one, and $H_\mu(u)\le\log 2$. Linearity, preservation of constants and Gibbs invariance for the same semigroup identify the absolute covariance with $2L_f$ times the density discrepancy. The case $L_f=0$ is trivial. Verify the L1 representatives, integrability, and local support separately. Uniform prefactors require uniform support sizes and sup norms.

No infinite-volume limit, identification with physical Euclidean time or continuum mass-gap conclusion follows here.
