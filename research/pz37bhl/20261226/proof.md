# PZ37BHL R2 | Sharp six-vertex gap, Wilson tails and projected rows

2026年12月26日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/df63a004a91c3b4ef6adda4d25fe64459d552f10/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSharpSixGapWilsonTailsRowsV5_PZ37BHL.lean) • [PR #8424](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8424) • [認証記録](record.json)

## 六面グラフの最良一様定数

BHL_order, six, cut, sos, gap, path, best は BHJ の GapJ をそのまま使う。頂点 $I=\mathrm{Fin}\,3\times\mathrm{Bool}$、任意の有向順序対集合 $A\subseteq I^2$、$G_A f(u,v)=1_A(u,v)(f_u-f_v)$、$L_A=\mathrm{div}\,G_A$。各向きは別に数え、重みは単位。任意の実係数で辺を弱める重み付き Laplacian は対象外である。

$$\left(\forall A,\ \forall f,\ c\|G_A f\|^2\le\|L_A f\|^2\right)
\iff c\le 2-\sqrt3.$$

1. 頂点を $f$ の非減少順に並べる。有限個の全単射のうち $\sum_i i f_i$ が最大のものを選び、逆転があれば交換して増えることを用いる。
2. $b=L_A f$ とし、各切断の上側の発散和を $B_i=\sum_{j>i}b_j$ とおく。BHI_pairing に上側の指示関数を代入すると、各辺の寄与はゼロか、隣り合う値の差 $f_{i+1}-f_i$ 以上。従って $(f_{i+1}-f_i)B_i\le B_i^2$。非連結でも空の切断で割らない。
3. BHI_total と BHJ_green から $\|G_A f\|^2\le\sum_i B_i^2$。五変数の平方和恒等式により $(2-\sqrt3)\sum_i B_i^2\le\sum_j b_j^2$。具体的に $s=\sqrt3$、切断和を $a,b,c,d,e$ と書くと、後者の右辺と左辺の差に $s$ を掛けたものは
$$ (sa-b)^2+(se-d)^2+\tfrac12(2b-sc)^2+\tfrac12(2d-sc)^2.$$
4. 一方向の六頂点経路のポテンシャル $(1,s-1,2-s,s-2,1-s,-1)$ に対し $L_A f=(2-s)f$ かつ $\|G_A f\|^2>0$。これが上限を実現する。

BHJ_hodge への代入から任意の支持上で勾配成分の費用は $(2+\sqrt3)\|\mathrm{div}\,F\|^2$ 以下。これは上の Lean 定理の系で、別の宣言には数えない。孤立点を含む場合も核は残る。物理 Hamiltonian のギャップとは区別する。

## 一リンク条件付き Haar 積分

共通リンク RootE に接する六面について $S=\sum_i W_{\mathrm{Fan}(i)}$、外部 Staple を $v(U)$、一リンク分配関数を $Z_v(\beta)=\int \exp(\beta\,\mathrm{Pot}_v(y))\,dH(y)$ と書く。

$$K_\beta(U)=e^{3\beta}\frac{Z_{v(U)}(\beta/2)}{Z_{v(U)}(\beta)},\qquad M_\beta=\mathbb E_\mu K_\beta.$$

BHL_action, haar が BGO_chart、BGL_face、BGL_kernel を使い、$S(U^{e\gets y})=6-\mathrm{Pot}_{v(U)}(y)$ と条件付き指数モーメント $K_\beta$ を同定する。BHL_dlr は同じ格子の DLR 確率測度について BBZ_integrate により $M_\beta=\mathbb E_\mu e^{\beta S/2}$ を導く。BHL_tail は $\beta\ge0$、BHL_second は $\beta>0$ に対して

$$\mu(W_i\ge t)\le e^{-\beta t/2}M_\beta,\qquad
\mathbb E_\mu[(W_i-W_j)^2]\le\frac{16}{\beta^2}M_\beta.$$

後者は BHK_nonneg による $|W_i-W_j|\le S$ と $\beta S/4\le e^{\beta S/4}$ から従う。面平均の一致や別の裾仮定を置いていない。一方で $M_\beta$ は環境の乱れも含む。調整列に沿う一様有界性は未証明であり、この式だけでは一様な二次抑制は結論できない。

## 近傍行の集計と射影費用

BHL_row は格子点ごとに両側の実 Wilson 積分の差を与えた行に対し、$b(k)=l$ のファイバーを取り、単射で自然数に符号化して BHK の RawK と厳密に一致させる。元の行の項がその形式を持つことは別途必要。任意の数値行にこの表示があるとはしていない。

BHL_opt は BHK_boundary の交換族を各基点で選び、六基点から
$$\sum_{(q,u)}|\mathrm{Flux}(q,u)|\,P_{q,u,o}(J)$$
を最小にする $o$ を選ぶ。流出入差の絶対値は面・端点ごとの符号付き集計後に取る。$P$ は対角ゼロ、非対角では $12e^{-\beta N}+\sqrt{(\mathbb E[g^2]-J)128(6R_I+C_A/\beta)}$。$N=56,72$ の作用抑制に BHE_pressure の経路段数条件を引き続き適用できる。最小化範囲は選んだ交換族に対する共通基点。全交換写像や係数の同時大域最適性は含まない。

## 収縮と混合

BHL_contract は $12ma x^2\le x^2-y^2$ から $|y|\le(1-6ma)|x|$ を導く。BHL_uniform は $a_n\to0$ により十分後で $\theta_n=1-6ma_n>0$ とし、BHK_uniform の反復収縮に接続する。近傍では表示差、二側係数の不一致による誤差、基点を選んだ射影費用を合算する。交換族ごとに予算内の基点があるとの仮定を使う。これらの条件、DLR、局所対称性、半径・振幅・遠方分離等のもとで
$$\mathrm{Row}_n\le a_n C(A+4/m)^3,\qquad \mathrm{Row}_n\to0.$$

実際の調整列での散逸条件と近傍予算の導出は残る。固定強結合の外挿、熱浴時間・ユークリッド時間・物理実時間の混同は行わない。BGJ の整列反例、低次奇数項の非消失、BGU_tuned と BHD_obstruction の制約を保持する。OS 完備化、二格子転送作用素、物理 Hamiltonian、スペクトル測度族への変更はない。

## 認証

R2 で16定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。R1 の両系で同一診断を保存。Fin 6 の比較と経路成分、六項和の連続性、積分内の関数適用、行のフィルタを明示した。

- [並列認証 51861743607](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51861743607)
- [正式CI 51863158028](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51863158028)
- [正本公開 51863964840](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51863964840)

正式検証 HEAD 8ae99f4673b1bf9e7209f843f25f297abca0aa6e、検証用マージ 1e58a1b4b19439d57b7f3e6b64babb8f0b8acaff、正本 df63a004a91c3b4ef6adda4d25fe64459d552f10。公開時は認証済み差分を再利用。
