# PZ37BHJ R2 | Support Hodge and Wilson covariance

2026年12月26日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/dabd131dfcb7f266a30ec0d5f5abcf60566383bc/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSupportHodgeWilsonCovarianceGapV5_PZ37BHJ.lean) • [PR #8416](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8416) • [認証記録](record.json)

## 六面の経路網

頂点は共通リンクの六面 $I=\mathrm{Fin}\,3\times\mathrm{Bool}$。各面ラベルで平行な経路を BHI の係数行列 $F$ に集計する。$b_u=\sum_v(F_{uv}-F_{vu})$。二乗ノルムは有向順序対の二乗和であり、両方向を数える。

* BHJ_exact は BHI_cut と BHI_pairing を再利用する。全順序対を許すと $H_{uv}=(b_u-b_v)/12$ で $\|H\|^2=\|b\|^2/12$。元の支持に制約があればこの等号をそのまま使えない。
* BHJ_green, zero, kernel, orth, linear, poisson は許容辺集合 $A$ 上で $Gf(u,v)=1_A(u,v)(f_u-f_v)$、$L=\mathrm{div}\,G$ とする。$\ker L$ の元は各許容辺の両端で等しい。従って支持が $A$ 内の流れの発散は核に直交する。$L$ の像への制限は単射で、有限次元性から全射。これで $Lf=b$ を解く。
* BHJ_project, unique, hodge で $H=Gf,\ Z=F-H$ はともに $A$ 外でゼロ。$\mathrm{div}\,Z=0,\ \langle Z,H\rangle=0,\ \|F\|^2=\|H\|^2+\|Z\|^2$。$A=\mathrm{supp}\,F$ を選べば新しい辺を使わない。ポテンシャルには核の自由度が残り、勾配は一意。正確な費用は $\|H\|^2=\langle b,f\rangle$。
* BHJ_threshold, gap は各辺の高い側の値を閾値とし、以上を $+1$、未満を $-1$ とする試験関数で $2|H_{uv}|\le\|b\|_1$ を得る。六頂点の Cauchy–Schwarz と36順序対の和で $\|H\|^2\le54\|b\|^2$。一般に $c\|Gf\|^2\le\|Lf\|^2$ が全 $f$ に成立し $c>0$ なら係数は $1/c$。正の固有値に対する下界で、連結性や物理 Hamiltonian のギャップの主張を含まない。

## Wilson 面

BHJ_star, fan は固定した実面 $p=\mathrm{Fan}(i)$ から各 $v$ への単位係数を使う。自己辺は発散と観測差に寄与しない。中心の発散は $5$、残りは $-1$。BHI_side と BHG_triangle によって符号付き側面積分和は任意の基点 $o$ に対し $6\Phi_{io}(W_p)-\sum_v\Phi_{vo}(W_p)$。これは特定の星形和の計算で、任意のブロックの係数同定ではない。

BHJ_adjacent は $\beta\ge1$、同一 DLR 確率測度、全 Wilson 面平均 $x$ の一致を仮定する。$V=2R_I(\beta)-x^2$、$R_I$ は BHI の試験変数 $\sqrt{24\beta/5}$ を使う。同一リンクに接する異なる二面について BGW_floor の和の下界と BHI_variance, covariance から

$$\mathrm{Cov}(W_i,W_j)\ge e^{-12|\beta|}/8-V,\qquad
\mathbb E[(W_i-W_j)^2]\le 4V-e^{-12|\beta|}/4.$$

共分散の符号は一般には決まらない。BHJ_local, static, distance は別の範囲 $|\beta|\le1/6912$ を扱う。面の四辺の像を $J,K$ とし $k\ge1$ で $J$ と $K$ の半径 $k-1$ の辺近傍が交わらなければ

$$|\mathrm{Cov}(W_p,W_q)|\le8\big((1+4|K|)\sqrt{2\log 2}+|J|/9\big)e^{-7k/23040}.$$

BCE_scalar の熱浴時間をゼロとし、BAA_semigroup_zero と BCE_static の極限の一意性を用いた静的評価。ユークリッド時間や物理実時間の減衰率への置換はしていない。

## 調整列への接続と残る入力

BHJ_rate は $a_n>0$ と $\mathrm{rate}_n/a_n\to\rho>0$ から最終的に $6(\rho/12)a_n\le\mathrm{rate}_n$ を得る。従って BHI_far の残りの幾何条件・振幅上界・裾評価を別に得れば $m=\rho/12$、前係数 $c\exp(\rho B/2)$ を使える。正の比極限自体、調整列の一様な裾評価、実ブロック全体の近傍残差の所要次数は未証明。固定強結合の定数を外挿しない。BGJ の整列反例、低次奇数項、BGU_tuned、BHD_obstruction の制約は維持する。

## 補足計算（本文の Lean 定理からの手計算）

星形の $\|b\|^2=30$ なので全順序対では費用 $5/2$。出辺だけの星形では中心のポテンシャルを1、他を0に置くと非自己辺の勾配は全て1で費用5。支持制約で係数が変わる具体例である。さらに一般の支持でも閾値評価を実際の非自己辺だけで足せば費用は $\frac32 |A\setminus\mathrm{diag}|\|b\|^2$ 以下。この補足の数値比較は個別の Lean 宣言には含めない。

## 認証

R2 で19定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。R1の両系で同じ局所記法の全称量化の事前検査エラーと数値目標を確認。OnJ・GapJの記法本文を維持し、その部分だけ既存方式の事前検査の切替を追加して復元と本文を固定。数値計算と積の展開を明示した。

- [並列認証 51850680945](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51850680945)
- [正式CI 51851954884](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51851954884)
- [正本公開 51852724545](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51852724545)

正式検証 HEAD b05afc0aa68a7d2190e6b957a0389c7c3d603790、検証用マージ 8e6c4fd512e7b271bbc010f5661fd3ebc0dac0c6、正本 dabd131dfcb7f266a30ec0d5f5abcf60566383bc。公開時は認証済み差分を再利用。
