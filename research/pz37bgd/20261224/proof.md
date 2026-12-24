# PZ37BGD　反射陽性と局所ブロックによる分散下界

[正式PR #8288](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8288) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/addf0ffeea46b7cd9b962a8cf7df47d36d4ca87d/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralReflectionPositiveBlockLowerV5_PZ37BGD.lean) ｜ [認証記録](record.json)

PZ37BGD R2 #8287 で11定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 addf0ffeea46b7cd9b962a8cf7df47d36d4ca87d、正式検証head 3a1f4ed925ce3534bad78888208cf787fc00928c。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

各格子で同一の測度、OS写像、真空 Ω、実OS空間上の自己共役収縮 U を使う。U はユークリッド一格子並進、二格子転送は U²。熱浴の緩和時間や物理実時間とは区別する。以下では規格化した真空を U が固定する。空間プラケットの像から真空成分を引いたものを $P_i$ とし、有限の局所ブロック $x=\sum_{i\in t}z_iP_i$ と対象平均 $v=\sum_{l\in s}w_lP_l$ をとる。$C_y(j)=\|U^jy\|^2$ は反射面から深さ $aj$ にあるベクトルの分散で、反射した二点の時間間隔は $2aj$。

## 反射陽性の範囲

BGD_gram は BGB_average から、任意の実係数について
$$\sum_{i,l\in t}z_i z_l K_j(i,l)=C_x(j)\ge0$$
を得る。ここで $K_j$ は真空差引き後の二格子核。BGD_wilson は BGB_wilson のOS行列要素表示で同じ二次形式を反射した空間プラケットの積分に戻す。OS表示と真空条件の下での半正定値性である。零モードも許し、各行列要素の符号は決めない。

## 等時刻に必要な入力

BGD_mixed は BGB_kernel で異なる二つの和を展開する。BGD_rows と BGD_near は、非負の $z_i$ と、例えば近接対に限って正の値をとり他で零となる比較関数 $g_{il}$ を使う。$0<a\le A$, $m>0$, $\varepsilon\ge0$ として
$$g_{il}-w_l K_0(i,l)\le\varepsilon a^3 e^{-ma|l-i|_1}.$$
BGC_row の三次元和により
$$\langle x,v\rangle\ge\sum_{i\in t}z_i\left(\sum_{l\in s}g_{il}-\varepsilon(A+2/m)^3\right)\ge\eta.$$
右端の余裕が入力。遠方の負の寄与を残している。例えば近接集合 $N_i$ 上で $w_lK_0(i,l)\ge c a^3$、その外側で上記の負の誤差を許すと、$g_{il}=c a^3 1_{N_i}(l)$ を取れる。$\sum z_i=1$ かつ $a^3\#N_i\ge V$ なら $\eta=cV-\varepsilon(A+2/m)^3$。この具体化は数式上の適用例。固定個数の正の対だけではこの規格化で一様な正の余裕は保証されない。

## 正の物理距離への移送

$C_v(0)\le B$, $C_x(0)\le M$, $M>0$ とし、試験ブロックについて $C_x(0)-C_x(1)\le aD$ を別途要求する。BGD_decay は BGB_moments の対数凸性から逐次差の単調性を導き、初回の差の q 倍で累積差を抑える。BGD_defect は BDG_even と BGC_time により
$$\|x-U^{2q}x\|^2=C_x(0)-2C_x(q)+C_x(2q)\le 2qaD.$$
BGD_cs と BGD_transfer で、$2qaDB\le\rho^2$, $0\le\rho<\eta$ なら
$$\eta-\rho\le\langle x,U^{2q}v\rangle\le\sqrt{M C_v(2q)}.$$
BGD_lower は収縮性により $C_v(q)\ge C_v(2q)\ge b=(\eta-\rho)^2/M>0$ を得る。例えば $a\to0$ で $q=\lfloor d/a\rfloor$, $d>0$, $D,B\ge0$, $2dDB<\eta^2$, $\eta>0$ とすれば、$\rho=\sqrt{2dDB}$、$\delta=d$ が使える。$aq\to d$ である。格子ごとの定理に共通定数を入れることで下界は一様になる。

BGD_survive は $\delta\le a(q+1)$, $\delta>0$ で BGC_loss を再利用する。$B/\delta\le Lb$, $L\ge0$, $2aL\le1$ の下で BGB_propagate から
$$0\le C_v(q)-C_v(q+1)\le aB/\delta,\qquad C_v(q+k)\ge b e^{-2akL}.$$
時間差の入力は試験ブロックの原点で必要である。対象平均の原点での時間差や正距離での分散下界を前提にしない。

## 未解決の適用条件

調整Wilson列で近接寄与、負の裾の評価、規格化した二つの上界、試験ブロックの二格子差を同時に実証する必要がある。固定強結合域の消失障害は保持される。空間混合の上界のみから正の寄与は出ない。BGA への適用には同じ極限データに対する上側評価と収束、複素Hamiltonianとスペクトル測度族の整合性も必要である。連続極限の構成やその無条件の質量ギャップは主張しない。

## 修復履歴

R1 #8286、run 51499243647 は両runnerで BGD_defect の交差項の内積の向きが揃わず失敗。R2 で real_inner_comm の書換え方向のみを反転。定理文と局所記法は維持した。
