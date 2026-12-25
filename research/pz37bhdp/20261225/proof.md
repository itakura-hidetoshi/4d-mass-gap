# 4d-mass-gap ｜ PZ37BHDP R2

2026-12-25 JST ｜ [正式PR #8397](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8397) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d9ac4502bc6d63e31b76a7a4cda5c863043924bb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCompensatedHaarPressureWilsonSuppressionV5_PZ37BHDP.lean) ｜ [認証記録](record.json)

## BHD 補足　補償済みWilson重みの一様評価

[射影本体 #8394](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8394) ｜ [本体の認証記録](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/16c71c377d78d270c88276c80e9739b0e712ad04/research/pz37bhd/20261225/record.json)

D は有限リンク集合、N=|Inc D|、A_D は入射Wilson面エネルギーの総和。Z_D(U)=exp(β(A_D(U)−2N)) はBHDと同じ補償重み。分配関数は P_D(X;β) と書き、外部配置 X を固定する。β=0 の有限領域Haar積分を評価する際にも、最終的なDLR平均では各格子の同じ μ を使用する。

### 1　Haar平均と分配関数（face, haar, partition, cond, dlr）

各入射面から D 内の一辺を選ぶ。AZF_refresh_invariance で有限領域の β=0 の積分をその辺で再抽出し、BGL_chart, BGL_kernel, BGL_face, BGG_haar により文字のHaar平均を零とする。面ごとに W の平均は1。したがって正規化有限積Haarで ∫ A_D=N。指数関数の接線不等式から全実数β、任意の外部配置で

    P_D(X;β) = ∫ exp(−β A_D) dHaar ≥ exp(−βN).

この下限は小さい支持でも境界項を必要としない。BHBの大箱に対する圧力下限は局所Wilson平均を導く際に引き続き有効である。Z_D exp(−βA_D)=exp(−2βN) と AYY_single_expectation から条件付き平均は exp(−2βN)/P_D(X;β) 以下（実際に等しい）。BBZ_integrate によるDLR平均で

    Eμ Z_D ≤ exp(−βN).

並進・回転不変性を仮定しない。β≥0 なら BHD_mass により 0<Z_D≤1。

### 2　残差と交換支持（delta, bound, fit, wilson）

β≥0。i≠k の実交換支持 DomV は BGU_support により同符号で56面、異符号で72面。i=k なら Δ=0。BHD の最小二乗残差 g=f−c*Z に対し、ある d と L≥0 で |f−dZ|≤LZ なら

    Eμ g² ≤ L² exp(−βN),    |Eμ fΔ| ≤ 12 L exp(−56β).

第一式は BHD_best と Z²≤Z を使う。第二式は BGY_exchange, BHD_cancel で dZ を先に消し、|Δ|≤12 を用いる。二乗平均を平方根に戻す際の指数損失を避けた。任意の面 p に対して f=W_p Z なら |W_p−1|≤1 から d=1, L=1 が使え、残差制御を別途仮定せずに済む。成立するのは符号付き平均の絶対値に対する定理。

### 3　具体的な近傍行和（blocks, near, tuned）

有限 s⊂ℤ³ 上の任意の面 p(l) と順序対 j(l),k(l) を選び、F_l=Eμ[W_{p(l)} Z_{DomV(j(l),k(l))} Δ_{j(l),k(l)}]。b は s を s に送るブロック写像で、単射性は不要。BGS_flow を |F| に適用し、各 l∈s で ma dist(l,i)/2≤R なら

    Σ_l a³ exp(ma dist(l,i)/2) |Σ_{k:b(k)=l} F_k|
      ≤ 12 a³ |s| exp(R−56β).

格子列で 0<a→0, β≥0, a³|s|≤V, −log a≤56β かつ R,V が一様なら、上界は 12 V exp(R) a で零へ収束する。列の各格子でDLRが必要。β=β(a) と格子幅の関係は入力である。実測・調整された特定の列がこの関係を満たすという認証は含まない。

### 4　原観測量へ移す際の障害

Z を掛けた量には正規化の効果がある。上記の結果から裸の W_pΔ の減衰を推論できない。例えば β≥0 では Eμ|1−Z|=1−Eμ Z≥1−exp(−βN) なので、単に Z を1で置き換える誤差は一般に小さくない（この段落は解析上の帰結）。原重みのまま BHD_block を使い、群別の最小二乗残差とブロック表示残差を個別に検証するか、補償前後の符号付き差の相殺を示す必要がある。

近傍の条件から無限遠の混合を推論しない。BHD_obstruction は任意有界入力に対する一般化を排除する。BGJの整列反例・低次奇数項の非消失・BGU_tuned の比較障害を維持する。強結合定数の外挿や熱浴時間と物理時間の同一視を用いない。連続極限の構成・非自明性・正の物理質量ギャップの同時実証は未完了。
