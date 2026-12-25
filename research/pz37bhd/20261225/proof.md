# 4d-mass-gap ｜ PZ37BHD R2

2026-12-25 JST ｜ [正式PR #8394](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8394) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c61c5d26d846c02f211b3519df41ae688f3df0a9/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralDensityCompensationProjectedWilsonBlocksV5_PZ37BHD.lean) ｜ [認証記録](record.json)

## 密度比と補償

一般DLRの同一確率測度 μ、有限領域 D、有限積Haarを保存する持ち上げを持つ連続変換 T を使う。A は入射全Wilson面エネルギーの和、N は入射面数。d=β(A(TU)−A(U)), R=exp(−d)。BGX_change に定数 1 を適用し E R=1。全配置で −d≤B なら R²≤exp(B) R から

    E(1−R)²=E R²−1,   1≤E R²≤exp B.
    E[f(TU)²(1−R)²] ≤ L²(exp B−1)    (|f|≤L).

一次は作用低下上限を要しない。二次上界の B は全配置で必要。BHC_path の実交換では B=144β を使えるが、以下の射影経路にはこの因子が出ない。

Z=exp(β(A−2N)) は連続かつ正。β≥0 で Z≤1, E Z²>0。Z(TU)R(U)=Z(U) は各配置で成立する。DomV 上で Δ(TU)=−Δ(U) を満たす交換に対し、連続な交換不変 h は BGY_tilt により E[h Z Δ]=0。符号付き平均の相殺であり E|h Z Δ| や二乗平均の零を意味しない。

## 最小二乗とブロック

c*=E[f Z]/E[Z²], g=f−c*Z とすれば、任意の実数 c で

    E(f−cZ)² = E g² + (c−c*)² E Z².

従って c* は唯一の最適係数。最適化した空間は Z の実数倍全体であり、交換不変関数 h 全体に対する射影とは区別する。BGY_exchange と BGW_cs で E[fΔ]=E[gΔ], |E[fΔ]|≤√(E g² Q)。Q は同じμでの EΔ²。BGX_Q は Q≤144、BHC_Q は対称性の下でより鋭い上界を与える。

BHD_block は s 上の単射符号 c と実際の観測重み w を受け取る。各ブロックで BHB_block と BGX_pairs を適用し、同じ順序対 q の重みを合算した後で射影する。Rₖ=Fₖ−E[w_{c(k)}Δ_{p(c(k))}] を実差として定義し、ブロックの符号付き和の絶対値を Σ_q√(E g_q² Q_q)+|Σ Rₖ| で抑える。この不等式は小ささを仮定しない。BGNの共分散差と共通中心、熱浴時間・ユークリッド時間・物理実時間の区別を維持する。

BHD_budget と uniform は u=exp(−mad) として |f_q−d_q Z_q|≤a L_q u、ブロック個数≤exp S、S−log a≤E、各 |Rₖ|≤exp(−E) H u、12ΣL_q+H≤C を近傍で要求する。遠方は単点条件と二倍の指数減衰を仮定する。BGC_row、BGF_tail、BGF_entropy により行和≤a C(A+4/m)³ と零収束。BHCの熱浴比較の大きな指数費用を回避した経路。与えられた物理的な列の重みで近似誤差や遠方減衰がこの大きさになるかは別途証明が必要。

## 適用限界

BHD_obstruction は F≡1, b=id, m≥0, a³|s|≥1 なら行和≥1 であることを使い、K a<1 のとき上界 K a を否定する。任意の有界入力に対する無条件化を排除する。特定のWilson相関や連続極限を否定する反例ではない。BGJの整列反例、低次奇数項、BGU_tunedの障害を保持する。OS完備化・転送作用素・複素Hamiltonian・スペクトル測度族を変更していない。

17定理の並列認証、失敗履歴と修復受領書、正式CI、公開時のビルド省略を record.json に保存。
