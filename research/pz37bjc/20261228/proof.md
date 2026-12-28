# PZ37BJC　時間辺の局所交換と一様半減語長の反例

## 主定理 p4Q2PZ37BJC_actual

Wilson 仕様に整合する確率測度 μ、|β| < 1/72、実 L² を考える。非時間辺への条件付き期待値の核を K、BJA_actual で構成した平行移動交換族の BIE_family による射影を Pᵢ とする。次の二つは同時に成り立つ。

1. 任意の非零 x ∈ K には ‖x−Pᵢx‖² > 0 となる i がある。
2. 任意の自然数 N に対し、ある x ∈ K が ‖x‖² ≥ 4N+1、すべての i で ‖x−Pᵢx‖² ≤ 1 を満たす。この x に対して長さが N 以下のすべての射影語 w で ‖P_w x‖ > ‖x‖/2 となる。

したがって一手の相対二乗散逸の上限は、こうした x では 1/(4N+1) 以下。正の一様下界は存在しない。これは BJB の必要十分条件の不成立側を具体化する。有限族ごとの半減語長上限は BJA のまま有効。

## 構成

1. BJC_probe は SU(2) の単位元と負の単位行列を連続実関数で分離し、Haar 測度の開集合への正値性で概定数性を排除する。
2. BJC_edge は一時間辺の観測から条件付き期待値を引く。零なら BIJ_quasi と BJA_hidden から左乗法不変になり、BIZ_resample が Haar 概定数性を導く。従って正規化できる。
3. MidZ の全6辺は時間座標が 0。平行移動後、各交換 i は一つの時刻だけに作用する。時刻 n ≥ 0 の上記の単位ベクトルは、移動時刻の絶対値 τ(i) が n と異なるすべての交換で固定される。
4. BJC_sign と BJC_dilute で時刻ごとに符号を選ぶ。‖x+y‖² と ‖x−y‖² の大きい方は ‖x‖²+‖y‖² 以上。各交換が動かし得る成分は高々一つなので BJB_loss により一手の初期残差二乗は 1 以下。観測間の独立性や直交性は仮定しない。
5. BJC_escape は 4N+1 個の時刻を使う。半減語があれば BJB_necessary から ‖x‖² ≤ 4N となり矛盾する。

## 他の評価と適用範囲

- BJC_rate は深さ n から L 個の異なる深さの境界差を有限幾何和で抑える。各深さに合わせて更新集合を選ぶ。実更新時間への換算は未完。
- BJC_mix は6枝の各寄与が q 倍以下のとき、6q < 1 で有限裾和を評価する。実時間辺の係数改善を仮定なしに導いてはいない。
- BJC_degree は BIZ_ladder から隣接する二方向の SU(2) Haar モーメント和が元のモーメントに等しいことを示す。全既約分解と次数別散逸は残る。
- BJC_signed は高々 6^k 対の Wilson 順逆項に対し、各係数差が C(2/3)^k exp(−Nr) 以下なら合計を C 4^k exp(−Nr) で抑える。未対合項の絶対値が aE 以下、Nr ≥ k log 4 + log(1/a) なら全体は a(C+E) 以下。実展開の対構成・費用検証・遠距離混合は未完。

この反例の対象は全中心化 L² における個別交換の適応的な選択。散逸の総和、時刻ごとの並列更新、支持を制限した観測族、物理ハミルトニアンのスペクトルギャップにはこの結論を移せない。連続極限の構成は未完。C60 の群作用と DO η の共同識別・降下は着想に用いた。形式的依存は格子側の既証明に置いた。

## 検証記録

[R3 の認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52232681518) ／ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52234237259) ／ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52235170569) ／ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/4d17a358b566de89d3b2f81ce25838ceccc6add3/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTemporalDilutionObstructionV1_PZ37BJC.lean)

R1 は測度の型推論と不要な証明手順2件を修正。R2 は旧候補の識別子を誤って参照し事前検査で停止。R3 はその参照のみを直し、R2 と同一ソースを両 runner で認証した。全10定理の文を維持し、公理は各定理とも Classical.choice, Quot.sound, propext。
