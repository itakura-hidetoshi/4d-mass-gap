# PZ37BJB　中心化した実六辺交換の一様半減条件

## 結論と量化

Wilson 仕様に整合する確率測度 μ と |β| < 1/72 を固定する。非時間辺への条件付き期待値の核を K とする。BJA_actual の平行移動族と BIE_family の対称冪等射影 Pᵢ を同じ測度で取る。BJB_uniform は次の二条件の同値を与える。

1. ある N が存在し、任意の x ∈ K に対し、長さ N 以下の射影語でノルムを半減できる。語は x に依存してよい。
2. ある 0 < r ≤ 1 が存在し、任意の x ∈ K に対し、ある i で ‖x − Pᵢx‖² ≥ r‖x‖²。

核消失が与えるのは非零元ごとの正の残差まで。どちらかの一様条件の成立は未証明。最大値を実現する交換の存在や、固定した確率平均作用素のスペクトルギャップも仮定しない。

## 証明

非時間辺の関数を全射影が固定することと対称性から K は安定。BJB_loss の直交分解に条件2を適用して、BJB_greedy は N 回後の二乗ノルムを (1−r)^N ‖x‖² 以下に抑える。係数が 1/4 以下になる N を一つ取る。逆に BJB_necessary は半減語中の有限個の添字と 0 に限って初期残差の最大値を取り、BIX_best から ‖x‖² ≤ 4N‖x−Pᵢx‖² を得る。r = 1/(4N+1) は N = 0 でも定義できる。

## 適用範囲と残課題

- BJB_depth は非時間辺が等しい任意の二境界へ BJA_mix を適用し、上界を 4‖f‖∞ |F| qⁿ⁺¹/(1−q) とする。n は影響経路の深さ。実時間への換算は残る。
- BJB_paths は係数 6q の再帰を仮定した評価。時間辺だけの実影響係数を導く課題が残る。
- BJB_degree は行列式1から任意次数の複素多項式の恒等式を得る。複素平方を絶対値二乗と解釈しない。全既約分解と次数別散逸は未完。
- BJB_current と BJB_sum は Wilson 順逆対の寄与を係数差の絶対値で抑え、未対合項 R の費用 |R| を残す。実展開全体での対構成が必要。
- BJB_budget は Nr ≥ k log 4 + log(1/a) の下で C 4^k exp(−Nr) + aE ≤ a(C+E) を示す。実費用、遠距離の Yoshida 型混合、調整列全体の一様性は別途必要。

C60 の群作用と DO η の共同忠実性・降下は構成の着想。形式依存は格子側の BJA 等に限定する。連続極限、非自明性、正の物理質量ギャップの同時実証は未完。

## 検証経路

- [BJA 親正本](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/9872c1d678dc6e0f73db794731f332b1f1f4075d) → [BJB Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ae1326bc928c4e7c8077fb3f5e0c247a354a1834/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralUniformHalvingCriterionV1_PZ37BJB.lean)
- [別 runner 認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52226664084)、[正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52228035355)、[公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52228931573)
- R1 は公理監査リスト欠落で検査前に停止。R2 は局所インスタンス名の重複と帰納ステップでの書き換え位置の誤り。R3 で修正し、全10定理の文を維持した。各定理の公理集合は Classical.choice, Quot.sound, propext。
