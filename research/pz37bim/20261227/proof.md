# PZ37BIM R1 | 2026-12-27 JST

[正式 PR #8540](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8540)・[正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/8e68c586b6276f6a07cd35c15ebbefbb58b7917e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralGreedyProjectionWordsWilsonBudgetV1_PZ37BIM.lean)・[独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52089806152)・[認証記録](record.json)

## 有限射影語による半減

実 Hilbert 空間上で自己共役かつ冪等な線形射影 Pᵢ（i ∈ ℕ）をとり、共通固定空間を K と書く。可換性は不要。BIM_power は任意の x ∈ K⊥ と n に対して、単一の有限積 W で ‖Wx‖² ≤ (3/4)ⁿ ‖x‖² となることを示す。n は選択段階の個数であり、個々の射影回数を数えていない。n = 5 で (3/4)⁵ < 1/4 なので BIM_half が従う。射影語は x に依存する。

### 停止までの内積評価

残差のしきい値 ε > 0 を固定する。‖u−Pᵢu‖ ≥ ε となる i を一つ選んで更新する。最大値の存在を要しない。BIF_loss により各回で二乗ノルムを少なくとも ε² 失うので、有限回で全残差が ε 未満の y に到達する。

ここで問題は停止時にまだ大きなノルムが残る可能性である。BIM_charge は ‖z−Pᵢz‖ ≤ ‖u−Pᵢu‖ である任意の z に対し

    ⟨z,Pᵢu⟩ + ‖Pᵢu‖² ≤ ⟨z,u⟩ + ‖u‖²

を示す。実際、⟨z,Pᵢu−u⟩ = ⟨z−Pᵢz,Pᵢu−u⟩ ≤ ‖u−Pᵢu‖² である。BIM_stop は全残差が ε 未満のすべての z に対してこの不等式を反復し、停止後に z = y を選ぶ。よって

    2‖y‖² ≤ ⟨y,x⟩ + ‖x‖².

x ≠ 0 とする。BIF_cost を一点集合 {x} に適用し、残差の有限線形結合で x を誤差 ‖x‖/4 未満に近似する。係数費用を C > 0 とし、ε = ‖x‖²/(4C) とすれば、自己共役性、BIK_contract、Cauchy–Schwarz から ⟨y,x⟩ ≤ ‖x‖²/2 が得られる。これが BIM_contract の 3/4 を与える。BIL_fixed による直交性保存とリストの連結で各段を合成する。コンパクトな軌道、有限次元性、固定元の連続代表は使わない。

### 全 L² での移送

Q を同じ測度の条件付き期待値とし、すべての Pᵢ が Q の像を各点で固定すると仮定する。BIC_L2 と BIM_power により、K ∩ ker Q = {0} と、任意の x ∈ ker Q が上記の有限語収縮を任意の n で実現できることは同値。逆方向では固定元に n = 1 を適用する。BIM_transfer は BIL_kernel の中点反復条件をこの同値を経由して実射影の有限積へ移す。指定された中点積の既存の枝を選ぶ主張ではない。

実交換族での核消失は残る。全射影が遠方 g を固定する場合、x と g の相関が非零なら x ∈ K⊥ と置けない。有限語の長さの一様評価、時間・空間距離当たりの収縮も従わない。

## 実交換の振動と平滑化

BIM_bound は BGX_ratio の密度比の正値性により全有限語で |f| ≤ B を保存する。BIM_envelope はすべての語について |Wf(U)−Wf(V)| の上限をとり、対角零、三角不等式、2B 上界、最小性を示す。対角付近で零へ近づく性質が一様同程度連続性のために残る。

BIG_local により ‖x−v‖ < ‖x‖/2 となる局所連続 v を選ぶと、⟨v,x⟩ > 0。BIM_detect は Sᵥy = ⟨v,y⟩v が任意の非零 x を検出できることを示す。BIJ_smooth の平行移動交換族の仮定下で非零核ベクトルがあると仮定すれば、検出された Sᵥx は必ず共通固定性を失う（BIM_defect）。これは非零核の存在証明でも、その無条件の排除でもない。

## SU(2) と移動支持、経路費用

BIM_highest は SU(2) の基本表現の行列成分の ℓ 乗の実部に対する Haar 積分係数の差を扱う。BIM_haar は実試験関数族 φ の各 Haar 係数ごとの二乗遷移上界と初期条件を BIL_modes に接続する。Peter–Weyl 全基底の同定と実更新での遷移評価は未完了。

同じ μ の下で h → p → q と二回 PE を施すと、BIM_endpoint と BIL_drop は E[(h−q)²] ≤ 2(E[h²]−E[q²]) を与える。BIM_spatial は終点変位の下界から二段散逸を導出する。各候補についての許容集合、遠方相関の保存と加重平均条件を残す。CE の J との同一視や、初回 DD の奇性の持越しは行わない。

BIM_paths は寄与の集合を長さ k の六方向語に単射で符号化できる場合に個数を 6ᵏ 以下に抑え、経路ごとの費用和の下界 E から指数重みの積の上界 exp(−E) を得る。BIL_spatial を再利用して RowX ≤ a C (A+4/m)³ と零収束を示す。実調整 Wilson 列に対する符号化、費用和、近傍誤差、遠方の変位条件が必要である。無条件の一様 O(a)、連続極限、非自明性と正の物理質量ギャップは未解決。

## 補助検査

bim.py は有理数で初期値 625 例、射影 18,725 回、停止時内積 21,303 例、二段変位 5,625 例を検査する。有限モデルで用いるしきい値は一般定理の定数ではない。

BIL R2 の 875 件に 16 件追加、累計 891 件。R1 で両 runner と照合に成功し、修復は発生していない。Governance は record.json 記載の 12 照合項目を指す。
