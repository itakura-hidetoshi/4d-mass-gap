# PZ37BIL R2 | 2026-12-27 JST

[正式 PR #8538](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8538)・[正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/30aee5993a5c5f30a519c86a0135bfaa335fe480/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCouplingMidpointPathEntropyV1_PZ37BIL.lean)・[独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52083673699)・[認証記録](record.json)

## 共通核と有限語の中点反復

Pᵢ は同じ L² 上の自己共役冪等作用素で、条件付き期待値 Q の像を各点で固定する。BIL_kernel は共通固定空間と ker Q の交わりが自明であることを、次の性質と同値とする。

任意の x ∈ ker Q と自然数 n に対して n 個の有限語 W₁,…,Wₙ を選べる。各段で z を (z+Wⱼ z)/2 に更新すると、最終二乗ノルムは (15/16)ⁿ ‖x‖² 以下となる。

BIC_L2 で直交性を得る。BIK_escape の変位下界 ‖z−Wz‖ ≥ ‖z‖/2 と BIK_contract の縮小性を平行四辺形則に入れる。BIL_fixed により直交性を引き継ぎ、BIL_iterate で帰納する。逆方向は固定元に一段を適用すればよい。語長の上限はなく、語はベクトルに依存する。中点反復回数を実交換回数や熱浴時間、物理時間とは同一視しない。

## 平滑化の制約

BIJ_smooth の翻訳交換族、DLR 測度、空間射影の仮定の下で、共通固定かつ Qx = 0 とする。S が共通固定性を保ち内積に関して対称で、S²x に連続代表があれば、BIJ_smooth を S² に適用して ⟨x,S²x⟩ = 0。これは ‖Sx‖² である。BIL_annihilate は Sx = 0 を与える。Sx 自身の連続性は使わない。BIL_separate はこの種の作用素で全非零固定元を識別できるなら核が消えることを示す。識別する作用素族の実在は別途必要。

## 二点結合

BIL_plan では正の密度比 r,s に対し、結合の四つの未正規化重みを 1+min(r,s), (s−r)₊, (r−s)₊, min(r,s)+rs とする。周辺和を直接検算し、動く三項の輸送費条件から BIK_words の結合を得る。BGX_ratio が比の正値性を与える。BIL_words と BIL_uniform で共通の振動上界と有限標本を得る。実交換に適合する連続性の尺度と費用条件を構成する課題が残る。

## 次数と散逸

BIL_modes では次数ごとに異なる有限係数集合を使う。初期の (ℓ+1)² 重みと、各次数の遷移不等式、補給の全有限和上界から BIK_moment の仮定を得る。BIL_tail は BIJ_degree を用い、規格化した裾を (B+1)/(N+1)² 以下とする。実 SU(2) 展開と遷移評価の証明は含まない。

BIL_drop は同じ μ で BHZ_pairing を二回適用し、開始と終点の二乗平均差が二つの PE 残差二乗平均の和に一致することを示す。BIL_select と BIL_move は終点の二乗平均の上界から BIK_select と BIJ_move を使い、各段で相関と次の許容集合を保つ対を選ぶ。候補平均と許容集合の維持条件は残る。初回の奇性や遠方共通固定成分の消失は仮定しない。

## エネルギーと経路数

BIL_paths では正味流出が有限経路寄与の和以下、経路数が exp(H) 以下、各寄与が exp(−E) 以下なら流出を exp(H−E) で抑える。符号付き寄与の片側評価である。BIL_spatial は BIK_out と BIJ_spatial に接続し、近傍費用、遠方の選択条件等の下で RowX ≤ a C (A+4/m)³ と零収束を得る。調整 Wilson 列での経路分解・費用評価・遠方条件の導出、無条件の一様 O(a)、連続極限と非自明な正の物理質量ギャップは未解決。

## 回帰検査

bil.py は有理数の結合 6,561 例、中点更新 4,374 例、整数係数の裾 18,750 例を検査する。Lean 認証とは独立した有限例の検算である。

R1 の二つの書換えと二つの関数外延性の適用を修復。両 runner の失敗証拠を保存し、16 定理の宣言文をすべて維持した。BIK R2 の 859 件に 16 件を追加し、累計 875 件。修復分は重複加算しない。Governance は record.json 記載の 12 照合項目を指す。
