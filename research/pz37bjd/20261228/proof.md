# PZ37BJD　時間層をまたぐ可換射影と散逸総和

## 主定理 p4Q2PZ37BJD_actual

Wilson 仕様に整合する確率測度 μ、|β| < 1/72、実 L² を固定する。K は全非時間辺に関する条件付き期待値の核。BJA_actual で得た六辺交換をそのまま用い、各平行移動の六辺集合 ZoneZ で Wilson 密度比を計算した BIE_family の射影を Pᵢ とする。層番号 τ(i) は平行移動の時間座標の絶対値である。

任意の自然数 n に対し、x ∈ K と n 個の添字集合 S を構成できる。

- ‖x‖² = n。どの添字でも ‖x−Pᵢx‖² ≤ 1。
- S 上の層番号は相異なる。異なる層番号の射影は可換。
- ∑_{i∈S} ‖x−Pᵢx‖² = ‖x‖²。非負性から S を含む有限集合に拡大しても下界は維持される。
- S の添字を使う長さ n の射影語で x は零になる。

n = 4N+1 とすると、BJB_necessary により長さ N 以下のどの射影語でも半減できない。BJC の反例条件を満たす新しい証人族について、時間層を分けると全エネルギーを回収できた。BJC が存在を保証するすべての証人を対象とした結論ではない。

## 依存関係と構成

1. BJD_slice と BJD_zone は、同じ四辺面に含まれる時間辺の時刻と、交換する六辺の時刻を確定する。BJD_weight は AYE_incident_mem から、別の時刻を交換しても当該 Wilson 重みが変わらないことを導く。
2. BJD_local は BHZ_six の両端座標と中央辺の復元を再利用し、BJD_commute が異なる時刻での配置変換の可換性を示す。BJD_preserve は準測度保存性を使って固定性を別の層の射影に移し、BJD_parallel が自己共役性を用いて射影の可換性に移す。
3. BJC_edge の中心化した一辺観測に対して、BJA の核消失から必ず動かす添字 i がある。BJD_unit はその残差を正規化する。得られた単位ベクトルは Pᵢ で消え、他層で固定される。BJD_recover はこれらを直交的に足し、選んだ添字と消去語も同時に構成する。
4. BJD_block は重複のない可換射影語の二乗ノルム減少を初期残差二乗和で上から抑える。BJD_gap は各 x に対する有限可換ブロックで一様割合 r を落とせれば、十分大きい有限部分和が r‖x‖² 以上になることを示す。全 K に共通の r > 0 の存在は未証明。無限和の可算収束や作用素の定義域も別途必要。

## 混合・表現・Wilson 展開

- BJD_shell は BJC_mix の6枝比較の仮定の下、6q < 1 なら始点を十分に進めた有限裾和の上界が長さに一様に小さくなることを示す。実格子の影響係数改善は未完。
- BJD_haar は BIZ_ladder から SU(2) モーメントの二方向の差に対する次数 i−j の恒等式を得た。全既約分解と次数別の正の散逸は未完。
- BJD_current は BJA_current を使い、正の Wilson 重み u,v に対し始点重み付き順逆対の和が −(v−u)²/(v+u) になることを示す。BJD_cancel は共通の非負係数で重み付けた有限和にも非正性を移す。絶対値の上界には両符号の評価が要る。
- BJD_tuned は +F と −F の双方でこの対和と残余費用による上界を仮定し、Nr ≥ k log 4 + log(1/a) から |F| ≤ a(C+E) を導く。実調整列の全項に対する対構成、費用評価、遠距離の Yoshida 型混合の無条件化は残る。

C60 群作用と DO η の共同識別・降下は着想に用いた。形式依存は格子側の既証明を使用。物理 Hamiltonian のギャップ、連続極限と非自明性の同時実証はこの結論に含めない。

## 検証記録

[R2 の認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52238570012) ／ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52240465328) ／ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52241443567) ／ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/7bee3e3f49c9792806ec31e31354fd6adbe814ef/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTemporalParallelDirichletRecoveryV1_PZ37BJD.lean)

R1 の書換え2件と内積の係数体の指定を修復し、17定理の文を維持した。R2 は runner 1000473257 と 1000473256 で認証。公理集合は各定理とも Classical.choice, Quot.sound, propext。追加先を誤った #8607 は統合せず閉じた。#8608 で BJD を単独追加し、親の BJC が不変であることを確認した。
