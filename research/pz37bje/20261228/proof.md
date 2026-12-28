# PZ37BJE　時間層の直交分解と空間64彩色

## 対象

Wilson 仕様に整合する確率測度 μ、|β| < 1/72 の下で、全非時間辺に関する条件付き期待値の核 K を実 L² で扱う。BJA_actual の六辺交換族をそのまま用い、BJD と同じ各平行移動の ZoneZ で密度比をとった BIE_family の直交射影を Pᵢ とする。

## 任意の中心化元

BJE_layers と BJE_actual は任意の x ∈ K に対して q₀ = x、qₙ → 0 をノルム収束で示す。層番号 τ(i) は中心時刻の絶対値。qₙ は τ(i) < n のすべての Pᵢ が固定する部分空間への x の直交射影である。BIP_project を閾値未満の射影族に適用し、BIP_strong の有限語近似と BJA の核消失で極限を確定する。

差 dₙ = qₙ − qₙ₊₁ は互いに直交し、部分和は x に収束する。時間層をこの順に加えた場合の分解で、単一時刻だけに依存する関数への分解や確率独立性は主張しない。

## 同一時刻の可換性と有限彩色

BJE_radius は交換の中心から各辺までの座標差を1以内に抑える。BJE_face は四辺面の辺の始点を各座標で幅1に抑える。このため中心がいずれか一座標で4以上離れれば、交換する辺を共有せず、両者が同じ四辺面に寄与することもない。BJE_weight、BJE_commute、BJE_preserve、BJD_parallel を通して配置と射影の可換性を得る。

空間3座標を各々4で割った非負剰余で色を付ける。異なる時刻なら BJD の結論を使う。同一時刻で同色なら中心が一致するか、上記の分離を満たす。BJE_blocks は任意の有限添字集合から各色の重複のないリストを作り、BJD_block により二乗ノルムの減少を初期残差の二乗和で抑える。色の総数は 4³ = 64。最小彩色数は未確定。

## 散逸総和への移送

τ(i) = n のとき、BJE_dir により ‖dₙ−Pᵢdₙ‖² ≤ ‖x−Pᵢx‖²。異なる層の可換性から左辺の残差がそれ以前の層すべてに固定されることを使う。各層の有限部分和で r‖dₙ‖² を回収できれば、BJE_gap は全交換の残差二乗の任意の有限部分和の共通上界 M に対し r‖x‖² ≤ M を与える。直交性で和が望遠鏡型に整理され、定数 r は層数に依存して減少しない。

未解決点は、すべての層・中心化元で使える r > 0 の内在的構成。有限彩色は同色内の可換性を保証するが、異色間の角度や一巡での一様な収縮は別の問題である。

## 表現・Wilson展開・混合

- BJE_haar は BJC_degree を反復し、二方向の隣接次数に分ける Haar モーメントの総量が任意深度で保存されることを証明。全既約分解や次数別散逸の下界は未完。
- BJE_orbits は有限集合を保つ反転対合と、同一支持・同一係数を仮定する。実 Wilson 重み u,v の始点重み付き項の総和の2倍は、−(v−u)²/(v+u) に係数を掛けた総和に等しい。固定点も含む。対合そのものを全展開から得る課題が残る。
- BJE_tuned は近距離の費用 Nr ≥ k log 4 + log(1/a) と、6枝の遠距離混合評価、(6q)^d ≤ a(1−6q)、6q < 1 等の下で |F| ≤ a(C+E) を導く。実調整列からの仮定の導出は未完。q は抽象的な一枝の上界で、調整列の 72|β| を代入していない。

C60 と DO η は群作用・共同識別の着想に用いた。形式的依存は格子側の既証明を利用した。連続極限の構成や正の物理質量ギャップの無条件証明は含まない。

## 検証記録

[別 runner 認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52247824033) ／ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52249623448) ／ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52250684705) ／ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/335aa8a4e1980c746e4d8df7b28a7949e56184cd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralOrthogonalLayersSpatialColoringV1_PZ37BJE.lean)

R1 は親の比較ジョブ指定を修正。R2・R3 は記法の事前検査、座標不等式、有限和の書き換えを修正した。R4 は Lean の検査に通ったが、彩色の公理集合が propext と Quot.sound の2件で完全一致条件を満たさなかった。R5 は異なる空間座標を Classical.choose で選ぶ証明を採用した。14定理の文は維持。公理は各定理とも Classical.choice, Quot.sound, propext。runner 1000473307 と 1000473306 で独立認証した。
