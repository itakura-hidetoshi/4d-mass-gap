# PZ37BGC　空間混合から共分散の行和へ、正の物理距離での時間差評価

[正式PR #8285](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8285) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/9d3d145c7712965e89d6ac9659f3b9f4dcbcaa82/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSpatialMixingTimeSmoothingV5_PZ37BGC.lean) ｜ [認証記録](record.json)

PZ37BGC R2 #8284 で11定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 9d3d145c7712965e89d6ac9659f3b9f4dcbcaa82、正式検証head c3a6363c31f351ddd9f369879c69c7d5f9be0d8c。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

各格子で実OS空間、真空 Ω、自己共役な一格子転送 U（‖U‖≤1、UΩ=Ω）を固定する。BGB の真空差引き平均 v と二格子転送 U² を使う。C(j)=‖Uʲv‖²=⟨v,(U²)ʲv⟩。Fⱼ(i,l)=wᵢwₗKⱼ(i,l) として C(j)=ΣᵢΣₗ Fⱼ(i,l)。K は BGB_kernel の連結共分散であり、BGB_wilson の行列要素表示があれば同一のGibbs積分に戻せる。

0<a≤A、m>0 を空間の減衰率、d(i,l)=Σⱼ|lⱼ−iⱼ|、Eᵢₗ=exp(−ma d(i,l))、D=(A+2/m)³ と記す。m は極限のHamiltonianのギャップとは独立。s は任意の有限な空間台。

## 空間混合と一様上界

BGC_lattice は l↦l−i の三座標への単射で有限台を整数箱に入れ、BFS_lattice を使って a³Σₗ Eᵢₗ≤D を示す。箱の幅や中心には依存しない。

BGC_yoshida は固定強結合 |β|≤1/6912 の BCZ_envelope を熱浴時間0で使う。c₀=7/23040、近距離上界 uv、n>r で遠距離上界 c exp(−c₀(n−r))、d≤3n、3ma≤c₀ の条件で上界は max(uv,c)exp(c₀r)Eᵢₗ。BGC_mix は |wₗ|≤Pa³ を使い、M=P max(uv,c)exp(c₀r) として絶対行和を |wᵢ|MD で抑える。既存の軸方向平行移動の定理を三次元の全変位に自動適用していない。各対でこの分離と近・遠距離評価を供給する必要がある。

BGC_row、BGC_sum は一般の符号付き項に対して片側の包絡を移送する。Σ|wᵢ|≤W、|F₀(i,l)|≤|wᵢ|Ma³Eᵢₗ の下で C(0)≤B:=WMD。物理台の重み wᵢ=Za³φ(ai) では Z と φ の積の上界やその重み付き総和を格子ごとに確認する。調整Wilson列では固定強結合の定数を流用せず、必要な包絡を直接入力できる。

## 分散下界

BGC_variance では時刻 q で uᵢuₗ−Fq(i,l)≤|wᵢ|εa³Eᵢₗ を仮定する。u は近接点のブロックに台を限定できる比較関数。負の寄与を許したまま総和すると

C(q)≥(Σuᵢ)²−WεD≥b>0。

最後の正の余裕は入力。上界だけからは零核も排除できない。実際の格子列で正の寄与を一様に確保する課題を明確に残す。

## 二格子時間差を得る二つの経路

**正の物理距離を取る経路。** BGC_time は BGB_moments の対数凸性と収縮性から、C が減少し、Dⱼ=C(j)−C(j+1) も減少することを使う。(q+1)Dq≤C(0) が従う。BGC_loss では δ>0、a(q+1)≥δ の下で

0≤C(q)−C(q+1)≤aB/δ。

BGC_order は一様な B,δ から列の IsBigO を与える。この経路では時間差核の点ごとの O(a) を要求しない。対象は U^q v の分散と時間差であり、元の v の時刻0に無条件で戻せない。反射面からの片側の物理距離は aq、相関に対応する二格子物理時間は 2aq。

**時刻0での直接評価。** BGC_direct は |F₀−F₁|≤|wᵢ|aD₁a³Eᵢₗ の入力を和に移し、絶対時間差を aWD₁D 以下にする。この追加評価は空間混合だけでは出ない。例えば単位真空を固定しその直交成分を零に送る直交射影なら、非零の励起は最初の一段で全て失われる。この例は論理上の注意で、Wilson列の反例ではない。

## BGB・BGAへの接続

BGC_estimate は BGB_average を使い、上記の上界・比較下界と正の距離を同一の v に適用する。L≥0、B/δ≤Lb、2aL≤1 なら BGB_propagate より全 k で C(q+k)≥b exp(−2aLk)。U^q v を新しい試験ベクトルとして BGA_joint に渡す際には τₙ=2aₙkₙ、同じ固定試験 f の Cₙ(f)=Cₙ(qₙ+kₙ) を確認し、稠密試験族の上界と収束を同じ列で示す必要がある。

エネルギー・エントロピー競合とYoshida型混合を基礎に、熱浴時間、Euclidean時間、物理実時間を区別する。固定強結合にとどまる有界励起の消失障害は残る。調整Wilson列での包絡・正の比較下界・極限構成と非自明性の実証は未完了。

## 修復履歴

R1 [#8283](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8283) では絶対値と乗算の字句境界、pow_succ' の書換え対象の指定に失敗した。両runnerの診断が一致した。R2 は乗算の前後に空白を置き、作用素 U と指数 n を明示した。11定理の文を維持。診断、アーカイブの識別子、修復受領書は record.json に記録する。
