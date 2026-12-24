# PZ37BGA　一正時間での非零相関と正のスペクトル最小値

[正式PR #8280](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8280) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d7729100ab81c839adc68cd65b0bf680e4fe1de6/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralOneTimeSurvivalSpectralMinimumV5_PZ37BGA.lean) ｜ [認証記録](record.json)

PZ37BGA R3 #8279 で9宣言を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 d7729100ab81c839adc68cd65b0bf680e4fe1de6、正式検証head ddbfa5f8ecdafec1c89095a9c0f3f432b11fdc08。許容公理は Classical.choice、Quot.sound、propext のみ。

## 何を仮定するか

極限候補の複素Hilbert空間を K とし、対称な強連続収縮半群 T、T(0)=I、稠密な線形試験写像 X:D→K を固定する。生成子 H の符号規約は T'(0+)x=−Hx。τₙ→t>0。各 f で Nₙ(f)→‖Xf‖、Cₙ(f)→Re⟨Xf,T(t)Xf⟩ とする。

- 各 f で十分大きな n に対し 0≤Cₙ(f)≤exp(−mτₙ)Nₙ(f)²、m>0。閾値は f に依存してよい。
- 一つの固定した f₀ で十分大きな n に対し b exp(−Lτₙ)≤Cₙ(f₀)、b>0。L は実数。下界の試験ベクトルを n ごとに取り換えない。

BGA_joint はこの入力から Xf₀≠0、非自明な K、正時間の厳密に正の対角相関、閉自己共役グラフ Q、生成子の二次形式下界、複素スペクトルの実半直線への包含、実スペクトル最小値 Δ=‖R‖⁻¹−1≥m>0 を同時に得る。R は Q との関係 R(x+y)=x ⇔ (x,y)∈Q で特徴付けられる。最小値が固有値であることや孤立性は含まない。

## 証明と再利用

1. BGA_limit は BFN_pass の上界と下界の極限を合わせ、b exp((m−L)t)≤‖Xf₀‖² を得る。左辺が厳密に正なので試験ベクトルが残る。BGA_obstruction は同じ下界と相関の零収束が両立しないことを独立に示す。
2. BFZ_gap が一正時間から二進時刻を経て右微分グラフの下界とスペクトル包含を与える。BFX_construct の R=∫₀^∞exp(−u)T(u)du は各ベクトル上のBochner積分。BFY_origin により同じ Q を復元し、BFY_symmetric、BFY_adjoint、BFY_injective を使う。別のグラフを導入しない。
3. BGA_top は実スカラー制限 S の正性を (Rx,x−Rx)∈Q と生成子の非負性から得る。非零ベクトルにより BEC_norm を適用でき、r=‖R‖=‖S‖>0 が実スペクトルに属する。BGA_pole は r⁻¹−1 で複素逆作用素があればその実スカラー制限と BEA_unit から rI−S が可逆になる矛盾を使う。
4. BGA_below は 0≤s<r⁻¹−1 に対し (r⁻¹−1−s)‖x‖≤‖y−sx‖ をグラフ上で示し、BEQ_dense と BEQ_inverse で有界逆作用素を得る。BGA_minimum は BFZ の包含で負の実数も排除し、実スペクトルの IsLeast を導く。スペクトル測度の外部入力はない。

## 計画E・Fと適用の境界

BGA_average と BGA_lattice は BFY_average の有限和条件を格子ごとに使う。時刻 τₙ=2aₙkₙ、相関 Cₙ(f₀)=Aₙ(kₙ) を最終的に同じ n で要求する。各格子の正値性と相関比単調性、分散の対角和と非対角予算、一段損失の行ごとの上界は入力のまま残る。固定物理台で真空差引きした空間プラケットの各項を同一Gibbs測度、OS完備化、二格子転送、複素Hamiltonian、スペクトル測度族に結び付ける検証が必要。計画Fの粗視化では捨てる成分と交差項の一様制御が必要。

固定強結合で既知の有界励起の相関消失が適用される列では、BGA_obstruction により正の固定下界を供給できない。調整Wilson列でエネルギー・エントロピー競合とYoshida型空間混合を用いて上下界と収束を同じ列で実証する課題が残る。熱浴時間とEuclidean時間 2aₙkₙ、物理実時間を区別する。

真空を含む空間では不変な単位真空に m>0 の上界が成立しない。物理的な適用は K=Ω⊥ の同定と不変性を必要とする。非自明性は極限の励起空間に非零ベクトルが残るという意味であり、相互作用性や非ガウス性、連続極限の存在はこの定理からは出ない。

## 修復記録

R1 [#8276](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8276) は複素線形作用素の実スカラー制限で CompatibleSMul を合成できず、両runnerの診断が一致した。R2 は BFX の Complex.real_smul と mul_smul による IsScalarTower ℝ ℂ H の構成を pole、top の区間だけに置いた。新たな仮定はない。診断と修復受領書は record.json に保存。

R2 [#8277](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8277) で両runnerと比較が成功した。続く正式PR [#8278](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8278) は BGA_lattice の宣言先頭から証明開始までの距離が静的検査の30行を超過した。R3 では同定理の6か所の改行と字下げのみを変更した。元に戻した全バイトとR2の認証候補、正式PRのソースを照合し、全9定理の内容を保持した。
