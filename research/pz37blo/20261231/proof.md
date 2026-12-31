# PZ37BLO　空間 Wilson 流と短時間モーメント

## 適用範囲

BLN 正本 ba6989a26dc74e13c88865d48d1b175efa0cf025 上の追加。以下の紙上構成と Lean 宣言を区別する。実調整列で必要な一様評価は未解決。KuuOS main d790d6216d5339492edcda9f771756be388c876a の QiC60KanV7_222 は atlas222 等、DependentOriginationEtaPrimeBoundary は rulePB 等に依存する。時間面間で同じ写像が使えるか、同じ重なりで合成できるかを点検する設計に使った。C60 の有限被覆や五角形から Wilson 測度の正値性を移送する写像は与えられていない。他リポジトリの import はない。

## 1　内在的な六ステープル条件付け

一辺が一作用面に重複しない四次元周期箱で他辺を固定し、向きとトレースの巡回を揃える。条件付き測度の密度は exp(b Σᵢ χ(y vᵢ))/Z、χ は半トレースで b≥0。BHA_axis の軸 u に右移動すると t=b RadK ∈ [0,6b]。BLO_radial は任意の連続実テスト関数の非規格化積分を実 SU(2) 上で移す。F=1 でも移せる。Z>0 は正の連続密度とコンパクト性から従う。t=0 なら Haar のまま。

紙上の残りのスカラー化は次の通り。移動後の密度は共役不変なので既約ユニタリ表現での平均は Schur の補題でスカラー。次数 n、次元 n+1 の値は uₙ の期待値を n+1 で割ったもの。t=0 の非自明次数ではゼロ。t>0 で角度 θ の重みは exp(t cos θ) sin²θ。sin³θ exp(t cos θ) の端点差から 3 Eχ = t E(1−χ²)。BLN_ratio の残る分散条件は E(1−χ)²≥0。条件付き核との同定、全次数の表現行列と角積分は未形式化。

## 2　同じ平滑化閉路の多表現 Gram

同一の確率変数 x に対し u₀=1, u₁=2x, uₙ₊₂=2x uₙ₊₁−uₙ。μᵢ=E uᵢ。BLN_fusion の有限和を積分して Gᵢ,ᵢ₊d=Σⱼ₌₀ⁱ μ_{d+2j}−μᵢμᵢ₊d。BLO_gram は線形汎関数版、positive は中心化二乗和の非負性。一般の連続分布で線形性を全関数に置く必要はなく、紙上では有限個の有界連続関数の張る空間で足りる。G の核を保持し vᵀGv>0 でのみ規格化。恒等表現や x が定数の場合は分散が消える。有限の正の Wilson 密度で閉路が単純なら一辺を動かして全トレース域が得られる。下記の有限時間流は微分同相なので非定数性は残る。これだけでは分散の一様下界は出ない。

## 3–4　有限格子の時間面ごとの流れ

各時間面の空間リンクの積群に双不変計量を置く。各空間辺 e と同じ始終点の四本の迂回路積を足して Cₑ とし、反エルミート無跡射影を P とする。規約を dVₑ/ds=P(Cₑ Vₑ†)Vₑ, V(0)=U と選ぶ。空間 plaquette 作用の負勾配で、計量の定数は流れ時間に吸収する。時間リンクは動かさない。有限次元コンパクト群上の滑らかな場なので正負全時間で一意解があり逆写像は負時間の流れ。ゲージ変換で Cₑ は Vₑ と同じ両端変換、射影は共役と可換、従って一意性により流れは共変。時間反射が空間リンクを面ごと入れ替えるとき同じ写像を全時間面に適用すれば可換、正時間支持を保つ。元の測度の反射陽性を合成で使用できる。斜め反射に同じ証明は使えない。

[Sakai–Sasaki §II.B](https://arxiv.org/abs/2211.15176) の三次元拡散半径の規約で sₐ=τ/a², a√(6sₐ)=√(6τ)。これは拡散尺度であり厳密な有限支持半径ではない。閉路辺数は例えば ⌈R/a⌉、箱の大きさも確保する。BLO_staple, update は三辺積と共役共変な一因子更新、slices は時間反射陽性、physical は時間換算。ODE 自体、四本の和と射影、無限体積収束は紙上または未解決。

## 5　長時間差を使わない窓検出

正規化した同一の中心化観測 f、正の自己共役縮小 T、スペクトル確率 ν に対し y=q(1−λ)。m≤q⟨f,(1−T)f⟩、q²‖(1−T)f‖²≤B と置く。無限時間表示では用いるのは C₀,C₁,C₂ のみ。α≥0 として

    y−2y²−α ≤ 1_[α,1/2](y).

区間の左は y<α、右は y>1/2、内部の二次式の最大値は 1/8 以下。従って窓質量 ≥ m−2B−α。さらに 1−y≤λ^q≤1/(1+y) は帰納法。窓内で x=λ^q は [1/2,1−α/2] に入る。BLN_band と合成し

    C_q−C_2q ≥ α(m−2B−α)/4.

BLO_lower, upper, window, mass, gap は有限スペクトル版。積分版は同じ点別不等式の積分。δ=m−2B>0 なら α=δ/2 で δ²/16。実時間 qa→L>0、⟨1−T⟩≥c a、‖(1−T)f‖²≤K a² なら 0<L<c/(2K) で正の余裕が生じる。箱長が固定され q=N/4 なら L は自由に取れない。一次だけでは ν=(1−a)δ₁+aδ₀ で差がゼロ、二次上界だけでは δ₁ が反例。真空固有値を除く場合は 1 を 1−a² に変えても差は極限で消える。二次条件は強く、必要条件ではない。

周期 P≥4q の単一モードで Cₖ=(λᵏ+λ^(P−k))/(1+λᴾ) とすると差は x(1−x)(1−λ^(P−3q))/(1+λᴾ)。従って同じ窓内で少なくとも α²/16。BLO_period は P=4q の分子。周期測度の C₁,C₂ を無限時間モーメントに代入しない。正のモード表示とその重みについての評価が別途必要。

## 6　交換比に向けた独立な二経路

BLO_exchange は t>0, 0<D≤K, c≥0 で t c+t² K≤A≤t S+t²D なら S²/(2D)≥c²/(2K)。例えば不変流の平均絶対変位 A には速度と加速度を積分した Taylor 上界を使う。変位下界は別途必要である。相関差や BLN_obstruction を逆向きに使っていない。

紙上の別構成。有限格子の正の滑らかな Wilson 密度 μ に独立な一様円周 θ を付加する。外部予測に使う変数を固定する滑らかなベクトル場 V を選び、d=div_μ V とする。積空間上で

    X = cos θ V − sin θ d ∂θ.

加重発散は cos θ d−cos θ d=0。コンパクト性から完備で積測度を保存する。θ↦π−θ で流れは反転する。観測 M が θ 非依存なら XM=cos θ VM、X²M=cos²θ V²M+sin²θ d VM。従って拡大系で S=E|XM|, D=E|X²M| と定めると

    S=(2/π)E|VM|,   2D≤E|V²M|+E|d VM|.
    S²/(2D) ≥ (4/π²)(E|VM|)² / (E|V²M|+E|d VM|)   (D>0).

例えば自由辺方向の勾配 G に対し V=G/(ε+‖G‖²) と置くと VM=‖G‖²/(ε+‖G‖²)。μ{‖G‖²≥ε}≥p なら S≥p/π。加速度予算が K なら比は p²/(π²K) 以上。V が予測変数を保存する限り M から任意のその変数の関数を引いても軌道微分は同じである。予測領域が M 自体を決定すれば全ての許容 VM はゼロとなる。拡大系から元の許容交換クラスへの移送、実列の p と K、既存の S,D と係数規約の一致は未証明。平滑化写像そのものを μ 保存交換とみなしていない。

## 7　極限への量化

BLO_limit は同じ k の二次形式不等式を収束する各試験対へ渡す。共通反射状態で試験族の全有限線形結合に同じ k>0 が成立し、極限で真空直交空間の形式核をなし、閉形式のノルムで近似できれば全領域に移る。非零ノルムの極限観測も要る。単一窓が正でも直和に零へ集積するエネルギーを足せるため、全空間のギャップにはならない。共通状態、調整列の一様評価、非自明な連続極限と正の物理質量の同時実証は開いている。

## 認証済み宣言

- [p4Q2PZ37BLO_radial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L289)
- [p4Q2PZ37BLO_gram](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L318)
- [p4Q2PZ37BLO_positive](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L331)
- [p4Q2PZ37BLO_staple](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L337)
- [p4Q2PZ37BLO_update](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L343)
- [p4Q2PZ37BLO_slices](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L349)
- [p4Q2PZ37BLO_physical](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L361)
- [p4Q2PZ37BLO_lower](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L365)
- [p4Q2PZ37BLO_upper](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L374)
- [p4Q2PZ37BLO_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L383)
- [p4Q2PZ37BLO_mass](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L390)
- [p4Q2PZ37BLO_gap](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L412)
- [p4Q2PZ37BLO_period](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L429)
- [p4Q2PZ37BLO_exchange](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L433)
- [p4Q2PZ37BLO_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/db5f7b0f8c3a1746e513a78a18810125146ad2b7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO.lean#L443)
