# BMB　条件付き発散による内部補正と端点の Fisher 情報

[BMA](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/f069df4e83cfc76b49b70cb4a5f2c0ae8c3ed8b6/research/pz37bma/20270101/proof.md) の正規化を使う。以下の模型の微分、楕円正則性、確率過程の同定は紙上。BMB_ で参照した宣言についてはリンク先の仮定の範囲が Lean の証明範囲。

## 1　端点の変分公式

有限積 SU(2) 上の正で滑らかな定常可逆核 p(x,y) を Haar に対する密度で書く。π を定常分布、T を一歩の作用素とする。Wilson 核では時間リンクをここで積分しておく。観測 f は平均零・分散1、中央場 V は −divπ V=f。以下、中央 x を固定し z の条件付き確率を pₙ(x,z) dz とする。

    h(z)=−Vₓ log pₙ(x,z),    Iₙ(x)=Eₓ h²,    Iₙ=Eπ Iₙ(x).

正の滑らかな有限箱なので微分を積分内に入れられる。Eₓ h=0、中心化 b=y−Eₓy に対して Eₓ hb=−VₓTⁿy。微分では y を固定する。

    Iₙ(x)=max_y { −2 VₓTⁿy − Varₓ y }
          =max_{Varₓ y>0} (VₓTⁿy)² / Varₓ y.

上段は差が Eₓ(h−b)²、下段は Cauchy–Schwarz。両者で y=h が有効（下段は h≠0 の場合）。h=0 の場合は上段が常に使える。BMB_variation, ratio は L² で中心化作用素を用いて最大値を形式化。BMB_integral は測度に対する上段の不等式。条件付き期待 P について P h=0 を使う。最大化は x の平均より前。単一の観測で置換することはできない。

内部場を含む片側スコアを s として、中央の負の発散 f は除く。端点の速度が零なら積分部分により E[s|x,z]=h。したがって任意の中心化端点試験 b に対して

    E s²−(2E sb−E b²) = E(s−h)² + E(h−b)².                 (BMB_projection)

左辺は明示した場と観測だけで検算できる。負なら符号・規格化・条件付けのいずれかが誤っている。BLZ のファイバー補正で s−h を消すと、上界は厳密に達成される。この手順だけでは値の小ささは分からない。

## 2　単純輸送を使わない構成

片側の経路を X₀,…,Xₙ とする。v₀=V(X₀)。時刻 i の過去を固定し、

    σᵢ(y)=−∂_{vᵢ,x} log p(Xᵢ,y),
    −div_y(p(Xᵢ,y)∇φᵢ(y))=p(Xᵢ,y)σᵢ(y),
    Wᵢ=−∇φᵢ,   vᵢ₊₁=Wᵢ(Xᵢ₊₁).

右辺の積分は零。定数直交上で解き、−div_p Wᵢ=−σᵢ とする。固定箱なら強圧性・滑らかさがあり、各速度への依存は線形。別法として普通の Haar Laplacian で同じ右辺を解き W=−∇φ/p としてもよい。速度の評価には重み付きの方が自然。ゲージ変換は等長、同時密度が不変なら解の一意性から共変（BMA_fiber, BMB_relay）。さらに時間リンクを積分せずに使う場合は、各時間リンクの条件付き密度に対し、両空間端の微分による追加スコアを同じ方法で消す。条件付き平均零なので可能。周辺測度での結論を無補正で全リンクに移さない。

実際の場は時刻 i に αᵢ vᵢ、α₀=1, αₙ=0 とする。vᵢ は過去と現在のみの関数。経路密度の対数を微分すると、遷移 i に由来する始点項は αᵢσᵢ、次の変数の発散と終点項の和は −αᵢ₊₁σᵢ。次の遷移の始点項は別に数える。異時刻の偏微分は発散の対角に現れない。よって

    s = ∑ dᵢ σᵢ(Xᵢ₊₁),   dᵢ=αᵢ−αᵢ₊₁,    ∑ dᵢ=1.

σᵢ はマルチンゲール差。決定論的な dᵢ について Jᵢ=E σᵢ² とおけば E s²=∑dᵢ²Jᵢ（BMB_energy）。Jᵢ>0 の場合 c=1/(∑1/Jᵢ)、dᵢ=c/Jᵢ が最小で

    ∑dᵢ²Jᵢ−c=∑Jᵢ(dᵢ−c/Jᵢ)².                            (BMB_resistance)

Jᵢ=0 ならその位置で全係数を落とせる。従って Iₙ≤c であり ∑1/Jᵢ≥30 は十分。c が大きい場合、適合的な場の中のこの構成が不足しただけで、端点の下限にはならない。両側は X₀ を条件に独立、各側が中心化される。Iₙ≤1/30 なら端点への射影後の全費用は 1+2Iₙ≤16/15（BMB_boundary）。未射影の場でも各試行費用が同様に小さければよい。

## 3　実 Wilson 核からの一歩評価

時間リンク u も残した遷移を p̃(x,y,u) とする。時間面作用の対数重みを τ、空間作用を H、基底状態を ψ とすれば

    p̃ ∝ exp(τ−H(x)/2−H(y)/2) ψ(y)/ψ(x).

規格化を微分すると σ̃=−∂ᵥτ+E[∂ᵥτ|x]。時間リンクを積分した σ はその条件付き期待。従って一歩 Fisher 二次形式 Fₓ(v)=Eₓσ² には、場に依らない次の粗い上界がある。

    Fₓ(v) ≤ Var(∂ᵥτ|x) ≤ β²(∑辺 |vₑ|)².

より鋭い平均評価には BMA §4 を使う。片端の全スコア f+σ̃ は f と条件付き残差の直交和。ゆえに

    2 E σ̃² = R+S₀+2T₀−1,   J₀≤E σ̃²≤(R−1+18B)/2,

B=βE|V|²、T₀≤B、S₀≤16B。BMB_seed。重要なのは a(R−1)+18aB≤2M で十分な点で、R 自体の一様上界を要求しない。BMB_gradient は勾配場の障害 2−a≤a(1+10β)R を形式化した。BMB_decay は BMA §5 の減衰入力から W(1−q)≥48 の場合に単純輸送の S≥WB/2 を与える。これらから今回の条件付き発散場の費用を推定することはできない。

## 4　一様評価に必要な一歩の検査

上の W(x,v,y) を v の線形関数として、二次形式場への正作用素を

    (ℒQ)ₓ(v)=∫ Qᵧ(W(x,v,y)) p(x,y) dy

と置く。塔則から Jᵢ=Eπ(ℒⁱF)ₓ(V)。一歩で ℒF≤F なら Jᵢ は非増加。より柔軟には F≤Q、ℒQ≤Q、a Eπ Q(V)≤M で足りる。これは n 歩核、端点の予測、目標の質量ギャップを含まない一層の行列不等式。ゲージ軌道で F は退化し得るのでその逆行列の存在を仮定しない。軌道方向でも正定値な上界を使うか、退化方向を明示する。

Jᵢ≤M/a なら等配分で Iₙ≤M/(na)。n=⌈30M/a⌉ とすれば 5k(30M+a)≤1 の下で Iₙ≤1/30 と 5kna≤1 が同時に成り立つ。BMB_trial は非増加の場合に BLZ_walk と射影を合成し、BMB_window は整数幅を選ぶ。Q 上界だけの場合は BLZ_walk に直接 M/a を使う。

検査できる別の十分条件は、各 p(x,·) の Poincaré 定数 Cₓ と Fᵧ(w)≤L|w|² に対する CₓL≤1。実際 Eₓ|W|²=Eₓ σφ≤√(Fₓ(v)CₓEₓ|W|²)。従って ℒF≤F。有限箱の存在定数からこの積の小ささは出ない。鋭い方向別の判定には上の二次形式を使う。

## 5　見通しと反例

**等号例。** 定常標準 Gaussian AR(1)、0<ρ<1、V=1。vᵢ=ρⁱ、Jᵢ=ρ²ⁱ⁺²/(1−ρ²)。逆数和から c=ρ²ⁿ/(1−ρ²ⁿ)=Iₙ。最適配分は厳密な端点値を達成する。ρ=1−a なら aJ₀≤1/2。これは比較例で、Wilson の調整則を与えない。

**滑らかな正の可逆核での反例。** 単位円の一様確率で fₖ(t)=tanh(k sin t)、p(x,y)=1+εfₖ(x)fₖ(y)、0<ε<1/2。fₖ は平均零、核は対称、正で一様有界。Fₓ(v) は ε² fₖ′(x)² v² に上下から k に一様な正の定数倍で比較できる（k≥1）。x=0 では p=1、v=1、W′(y)=εk fₖ(y)。勾配解は平均零の周期原始関数である。fₖ(t+π)=−fₖ(t) から W(0)=−εk∫₀^π fₖ(t)dt/2。よって |y|≤1/k 上で十分大きな k なら |W(y)|≥c εk、|fₖ′(y)|≥c'k。したがって (ℒF)₀(1)≥c''ε⁴ k³ に対して F₀(1)≤ε² k²。正値・可逆性だけでは ℒF≤F を保証しない。連続性から反例は開集合に残る。一方 Tⁿ の非定数固有値は (ε∫fₖ²)ⁿ。速い混合だけでもこの一歩の構成が成功するとは限らない。

**代替の最適化。** 一歩の負の発散に符号を付けた写像を D、未来の二乗費用を ‖Lw‖² とする。有限個の試行ベクトル場から ‖s−Dw‖²+‖Lw‖² を最小にする。直和空間への像を使えば BLS_best が適用できる。正規方程式 ⟨s−Dx,Dy⟩=⟨Lx,Ly⟩ から任意の増分による費用増加は ‖Dy‖²+‖Ly‖²（BMB_optimal）。厳密な発散解 w の未来費用 C が mC≤J=‖s‖² を満たせば、m/(m+1) 倍した試行解の費用は J/(m+1) 以下。BMB_trialBound は加法誤差も残す。未来費用の評価に求める端点上界そのものを置かず、残り1段から再帰する。

## 6　同一場の応答と加速度

BLZ の内部 Poisson 補正で総スコアを f+h₋+h₊ にする。中央速度を変えず、端点は固定なので、中央関数の応答も端点スコアの方向微分も内部速度に依存しない。L=(V²pₙ)/pₙ とすれば Vh=h²−L（V² は速度の変化を含む）。よって E|Vh|≤Iₙ+E|L|（BMB_acceleration）。Fisher の小ささだけで二階微分が小さいとは言えない。

二分時刻 m における速度を Wₘ(x,Y) とする。これは前半の速度 vₘ を X₀=x,Xₘ=Y で条件付き平均したもの。係数を前半で一定とし、発散相殺を最後まで使うと

    V Tᵐ b(x) = ∫ d b(Y)[Wₘ(x,Y)] pₘ(x,Y) dY.

この等式で b=Tˡ y を固定してもう一度 x 微分する。Y は積分変数として固定。Aₘ=∂ᵥWₘ とすれば

    V²Tᵐ⁺ˡ y(x) = ∫ d(Tˡ y)(Y)[Aₘ−hₘWₘ] pₘ(x,Y)dY.

従って Fˡ を後半 l 歩の Fisher 二次形式として

    E |V²pₘ₊ₗ / pₘ₊ₗ| ≤ √(E Fˡ(Aₘ)) + √(Iₘ E Fˡ(Wₘ)).

各 x,Y で後半密度の微分を絶対積分し、Cauchy–Schwarz を二回使う。Wₘ を条件付き平均せずに過去の全経路を用いるなら、その経路のスコアに戻す必要がある。Aₘ には条件付き分布の微分も入る。これで高階微分の一様性をどこで要するか明示できる。BMA_cost の同じ場での追加条件を満たせば K≤28Mobs と p≥1/4。BMB_limit は同じ応答を Gram に移す仮定で BMA_limit を適用する。全方向強圧性、共通反射状態の構成は未証明。

## 7　7課題の残りと次段階 BMC

1. 実 Wilson 核の時間リンク積分前後のスコア射影を測度上で形式化し、BMA の色固定項・三次と四次の検査を同じ低損失観測に適用する。
2. 条件付き楕円解を全配置の滑らかな線形速度写像として形式化する。Haar 解と重み付き解を比較する。
3. 各条件付き L² の最大化と端点への射影を実測度に接続し、試行上界と予測下界の差を評価する。
4. 一歩の二次形式 ℒQ≤Q を随伴ブロック別に検査し、成立しない方向には有限段の正規方程式を用いる。
5. 実調整列で aE Q(V)≤M、物理時間、低損失を独立に同時達成する。目標の長時間相関や一様な質量ギャップを仮定しない。
6. 中間速度 Wₘ の方向微分を評価し、同一場の加速度と絶対値費用を閉じる。
7. 正の Gram 下界を共通反射状態へ移す比較を構成し全方向強圧性を検証する。

C60・DO η から Wilson の条件付き密度と微分を保つ写像は示されていないため、定数を移送しない。非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

## 8　直接の一様上界を与える別経路（紙上）

実 Wilson の時間面について、速度を固定した左乗算座標で扱う。正向き空間辺3本を各頂点に置く BMA の周期箱、有限 β≥0、ゲージ不変・定常な正の基底状態、空間作用 −β∑χ を仮定する。以下の比較には低損失や長時間混合を使わない。

**配置平均 Fisher 行列の上界。** まず任意の定ベクトル u で、各リンクを exp(tuₑ)Xₑ とする。これは Haar 体積保存の測地線流。fᵤ=−∂ᵤ log π の分散を1に規格化しない。流に沿う二回の部分積分から Eπ fᵤ²=−2Eπ ∂ᵤ² log ψ。二時刻の同時密度でも同様に、始点側全スコアは fᵤ+σ̃ᵤ で

    Eπ Fₓ(u) ≤ E σ̃ᵤ²
      = (1/2) E Hess H(u,u) + E[−∂ᵤ²τ] − (1/2) Eπ fᵤ².

時間面部分は高々 β|u|²。空間部分は、u が固定なので先に配置を平均できる。ゲージ不変性で平均 Hessian は BMA §1 の色固定部分に属する。1面の寄与はその面の平均 χ と β の積に、同始点二辺の差の二乗と他の二辺の二乗の和を掛けたもの。非負の二次形式の係数を χ≤1 で置換し、頂点ごとの行列 5I−11ᵀ の最大固有値 5 を使う。従って行列順序で

    0 ≤ Eπ Fₓ ≤ (7/2) β I.

格子体積に依存しない。これは固定方向についての平均である。配置依存の V をこの式に直接代入すると誤りとなる。

**速度の条件付き二次モーメントによる閉じ方。** vᵢ を §2 の非減衰速度とし、Mᵢ(y)=E[vᵢ⊗vᵢ|Xᵢ=y] と置く。vᵢ₊₁=L(Xᵢ,Xᵢ₊₁)vᵢ と書けるので、Markov 性と可逆性から

    Mᵢ₊₁(y)=∫ L(x,y) Mᵢ(x) L(x,y)* p(y,x) dx.

これは正作用素である。各箱で配置に依存しない正半定値行列 C が存在して

    V(x)⊗V(x) ≤ C,
    ∫ L(x,y) C L(x,y)* p(y,x) dx ≤ C

なら帰納的に Mᵢ≤C。従って

    Jᵢ = ∫ tr(Fᵧ Mᵢ(y)) dπ(y) ≤ (7/2) β tr C,
    Iₙ ≤ (7/2) β tr C / n.

aβ tr C≤2M/7 で §4 の同じ時間予算に入る。F の点ごとの逆や一様な楕円定数は要しない。この検査は先の ℒF≤F とは独立の十分経路である。各段に異なる Cᵢ を用いる場合も、右辺を Cᵢ₊₁ に変えれば同じ帰納法が使える。ゲージ共変な L,V に対し、定行列の不等式が成立すれば頂点群で平均しても成立するので、候補 C は BMA の頂点別3×3行列に縮約できる。判定は一層の量だけで行える。

**この経路の制約。** N 個の直交方向 eⱼ にそれぞれ長さ b の V が現れるなら C≥b² eⱼ⊗eⱼ の全条件を足すことで tr C≥Nb²。実際には各配置で |V|²=b² にとどまる。したがって平均速度の小ささから定行列支配を主張できない。実調整列で同一の低損失 f に対しこの C または §4 の Q の一様構成には至っていない。上記の平均行列評価と条件付き端点評価を区別する。

## 9　認証範囲と再現

[独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53053583370)、[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8886)、[正式検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53054794333)。R1 の最大値を与える証人の適用式を明示し、分母を払う際の冗長な手順を修正。定理文を維持した R2 を統合。§8 は追加の紙上評価で、下記 Lean 宣言の認証範囲とは区別する。

- [p4Q2PZ37BMB_variation](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L71)
- [p4Q2PZ37BMB_ratio](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L84)
- [p4Q2PZ37BMB_integral](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L98)
- [p4Q2PZ37BMB_projection](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L109)
- [p4Q2PZ37BMB_relay](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L115)
- [p4Q2PZ37BMB_resistance](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L125)
- [p4Q2PZ37BMB_energy](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L139)
- [p4Q2PZ37BMB_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L150)
- [p4Q2PZ37BMB_seed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L177)
- [p4Q2PZ37BMB_gradient](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L184)
- [p4Q2PZ37BMB_decay](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L190)
- [p4Q2PZ37BMB_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L198)
- [p4Q2PZ37BMB_boundary](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L210)
- [p4Q2PZ37BMB_acceleration](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L218)
- [p4Q2PZ37BMB_optimal](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L234)
- [p4Q2PZ37BMB_trialBound](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L242)
- [p4Q2PZ37BMB_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c0ce119094e511a9d69e64a3c2fe47bb1fbc51/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB.lean#L250)

check.py と check.txt に、有限確率空間250例、Gaussian AR(1) 300例、スカラー正規方程式、二状態での逆向き共分散更新240例と、円上の反例に対する中点求積を収録した。円の検算では Fᵧ の分母を 1+ε で比較した下界を数値積分。数値積分の値は厳密な区間評価ではなく、反例の証明は §5 の解析による。二状態は更新式だけの検算で、連続な発散解の存在を離散点に仮定しない。

[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53055450227) は正式PRの検証成果物を継承し、再ビルドなしで import に成功した。
