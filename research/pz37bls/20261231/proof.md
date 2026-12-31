# PZ37BLS　同一観測の予測残差、交換と費用

BLR R2 正本 d6953a0fca30639a8e46a4cf80e98105ad5022e1 に追記。宣言名は p4Q2PZ37BLS_ の後を示す。紙上の評価、Lean の入力、実調整列でなお未証明の条件を区別する。

## 1　SU(2) 一辺の角積分

BLR の記号 z=cos θ, Y=t(1−z²), D=Y−3z。angle は cos θ sin³θ exp(t cos θ) の微分を積分する。規格化後に E[zY]=4E[z²]−1。BLR_angles の j=1 から E[Y²]=5E[zY]。second はこの二式を ED²=1+5Ez² へ送る。fourth は点別に (Y−3z)⁴≤8(Y⁴+81) を証明。BLR_fourth と組み合わせる。link は BLO_radial を実六ステープルに適用し、移動後 Haar の非規格化二次・四次条件を入力に元の重み付き絶対応答を分配関数の 1/91 以上とする。t=0 でも割らない。SU(2) と単位四元数の同定から極角測度 (2/π)sin²θ dθ への移送、角度側のモーメントから link の両入力までの全積分の合成は未形式化。

## 2　片側時間平均と基準時間面

定常可逆な両側無限時間鎖の経路 L² で P₀ を X₀ への条件付き期待値、xⱼ=f(Xⱼ) とする。T は時間面の自己共役 Markov 作用素。経路上ではこれを P₀ を通じて延長する。Markov 性から P₀xⱼ₊₁=T P₀xⱼ、可逆性から自己共役。markov はこの再帰と対称性から P₀xₙ=Tⁿx₀ および ‖P₀xₙ‖²=⟨x₀,P₀x₂ₙ⟩ を導く。slice は実際の condExpL2 で可算和と射影を交換する。r=1/(1+a)∈(0,1) のとき ‖xⱼ‖=1 なので幾何級数で絶対収束する。従って

    F=Σⱼ (1−r)rʲ xⱼ,     M=P₀F=u(X₀),     u=(I+B)⁻¹f,     B=(1−T)/a.

前後の条件付き独立性と可逆性による OS 同値は BLR の紙上議論。M は時間面固定反射で不変。時間平均 F と M の交換微分を同一視しない。実 Wilson 経路とこの Markov 表示、有限周期箱からの移行は別途必要。

## 3　独立な有限試験と必要な時間幅

μ 保存である必要のない水平交換候補 Uᵢ を外部を固定する有限自由辺に取る。Sᵢ=−div_μ Uᵢ、Sc=Σ cᵢ Sᵢ。Uᵢ が滑らかで外部関数を動かさなければ、部分積分と稠密性から E[Sᵢ|ℰ]=0。‖f‖₂=1 とし

    Gᵢⱼ=E[Sᵢ Sⱼ], bᵢ=E[Uᵢ f]=⟨f,Sᵢ⟩, η(c)=2cᵀb−cᵀGc.

gain は η≥15/16 と ‖f−Sc‖₂≤1/4 の同値。projection は実際の condExpL2 を使って ‖R‖₂=‖E[f|ℰ]‖₂≤1/4 を示す。共通の外部に X_{−n} を含めると塔則と可逆性から ‖Tⁿf‖≤‖R‖。jump は定常正規化の下で E(f(X₁)−f(X₀))²≤2a から一段損失≤a を導く。

common は同じスコア Sc の評価と射影の縮小性・塔則の不等式を入力に BLR_construct を合成する。5kna≤1, 0<L≤qa, 16qa≤k のとき

    q⟨u,(1−T)u⟩−2q²‖(1−T)u‖² ≥ kL/8.

有限正スペクトルで obstruction は一段損失≤a と C_f(n)≤1/4 から na≥3/4 を強制する。さらに紙上で Jensen より (1−a)^n≤C_f(n)（0<a<1）、よって格子極限で liminf na≥log 4。n を固定してはならない。時間幅の例は na≥log 4 を許し、なお qa≤1/(80na) を同時に満たす必要がある。固定格子単位で全方向に 1−T≥δ>0 が続くなら a<δ では一段条件は不可能。別の更新作用素のギャップはこの T のギャップと同一視しない。

## 4　特異 Gram と条件付き Poisson 方程式

best は有限次元係数からの線形写像の像に直交射影し、正規方程式と最適性のピタゴラス等式を導く。特異 G でも射影されたスコアは一意。係数や費用が一意とは限らない。refine は新方向 v への残差射影での正確な利得。既存部分空間への直交性を維持するには新方向から既存像への射影を引く。

poisson は実 Hilbert 空間上の連続強圧双線形形式と右辺の Riesz 代表から弱解の存在一意性を Lax–Milgram で示す。実自由ブロックでは境界ごとの平均零 H¹、形式 ∫⟨∇ψ,∇w⟩、右辺 ∫(f−R)w。固定格子のコンパクト連結積群の正の滑らかな密度では通常の Poincaré と密度比較で強圧性を得るが、定数は格子に依存する。境界パラメータ依存性・楕円正則性・ゲージ共変な持ち上げと BLQ_weak、BLR_stationary までの実配置上の合成は紙上。断面の条件付き Poisson 強圧性を物理的ギャップとして使わない。

## 5　同じ係数での応答と費用

U=Σ cᵢ Uᵢ, d=div_μ U=−Sc。部分積分で p=E|UM|≥⟨u,Sc⟩。exchange は η≥15/16、BLQ で得る ‖u‖≤1, ⟨u,f⟩≥1/2 と BLR の部分積分評価から

    p≥1/4,    K≤16A+(45/4)(2C+A)

を導く。A≥E|U²M|, C≥‖M‖∞。規格化前に |f₀|≤H, 分散≥σ²>0 なら中心化と Markov 縮小性から C=2H/σ を使える。分散の下界を忘れると規格化に伴う発散を見落とす。許容補助辺を確保し BLQ の切断二場の条件を満たす場合に BLR の選択と比の評価を使える。

## 6　実移送核の微分と独立な代替経路（紙上）

### 正規化を保つ微分

有限空間断面で正の積分核を持つ可逆な基底状態変換を仮定する。時間リンクも積分変数 y に含めれば、断面 x を出発する条件付き密度は Pₓ(dy)=exp(ℓ(x,y))ν(dy)/Z(x) と書ける。次断面の基底状態因子は ν に吸収し、x だけの因子は消える。μ と Pₓ の役割は区別する。U は元の経路上で微分し、積分のダミー変数 y は固定。H=Uℓ, J=U²ℓ と置くと

    U log P=H−EₓH,
    U²P/P=J−EₓJ+(H−EₓH)²−Varₓ H.

有限格子のコンパクト性と滑らかさで微分を交換する。U 自身の係数微分も J に入る。半トレース作用で時間面を横切る plaquette の四元数実内積表示 ℓ=βΣₑ⟨xₑ,bₑ(y)⟩ を使えば、H,J は xₑ を Uxₑ,U²xₑ に置き換えた和。Cauchy–Schwarz を辺ごとにかける前に相関を残す。kernel は有限和の絶対値比較、hessian は係数の数値上界。連続核の対応する紙上評価は

    A ≤ (1−r)E|U²f| + r C E[ Eₓ|J−EₓJ| + 2 Varₓ H ].

### この上界が役に立たない場合

I=E Varₓ H とする。M=(1−r)f+r TM と条件付きスコアの平均零から

    E|UM| ≤ (1−r) E|Uf| + r √(I E[(M(X₁)−M(X₀))²]).

積分する次断面は x を固定して新たにサンプルする。‖f‖₂=1 と f=u+Bu より ⟨u,Bu⟩=⟨u,f⟩−‖u‖²≤1/4。定常性から二乗差は a/2 以下。従って p≥1/4 かつ (1−r)E|Uf|≤1/8 なら I≥1/(32r²a)。この領域で I の一様上界を探す方針は破綻する。これは A 自体の発散を意味しない。例として円周熱核の短時間ガウス近似は直感を与えるが、ここでの不等式はガウス仮定を必要としない。

### 時間方向の相殺を残す評価

別経路として U が X₀ に射影可能、すなわち U(g(X₀))=(U₀g)(X₀) となる場に制限する。任意のブロック Poisson 解にこの条件を課せるとは限らない。P=E[·|X₀], d₀=Pd, e=d−d₀ とする。部分積分から U(PF)=P(UF+eF) を得る。再適用すると

    U²M=P[U²F+2e UF+(Ue+e²)F],
    U d₀=P(Ud+ed),    P(ed)=P(e²).

有限和の F で証明し、無限和には微分項の可積分な収束を求める。格子ごとに有限時刻だけ動かす場合は、それ以外の項の経路微分はゼロ。‖d‖₂≤5/4、‖e‖₂≤5/4、|F|≤C より

    A ≤ E|U²F| + (5/2) ‖UF‖₂ + C (2 E|Ud| + 25/8).

右辺には未知の M の微分も発散し得る一段 Fisher 情報もない。固定された有限候補に対し U²F=Σ cᵢcⱼ UᵢUⱼF, Ud=Σ cᵢcⱼ Uᵢdⱼ なので、同じ係数の二次・四次評価に落とせる。F の微分は各時間面上の空間 Wilson 流の変分で計算する。これは格子ごとの単なる最大値を一様定数に置く操作ではない。実列での射影可能性、三項の一様制御と同一 c の η 条件が残る。

## 7　極限・反例・検算

survive は共通正定数を保った格子極限、次いで形式近似極限で差の正性を送る。前提には同じ状態と同じ観測族での収束がある。単一の正方向の存在から全空間の強圧性は出ない。直和で零に近いエネルギーを加えればその方向を残せる。斜め反射の共通状態、他の全方向に対する一様定数、非自明な連続極限と物理質量は未証明。

## 8　射影可能性と外部固定を同時に課したときの補正（紙上）

X₀=x、固定境界を z、残りの自由座標を y とする。滑らかな正の同時密度、コンパクトな連結自由ファイバー、積座標での計算を仮定する。射影可能な場 U=(V(x),W(x,z,y),0) について、y 条件付き積分で
    
    E[d | x,z] = div_π V(x) + V log p(z|x) = D(x,z).

境界自身の微分はしない。条件付き密度の規格化により E[V log p(z|x)|x]=0。ゆえに

    ‖f+d‖² ≥ ‖f+div_π V‖² + E[(V log p(z|x))²].

この下界は各固定格子の滑らかな積表示では達成できる。y の条件付き密度を ρ とし、div_ρ W = −V log ρ(y|x,z) を解く。右辺の条件付き平均は零で、平均零 Poisson 解の勾配を選べば d=D。境界の固定と射影可能性の両方を維持する。補正場のノルムの一様性や追加の局所性制約は別に要る。外部が無限経路の場合、この座標表示には有限の境界層への条件付けを要する。

従って最小二乗問題は基準面上で
    ‖f+div_π V‖² + E[(V log p(z|x))²] ≤ 1/16
を検査すればよい。基準面で div_π V=−f を解けるだけでは不足する。第二項は離れた境界への依存であり、一段核の Fisher 情報そのものではない。境界と基準面の間の平行移動に敏感な場合、この制約は失敗する。有限候補の Gram は基準面発散の Gram と境界スコアの Gram の和になる。これは外部固定での不可能性と試験族の不足を区別する条件でもある。

同じ V で M=u(x) だから U²M=V²u。この等式により y 補正場の高階微分を費用に持ち込む必要がない。さらに正規化した m 段核に対して有限初期和と残差を分け、
    
    A ≤ (1−r) Σ_{j<m} r^j E|V²T^j f| + r^m C E∫|V²P^m|.

右辺には未知の u の微分がない。短時間の発散を残差へ持ち込まないよう m を物理時間で選ぶ。初期和と m 段核の一様評価は未達。

## 検算の範囲

check.py は可逆二状態模型で同一直線上の二つのスコアからなる特異 Gram の利得と両端予測を有理数 256 条件で照合する。円周上の滑らかな条件付き密度については 7 個の集中度と各 64 個の基準点で二階微分の正規化恒等式と絶対値上界を離散積分で調べる。Wilson 調整列の検算とは区別する。

## 認証済み宣言

- [p4Q2PZ37BLS_best](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L296)
- [p4Q2PZ37BLS_gain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L312)
- [p4Q2PZ37BLS_refine](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L325)
- [p4Q2PZ37BLS_projection](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L335)
- [p4Q2PZ37BLS_slice](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L344)
- [p4Q2PZ37BLS_markov](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L352)
- [p4Q2PZ37BLS_jump](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L368)
- [p4Q2PZ37BLS_poisson](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L375)
- [p4Q2PZ37BLS_angle](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L387)
- [p4Q2PZ37BLS_second](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L406)
- [p4Q2PZ37BLS_fourth](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L410)
- [p4Q2PZ37BLS_link](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L422)
- [p4Q2PZ37BLS_hessian](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L452)
- [p4Q2PZ37BLS_kernel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L457)
- [p4Q2PZ37BLS_exchange](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L465)
- [p4Q2PZ37BLS_common](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L479)
- [p4Q2PZ37BLS_obstruction](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L497)
- [p4Q2PZ37BLS_survive](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/37f60dc58a0e7158c145b4031cf9e7ef5a533f56/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS.lean#L508)
