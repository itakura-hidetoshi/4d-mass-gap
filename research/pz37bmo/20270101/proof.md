# BMO　有限相関による平滑化、片側端点情報と同一場の費用

[BMN の記法・出発点](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d35f8efed2db7ef0ee9a03af186c442f6beab349/research/pz37bmn/20270101/proof.md)。BMO_ は MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_ の略。以下の核、積 Haar、微分、スペクトル表示の同定は紙上で扱う。各 Lean 定理はリンク先の型の範囲で適用する。

## 1　一辺分散と必要支持数

空間周期≥2、出力の一辺を残して他の辺と前後の時間リンク、もう一層先の空間配置を固定する。BMM_bridge で中間基底状態が消え、SU(2) の左右乗法と共役が単位球の等長写像であることから、近接四空間面と二時間面の合成傾斜 κ≤6β。BMN §2 の球面部分積分による横分散 z と軸分散 v の条件 1≤(4+κ)z, 3z≤(3+2κ)v と BMG_axis から、BMO_six は D=(4+6β)(3+12β) に対して

    3 ≤ D [u v+(1−u)z],   0≤u≤1

を得る。各面からその面だけに属する一辺を選び、選択した辺同士はどの作用面も共有しないとする。BMN_normalize, BMN_center で交差がなく、N=Σc_i²、L=(Σ|c_i|)²、g を中心化された面トレースの線形結合とすると、全分散から 3N≤D(‖g‖²−‖Tg‖²)。BMO_support で 3N≤2aDL。面が重なる一般配置や平滑化後にこの評価を持ち込まない。

## 2　帯域の有限検出と低損失

定常自己共役縮小 T、B=(I−T)/a、S=(I+T)/2、0<a≤1 とする。平均零のゲージ不変な有限面観測 g₀ を選ぶ。u=S^r g₀、μ は u に対する B の正のスペクトル測度で、規格化は不要。x∈[0,2/a]、s(x)=1−ax/2。0<δ<θ≤1 に対して

    b=〈(B−δ)u,(θ−B)u〉
     =−‖Bu‖²+(θ+δ)〈u,Bu〉−δθ‖u‖².

この b は g₀ の次数 2r+2 までの有限相関だけで作れる。b>0 なら開区間 (δ,θ) が検出される（BMO_detect）。内部で被積分関数≤(θ−δ)²/4、外では非正なので μ((δ,θ))≥4b/(θ−δ)²。逆は成立しない。例えば区間 (1/4,3/4)、x=1/2 と 2 に各1/2なら b<0。重みを決めた後で同じデータから b を厳密に評価する。実 Wilson の b>0 は未確定であり、長時間 Gram や質量ギャップをその代替入力としない。

### 帯域の重みを平滑化回数から切り離す

整数 ℓ≥1、ℓa≥2 とし W(x)=(1+x)s(x)^ℓ。x≤y に対し BMI_tangent を用い

    s(x)^ℓ ≥ s(y)^ℓ+ℓ s(y)^(ℓ−1) a(y−x)/2.

(1+x)ℓa/2≥s(y) なので W は非増加（BMO_decay）。従って

    (θ−δ)W(x)²(θ−x) − W(θ)²(x−δ)(θ−x)
      = (θ−δ)[W(x)²−W(θ)²](θ−x)+W(θ)²(θ−x)² ≥ 0.

BMO_weight と BMO_band はこの点ごとの証明と積分を行う。g=S^ℓu、h=g+Bg、d=‖h‖ とすれば

    (θ−δ)(θ d²−〈h,Bh〉) ≥ W(θ)² b.

従って b>0 なら d²≥W(θ)² b/[θ(θ−δ)]>0、f=h/d の損失 1−〈f,Tf〉<aθ。BMO_low は BMJ_reverse と BML_same につなぎ M=g/d の応答 〈f,M〉≥1/2 も与える。BMN の二つの差分条件より直接的に必要なモーメント和を扱う。ℓ の決定には b の大きさを必要としないが、d の一様下界にはなお必要である。

実は 〈u,Bu〉<θ‖u‖² だけでも単調性から同じ厳密低損失が出る。帯域の下端を捨てると真空近傍への集中を区別できなくなる。b>0 は独立の検出情報として残す。

## 3　時間と速度料金の必要条件

BMO_clock は 31 R²≤1、R≥1−naθ、5kna≤1 の同時成立から 4k<θ を得る。自己共役性と偶数乗 Jensen で R=‖Tⁿ f‖≥(1−aθ)^n なので、θ を固定すると liminf na≥log(31)/(2θ)。狭い低域だけを残すと必要時間が延びる。

BMN の途中試験を同じ f,M に適用する。任意の下界 b₀≥0 が平均応答 c 以下なら BMO_fee より a t Λ₂²≥a m(31b₀²−1)。Λ₂²=Eπ|∇M|²。m=⌊4/(5a)⌋、BMN のスペクトル平均を使うと liminf c≥(1−exp(−4/5))/(8/5)>0.3441693。BMO_constant はこの有理下界で 2.13762 を超えることを証明する。指数評価は交代級数で検算。スペクトル積分から極限までの議論と微分の同定は紙上である。端点情報単独から料金込みの予算を推論しない。

## 4　同一 g の微分評価

固定した有限箱の正の滑らかな核で始点の単位速度に沿い対数密度微分を s、二階微分を v とする。Tφ の微分は中心化された φ と s の内積、二階微分は中心化された φ と s²+v の内積。積分の微分はコンパクト性と固定箱での滑らかさによる。BMO_gradient, BMO_hessian はこの Cauchy 評価。実 Wilson 一歩で X=Σ〈z_e,Y_e〉、s=β(X−E X)。測地線二次微分の非中心化項 D は |D|≤β、v=D−ED−E s² となる。従って二階微分には中心化した s² と D を使える。全辺数 E₀ のみで粗く見ると ‖s‖₂≤β√E₀、‖s²−E s²‖₂≤2β²E₀、‖D−ED‖₂≤β。

g=S^{r+ℓ}g₀ の二項展開で j=0 は g₀ の直接微分、j≥1 は φ=T^{j−1}g₀ とした同じ評価を正の係数で足す。定数の粗い評価は体積とともに発散し得るため、実際の方向分散と d を同じ係数で扱う。独立に最適化した別の観測の定数には入れ替えない。

## 5　端点情報の独立な評価と同じ補正場

S₀=Eσ²、σ=−∂_V log p_{X₀}(X₁,u₀) は時間リンクを含む一歩のスコア、V は −divπ V=f を解く同じ中央勾配場。I_j=‖E[σ|X₀,X_j]‖² が空間端点の情報である。I₁≤S₀。BMO_joint の入力列を I 0=S₀、I j=I_{j+1}（j≥1）とし、指数は n−1 とする。最初の段は I₂≤q I₁≤q S₀ を用いる。n=1 では S₀ を上界に用い、補正側の差 S₀−I₁ は別に扱う。時間リンクは最終端でも内部変数とする。

固定 X₀ の下で時刻 j の条件付き平均 r から次の s への射影では〈r,s〉=‖s‖²。Markov 性を使う。遷移核に T(x,dy)≥ε ν(dy) という共通部分があるなら、確率 ε の独立再抽選を示す補助変数も観測した場合の二乗平均が高々 (1−ε)‖r‖²。補助変数を忘れると増加しない。よって BMO_contract, BMO_power により

    I_n ≤ (1−ε)^(n−1) S₀.

Wilson 一歩で次の空間配置と時間リンクをまとめた密度は始点に依存しない正の因子と exp(βΣ〈x_e,Y_e〉) の積。前者を確率に正規化した分布に対して ε=exp(−2β E₀) が取れる。より鋭くは各段の実スコア方向の分散減少を直接用いる。この体積依存の ε は固定箱で有効でも n=O(1/a) に十分とは限らない。

両端を固定した内部条件付き密度に対する負の発散を D とし、u=E[σ|両端] とする。内部積群上で平均零の v を D grad v=σ−u により選ぶ。連結コンパクトな SU(2) の有限積で密度は滑らかかつ正。Haar の Poincaré 不等式と密度比で固定箱ごとに一様な m>0 があり、平均零弱解が一意。係数と両端への依存は固定箱の楕円正則性による。この補正は両端を参照できる全内部クラスに限る。適合的な前進制御と区別する。

補正場 −grad v で σ−D grad v=u。W=E|grad v|²=〈σ−u,v〉、m‖v‖²≤W から BMO_bridge により mW≤S₀−I_n。従って

    60(1−ε)^(n−1)S₀≤1,    mt≥60S₀
    ⇒ I_n≤1/60,    P=I_n+W/t≤1/30.

BMO_resolve と BMO_joint のこの経路は固定箱で必要な段数と料金を構成できる。n を大きくできることだけから物理時間の上限を満たすとは結論しない。中央場に条件付けてこの同じ構成を左右に鏡映し、BMJ §6 の 15/16 の係数を使う。内部場は中央観測に直接作用しない。左右の残差は中央条件付きで平均零かつ独立である。

### 有限 Wilson 箱での陽な選択（紙上）

一時刻の正方向空間辺数を E₀、空間面数を Pₛ、β≥1 とする。群の計量は単位 S³、各面の作用は β 倍の規格化実トレース。対称一歩核には空間作用の半分ずつと時間作用が入る。正の基底状態の固有方程式の積分で、始点を変えたとき被積分核の比は exp(βPₛ+2βE₀) 以下。従って π∝ψ² の最大最小比は exp(2βPₛ+4βE₀) 以下である。

単位 S³ の Haar のスペクトルギャップ3と積の分散分解から積 Haar でも Poincaré 定数を 1/3 とできる。密度の最小値と最大値で二次形式と分散を比較する。始点と端点を固定した経路では中間の基底状態が相殺し、内部空間 n−1 層、時間 n 層だけが変動する。従って以下を採れる。

    m₀=3 exp(−2β(Pₛ+2E₀)),    m=3 exp(−2β((n−1)Pₛ+nE₀)).
    U≤1/m₀,    S₀≤β² E₀ U≤Smax=β² E₀/m₀.

一番目の上界は中央 Poisson 解のエネルギーと ‖f‖=1、二番目は単位四元数への接射影と Cauchy から出る。q=1−exp(−2βE₀) として

    n=1+max(1,ceil(log(60Smax)/(−log q))),   t=60Smax/m

なら 60q^{n−1}S₀≤1、mt≥60S₀。全内部で同じ場を用い、I_n≤1/60、料金込み P≤1/30 を得る。F≤1+(18β+2β²E₀)/m₀ も成り立つ。同じ g から R=1/√m₀、J=√(1+(18β+2β²E₀)/m₀)、C=(HR²+LR)/d と取れば絶対値費用は有限。この構成が使う定数には指数的な体積依存がある。与えられた n=floor(1/(5ka)) に合わせるにはこの選択が許す段数と物理時間の独立な比較が必要。有限上界を一様上界に読み替えない。

## 6　空間作用の相殺と一様性の障害

BMN の直線試行の費用を P₀=A+D とする。D には時間曲率の符号があり D≥−R、R=βU/n と取れる。新しい実行費用 Q に対し P₀−Q≤Δ と Q≤P₀−4Z/1575+e を両側別々に評価すると、BMO_dual は

    P₀+e≤1/30+4Z/1575,    p+2(h−A)+2(Δ+R)≤K
    ⇒ 30Q≤1,    p−2(Q−h)≤K.

BMO_cost で同じ実行値を BMK_cost へ渡す。逆側残差がない場合には正の減少を上界に流用しない。別経路では F=1−2U+p+2h の同じ中央場に対して BMO_curvature を使用する。A は補助的な空間作用の累積和で、30A≤1 かつ p+2(h−A)≤K から F+2U≤16/15+K。上の全内部補正と組み合わせると BMO_joint の十分条件になる。

### 一歩の情報が示す障害

X₀ で条件付けた M₁=f(X₁)−Tf(X₀) を試験する。正規化微分と −divπ V=f から

    −E[σ M₁]=〈f,Tf〉=:c,     E M₁²=1−‖Tf‖²≤1−c².

絶対値の符号は負のスコア定義による。BMO_score がこの Cauchy 評価を使う。0<a<1、c≥1−a なら

    S₀≥I₁≥(1−a)²/(2a−a²).

特に小さな一歩情報を仮定して終端の条件を作ることはできない。BMJ の Wilson Bochner 恒等式で p≥−16βU（各辺四面、各面四辺）、h=S₀−C、C≤βU なので BMO_obstacle により

    F+(2+18β)U ≥ 1+2(1−a)²/(2a−a²).

よって aβ→0 なら F と U をともに一様有界にする経路は不可能である。これは質量ギャップの否定ではない。特に BMO_joint の J を全列で固定する使い方はこの条件下では除外される。

### 速度を増大させられる形

一様に抑えるべきものは F と U の和よりも、実際の費用に入る積である。R₀=√U、H=‖Hess g‖∞、L=‖dg‖∞。固定定数 J,C に対し

    30A≤1,  p+2(h−A)−2U+16/15≤J²,
    H U+L√U≤C d

なら F≤J²。BMO_scaled はここで導いた F の上界だけを BMO_uniform に渡す。補助不等式 F+2·0≤J² は実速度 U の消失を仮定しない。BMJ の加速度、速度評価を用いて T_abs≤C[16(1+J)+45/4]。この評価は U の上限を固定しない。F≤J² の下では (2+18β)U≥1+2(1−a)²/(2a−a²)−J²。従って β≥1 の調整列で H/d=O(aβ)、L/d=O(√(aβ)) が上の十分条件を実現するために必要。さらに BMN の途中試験と組み合わせると t は少なくとも 1/(a²β) のオーダー。ただしこれらは個々の十分条件を採用した経路への必要条件であり、全ての証明への制約ではない。

### 一様な一段収縮率だけを使う推定の限界（紙上）

有限箱の T は連続対称密度により L²(π) 上コンパクト。規格化された中心化 f に 〈f,Tf〉≥1−a>0 があるため、平均零部分の最大固有値 λ は 1−a 以上で、非零固有値の固有関数は連続有界。共通部分 ε ν を引いた核の振幅縮小性 osc(Tφ)≤(1−ε)osc φ をこの非定数固有関数に適用すると q=1−ε≥λ≥1−a。したがって na≤τ<∞ を固定する列では

    q^(n−1) S₀ ≥ (1−a)^(n−1)(1−a)²/(2a−a²) → ∞.

ここで発散するのは採用した上界式であり、端点情報そのものではない。体積依存の粗さを改善して最良の共通部分を取っても、この形の一段反復だけでは一様達成できない。実スコア方向の収縮と、全初期分布に対する一様収縮を区別する。

### 同一の直線減衰場での十分条件（紙上での合成）

全内部の楕円解を用いず、BMN の直線減衰場そのものを左右に採用する経路もある。空間速度は α_j=1−j/n、時間リンク速度は零。中央の V から共役で運び、各側で過去への適合性を保つ。中間の振幅を掛ける前の方向 Hessian 期待値を p_j、中央の分配関数の対数 Hessian を h、A=h−Σ_{j=1}^{n−1} α_j²p_j とする。BMN_abel と BMN_envelope の上界から同じ片側の実行値に対し

    P ≤ A+βU/n+Un/(3t).

各格子幅で n を指定の物理時間窓から取り、η>0 に対して次の独立な検査を行う。

    A+βU/n ≤ 1/30−η,    t≥Un/(3η),
    p₀+2Σ α_j²p_j−2U+16/15 ≤ J²,    H U+L√U≤C d.

これらが同じ係数で成立すると I_n≤P≤1/30。最初の不等式から A≤1/30、次いで F≤J² を得る。BMO_uniform の F だけを使う形から、同一の絶対値費用は C[16(1+J)+45/4] 以下。BMO_scaled の 1/60 入力をこの別経路に要求しない。符号の異なる空間作用の二評価は独立に必要である。これらは事前に計算できる量への還元であり、実 Wilson 調整列での成立の証明ではない。

なお U が 1/(aβ) のオーダーで n が 1/a のオーダーなら、βU/n は定数オーダー、t の十分条件も 1/(a²β) のオーダーとなる。このスケールは上で得た必要条件と矛盾しない。定数の大小と符号はまだ決定していない。

## 7　四方向と極限

同じ反射 Hilbert 空間で四つの差観測のノルム二乗が m 以上、共通ベクトルからの距離二乗が r 以下なら BMN_orbit から和の二乗は 16m−24r 以上。BMO_common は一様な正の余裕、一様強圧性、二つの実数列の収束から極限での正値と比較を与える。共通反射状態そのもの、全真空直交空間での強圧性と非自明な連続極限はまだ必要である。


## 検算と残る判定

check.py はスペクトル不等式、検出の反例、二状態可逆鎖、全内部の料金上界、曲率の境界例、指数定数の有理検算を行う。実 Wilson 調整列を標本化した値は含まない。次は b の独立下界、実スコアだけに制限した段別収縮、H U/d および L√U/d の実評価と F の有界性を同じ観測で調べる。時間と体積に一様な成立は未確定。

## Lean 宣言と証拠

- [p4Q2PZ37BMO_six](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L71)
- [p4Q2PZ37BMO_support](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L85)
- [p4Q2PZ37BMO_detect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L96)
- [p4Q2PZ37BMO_decay](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L110)
- [p4Q2PZ37BMO_weight](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L124)
- [p4Q2PZ37BMO_band](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L133)
- [p4Q2PZ37BMO_low](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L152)
- [p4Q2PZ37BMO_clock](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L172)
- [p4Q2PZ37BMO_fee](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L180)
- [p4Q2PZ37BMO_constant](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L192)
- [p4Q2PZ37BMO_gradient](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L196)
- [p4Q2PZ37BMO_hessian](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L202)
- [p4Q2PZ37BMO_contract](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L208)
- [p4Q2PZ37BMO_power](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L215)
- [p4Q2PZ37BMO_bridge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L224)
- [p4Q2PZ37BMO_resolve](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L233)
- [p4Q2PZ37BMO_dual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L243)
- [p4Q2PZ37BMO_curvature](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L252)
- [p4Q2PZ37BMO_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L257)
- [p4Q2PZ37BMO_uniform](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L267)
- [p4Q2PZ37BMO_common](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L283)
- [p4Q2PZ37BMO_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L296)
- [p4Q2PZ37BMO_score](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L316)
- [p4Q2PZ37BMO_obstacle](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L324)
- [p4Q2PZ37BMO_scaled](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ebfd41dc9dffe98c2b4346382891b1601b3c3c81/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO.lean#L330)

[二つの独立実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53120884628) ・ [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8926) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53122472838)
