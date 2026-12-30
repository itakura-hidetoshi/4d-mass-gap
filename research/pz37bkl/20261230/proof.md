# PZ37BKL　Wilson 条件付き鎖、帯の幅と SU(2) 同時反射

親は BKK R2。末尾に Lean 宣言へのリンクと実行記録をまとめた。以下で「紙上」と記した箇所は、この版で形式認証した範囲に含めない。

## 1　幾何と条件付き分布

N>0、W≥1 とする。D は n e₃+r e₂（0≤n<2N、0≤r<W）を始点とする方向1の辺全体。move、grid、mem、strip が 2NW 本の相異なる辺、基点から各辺への共有面経路、従来の N 個の対象面への接触を与える。W=1 で BKK の帯に一致する。W>1 では各対象面の方向1の両辺が帯に入るが、どちらも高さ 2i にある。

cut は高さ n と n+1 を結ぶ異なる W 枚の (1,3) 面を構成する。horizon は任意の同一面上の高さ差が高々1であることを与える。weight と factor で切断因子の大きさと指数の分解を扱う。

紙上の分類と分解。帯の辺は方向1だけなので、二本を含む面ではそれらは対辺である。両者の始点の差はもう一つの座標方向の単位ベクトルの正負。高さが違えばその方向は3であり、低い方の始点が面の基点になる。沿って r は等しい。逆に内点切断の各 r に一枚ある。残りの面は一層だけに依存するか定数である。従って外側固定時、各層 G^W の積 Haar に関する密度は、一層因子の積と隣接層因子の積に比例する。全因子が連続かつ正なので、右端から積分して得る正の関数を使い、次層因子と右側積分と隣接因子の積を正規化すれば一階の非一様 Markov 核が得られる。無限体積で使うのは有限帯更新に対する不変性だけである。

## 2　切断による収縮

t=W|β|、q=(exp(2t)−1)/(exp(2t)+1)。各切断で相互作用を一本の因子 w として取り除き、左右の積確率 ν を作る。exp(−t)≤w≤exp(t)。ここで左と右それぞれの関数 f,g を傾斜後の確率 wν/Z に関し中心化し、分散を1にする。零分散は別に自明。ν での平均は零でなくてよい。独立性から Varν(f+g)=Varν(f−g)=V。

compare は平均まわりの二乗誤差の最小性を用い、非正規化分散の上下界を与える。最小性は任意の中心 c での誤差が最小値に全質量と中心差の二乗の積を足したものになることから従う。ρ を傾斜後の相関とすると、D₀=2Z、R₀=2Zρ に対して

    exp(−t)V ≤ D₀±R₀ ≤ exp(t)V.

correlation は二式から |ρ|≤q を導く。rate は 0≤q<1、chain は射影内積の等式と切断収縮からの反復。紙上では単一層上の中心化した関数を次の層で条件付き期待値に移し、両者の内積が移した関数の二乗ノルムに等しいことを使う。Markov 性により反復は離れた層への射影になる。逆向きにも同じ証明が通る。

## 3　幅1の障害と幅の必要条件

Xᵢ を規格化 Wilson 一面観測とし、E Xᵢ²≤1 とする。外側条件付き平均を引いた Yᵢ は、外側を固定すれば高さ 2i のみの関数。紙上で、条件付き標準偏差を σᵢ とすると条件付き共分散の絶対値は q^(2|i−j|)σᵢσⱼ 以下。外側で平均し、Cauchy–Schwarz と Eσᵢ²≤1 を使うと Gram 上界になる。ここまでの積分分解から Gram 入力への接合は未形式化。

Lean の row と sum は両側幾何級数を用いて、この Gram 上界から

    ‖Σ Yᵢ‖₂² ≤ N cosh(2t)

を示す。obstruction では全和から残差和を引いた量が T 不変であることを入力する。これは外側を固定する変換で条件付き平均を使えば成立する。F=ΣXᵢ/N、g=E[F∘T]−EF、R=Wilson 密度比≤K と置く。BKK_residual と BKK_drift により

    g² N² ≤ (K−1) N cosh(2t).
    4dK≤g なら 64d²N≤cosh(2t)、従って log(64d²N)≤2W|β|.

最後は K−1≤K²/4 と width を使った。幅1かつ cosh(2|β|)=o(N) の列では固定 d>0 が不可能。固定非零 β では対数オーダー以上の幅が必要になる。β=0 なら全域で R=1 となり、幅を問わず g=0。幅条件を満たすことだけでは利得は出ない。これらは一対合と全域密度比を用いる経路の障害であり、帯の外に由来する相関は排除しない。

## 4　Haar 保存と一次変分

基準配置 U を固定する。各辺 e の六ステープル v は BGL_chart に従う。BHA_axis により Pot(v,x)=rχ(xu)。BKK_perp で χ(w)=χ(Uₑuw)=0 を満たす w を取り、BKI_axis で c²+s²=1 に対し χ(qz)=cχ(z)+sχ(zw) を満たす q を作る。turn は BKK_square と巡回性を用い

    χ(q²xv)=(1−2s²)χ(xv)+2csχ(xvw)

を証明する。local では一次項が和で消える。simultaneous は全辺で同時に選んだ bₑ=qₑUₑ を固定し、入力 V に対し D 内で Vₑ↦bₑVₑ⁻¹bₑ とする。BKJ_block により積 Haar を保存する連続対合。V=U で qₑ²Uₑ に移り、他の辺を U に据えた一辺ポテンシャルが厳密に (1−2s²) 倍になる。各入力 V で b を選び直す写像の保存性は主張しない。

## 5　共有面の交差項

reverse は χ の逆元対称性と巡回性によって逆向きの辺を展開する。面値を f(x,y)=χ(xBy⁻¹D′)、X=q²x、Y=r²y とする。cross は

    |f(X,Y)−f(X,y)−f(x,Y)+f(x,y)| ≤ 8s²

を与える。二重差は 4s²(s²f−sc(h+k)+c²l) と展開され、四個のトレースの絶対値は各1以下、2|sc|≤1。二辺の軸の一致や独立性は不要。

紙上の全作用評価。帯では各面に高々二つの可動辺がある。一辺だけ動かした作用差の和に共有面ごとの二重差を一回ずつ加える包除式が厳密に成り立つ。一辺あたり 2s²×6、共有面は 6|D|/2 以下。従って基準点でのトレース総和の差は絶対値で 36|D|s² 以下、対数密度比は 36|β||D|s² 以下。s=0 の値からの差商は零に収束する。全域上界 K をこの基準点の評価で置換することはできない。恒等写像や完全な作用保存の反射では利得が零になる。

## 6　六ステープル応答とエネルギー・エントロピー競合

M は各 Xᵢ の基点辺を Wilson 一辺更新した平均の算術平均。BKJ の六ステープルによる条件付き平均の構成を使う。a=−log R、m=M∘T−M と置く。alignment では am≥0、a≤B、B≥0 なら

    (1−exp(−a))m ≥ exp(−B)am.

符号が逆の点を捨てる場合は損失を計上する。gain は BKK_pair の対称化、BKK_response の 1/N 評価、BKK_entropy と BKK_gain を同じ T に適用する。P=(1−R)m、正の重み wᵢ の和が1、Σwᵢ(costᵢ+log wᵢ)≤L、E Hᵢ≥exp(−costᵢ)、ΣHᵢ≤JP+B₀、E B₀≤bad があれば

    g/K ≥ ((exp(−L)−bad)/(2J)−err)/K,    err²≥(K−1)/N, err≥0, EF=0.

Lean では右辺が 4d 以上となる余裕条件を使う。実際の費用と重複評価を未知の g から定義しないことが要点である。

### 対合に先立つ質量条件からの別構成（紙上）

有限帯の条件付き Haar λ と条件付き Wilson 確率 π、作用 A=−log(dπ/dλ) を用いる。外側ごとに有限個の対 (Cᵢ,Dᵢ) を選び、全領域を互いに素とする。任意の x∈Cᵢ,y∈Dᵢ に対し

    0<α≤A(y)−A(x)≤B,    M(y)−M(x)≥δ>0.

各対で λ 質量の小さい側を全部、大きい側を同じ λ 質量だけ選び、等測度で交換し、残りを固定する。有限帯の積 Haar は非原子的。具体的には標準 Borel 座標で [0,1] に単射で符号化し、制限 Haar の累積分布で等長区間に移し、同じ順位を交換する。逆分位関数との往復が一致しない零集合を両側で除き固定する。外側依存の Borel 集合でも累積分布はパラメータ可測、逆分位は有理点での下限で作れる。この構成は可測対合であり、連続性を要する GoodV は未証明。

選ばれた Cᵢ 部分の π 質量は min(πCᵢ,πDᵢ) 以上。Cᵢ が小さい側なら全体を選び、Dᵢ が小さい側なら交換元の密度が交換先以上だからである。各対での正味の M 利得は (1−exp(−α))δ 倍のその質量以上。従って Q=E外 Σmin(πCᵢ,πDᵢ)、K=exp B とすると

    g/K ≥ exp(−B)[(1−exp(−α))δ Q − √((exp B−1)/N)].

実際、可測な交換に対しては条件付き変数変換で密度比を計算し、BKK_response の元になる F−M の L² 上界と Cauchy–Schwarz を直接用いる。外側は固定される。E外 min(πCᵢ,πDᵢ)≥exp(−costᵢ) なら重み付き相加相乗平均で Q≥exp(−L)。これは T の選択前に測れる量で、利得や目的の相関下界を仮定しない。ただしこれらの質量が実調整列で残ることの独立証明、および前節の連続反射と同一写像での実現は残る。幅1で上記障害が働く場合、α,δ の正下界と B,L の有限上界を同時に保てない。

## 7　スペクトルへの接続と残課題

joint は BKK の幅1の入力を StripL N width に広げる。BGX_change で同じ密度比に移し BKJ_joint を使う。規格化、Gram 表示、利得、短時間と尾部の評価、稠密部分空間上の一様散逸を仮定したとき、規格化相関総和と有限帯重みの下界、物理スケールでの対数減衰率の上下界が得られる。実調整列での条件付き Gram 評価の形式的接合、事象質量、全域費用、尾部・真空直交空間の強圧性は今後の課題。連続極限の構成と非自明性・正の物理質量ギャップの同時実証は未完了。

## 認証と参照先

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8738) ｜ [Sandbox・独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52662169705) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52663794114) ｜ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52664615820)

- [p4Q2PZ37BKL_move](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L236)
- [p4Q2PZ37BKL_grid](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L241)
- [p4Q2PZ37BKL_mem](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L251)
- [p4Q2PZ37BKL_strip](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L256)
- [p4Q2PZ37BKL_cut](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L289)
- [p4Q2PZ37BKL_horizon](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L299)
- [p4Q2PZ37BKL_weight](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L305)
- [p4Q2PZ37BKL_factor](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L317)
- [p4Q2PZ37BKL_compare](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L322)
- [p4Q2PZ37BKL_rate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L342)
- [p4Q2PZ37BKL_correlation](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L348)
- [p4Q2PZ37BKL_chain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L363)
- [p4Q2PZ37BKL_row](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L379)
- [p4Q2PZ37BKL_sum](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L405)
- [p4Q2PZ37BKL_obstruction](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L418)
- [p4Q2PZ37BKL_width](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L438)
- [p4Q2PZ37BKL_turn](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L445)
- [p4Q2PZ37BKL_local](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L456)
- [p4Q2PZ37BKL_simultaneous](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L466)
- [p4Q2PZ37BKL_reverse](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L483)
- [p4Q2PZ37BKL_cross](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L493)
- [p4Q2PZ37BKL_alignment](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L527)
- [p4Q2PZ37BKL_gain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L546)
- [p4Q2PZ37BKL_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b32f5d5b794d692638af99bf3588d23e5cc64599/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL.lean#L574)
