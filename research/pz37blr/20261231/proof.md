# PZ37BLR　有限時間の試験と一つの時間面における交換

BLQ R1（901c8fab80617f868b038c05f0ca92e79cb4a744）からの差分。宣言名は接頭辞 p4Q2PZ37BLR_ を省く。以下で実調整列に必要な仮定、Lean 宣言、紙上の実現を分ける。BLQ でのゲージ共変交換場と一辺の条件付き評価を使う。

## 1　実 SU(2) 一辺の補助応答

基準は四次元の有限 Wilson 配置で一辺が一面に重複しない場合。残りを固定して BLO_radial による右移動後、角測度は exp(t cos θ) sin²θ dθ を規格化したもの。t≥0, z=cos θ, Y=t(1−z²), D=Y−3z とする。angles は sin^{2j+3}θ exp(t cos θ) の端点差を全自然数 j について直接積分する。規格化して t^j を掛けると

    E Y^{j+1}=(2j+3) E[zY^j] ≤ (2j+3) E Y^j.

t=0 で割り算はない。fourth はこの数値漸化式と |D|⁴≤8(Y⁴+81) から四次上界 8208 を得る。BLQ 紙上の球面部分積分で ED²=1+5Ez²≥1。minor は |x|(|x|−91)²(|x|+182)≥0 から 3·91²x²≤2·91³|x|+x⁴ を示す。score は SU(2) 上の可積分性と上記二つのモーメント評価から E|D|≥1/91 を与える。前回の 1/√8208 より僅かに弱い有理下界を用いた。角分布への測度移送、ED² の導出と実配置の核までの一括接続は紙上。

## 2　レゾルベントを時間面上に置く

有限空間断面、両側無限時間の定常可逆 Markov 表示を想定し、時間面分布 π、自己共役正縮小 T、物理単位を選んだ格子幅 a>0 とする。有限周期のトレースには自動で適用しない。時間面内の Wilson 閉路を物理半径固定で平滑化し、中心化、L²(π) 規格化した f を取る。r=1/(1+a), B=(I−T)/a と置く。series と resolvent は完備空間で ‖T‖≤1 から作用素級数の左右逆と一意解を示す。

    u=(1−r) Σ_{j≥0} r^j T^j f,    f=u+Bu.

経路上の片側平均 F=(1−r)Σ r^j f(Xⱼ) に対し M=u(X₀)=E[F|X₀]。条件付き期待値は経路上の同一視ではない。過去と未来の X₀ 条件付き独立性および可逆性から、正時間の任意の試験 G に対し E[(ΘG)(F−M)]=0。OS 空間の同じベクトルを与える。reflect は固定面上の M の反射二次式の非負性を示す。一般の OS 同値はここでの紙上証明。時間反射は面を固定する型を用い、辺反射には別の同定が必要。平滑化を施すのは f で、時間平均と交換微分の双方で使う関数は M。F と M の微分が等しいとは仮定しない。

## 3　t,h の有限列からの独立構成

    t=f/2,    h=a Σ_{j=0}^{n−1} T^j f.

この式には相関差、逆移送作用素、未知の窓質量は入らない。trial, telescope, size, energy で次が得られる。

* ⟨f,(I−T)f⟩≤a なら 2⟨t,f⟩−‖t‖²−⟨t,Bt⟩≥1/2。
* f−Bh=Tⁿf, ‖h‖≤na。したがって ‖Tⁿf‖≤1/4 なら ‖Bh‖≤5/4、5kna≤1 なら k⟨h,Bh⟩≤1/4。
* construct が BLQ_filtered を適用する。0<L≤qa,16qa≤k のとき q⟨u,(I−T)u⟩−2q²‖(I−T)u‖²≥kL/8。q は移送ステップで使うとき整数。

上の二つの物理入力は一段の二乗差 E(f(X₁)−f(X₀))²≤2a と C_f(2n)≤1/16 に対応する。後者は一つの観測に対する上界であり、全空間のスペクトルギャップを前提にしてはならない。独立な代替は a Σ_{j=0}^{n} C_f(2j)≤J と (n+1)a≥16J の組である。相関列の単調性から最終項が 1/16 以下になる。格子幅によらない J も別途必要である。一般に n=O(1/a) と固定正の L が両立しなければ一様下界にはならない。

規格化 u の有限スペクトル窓では BLQ と同じく差は k²L²/1024 以上、未規格化で k²L²/4096 以上。λ=1−a² の一点では短時間条件が成立しても固定物理時間の末尾は 1 に近づく。λ=0 では末尾が消えても一段条件が破れる。したがって下界の無条件化ではない。

## 4　空間 Wilson 流の局所方程式

単位四元数 yᵢ と同じ端点の空間迂回路四本の和を Cᵢ(y) とする。単位球上の方程式は yᵢ′=Cᵢ−⟨Cᵢ,yᵢ⟩yᵢ。local は有限座標の C¹ 写像 C に対し Picard–Lindelöf からこの方程式の局所解を与える。tangent は接線条件を示す。実際の迂回路は四元数積と共役の多項式延長であり、単位球上で逆元と共役が一致する。ノルムのずれ eᵢ=‖yᵢ‖²−1 は eᵢ′=−2⟨Cᵢ,yᵢ⟩eᵢ、よって初期値ゼロなら消える。有限積のコンパクト性から大域継続。具体的な辺入射、四元数と行列表現の同定および大域定理への一括合成は未形式化。

## 5–6　共通の外部条件で試験残差と応答を同時に扱う（紙上）

両端 −n,+n を含む外部 σ 代数 ℰ を固定し、変動域をその間の有限自由辺ブロックとする。外部固定はまず水平場 U に課す。後述の補助辺 e については別に許容条件を確認する。観測と予測にはゲージ不変な時間面状態を使う。次の条件が二つの役割を持つ。

    R=E[f(X₀)|ℰ],     ‖R‖₂≤1/4.

第一に X_{−n} が ℰ 可測なら塔則と縮小性で ‖Tⁿf‖₂≤‖R‖₂。第二に各境界値の下で条件付き Wilson 密度 ν はコンパクト連結積群上で滑らかで正。条件付き平均ゼロの f−R に対して

    −div_ν grad ψ=f−R,   Eν ψ=0,    U=grad ψ

を解く。各固定有限格子では重み付き楕円作用素の核は定数で、直交補で解が存在し、楕円正則性と正規化した逆の境界パラメータ依存性により滑らかに選べる。ブロック外では U の成分をゼロとする。ゲージ不変な密度・観測と双不変計量から解の一意性で共変。ここでは格子間で一様な逆作用素ノルムを主張しない。必要なのは f−R に対する解だけである。

加重発散 dU=−f+R だから ‖dU‖₂≤1（直交射影）。BLQ_trial と resolve で ⟨u,f⟩≥1/2, ‖u‖≤1。部分積分と speed から

    p=E|UM| ≥ E UM = ⟨u,f−R⟩ ≥ 1/4.

同時に ‖M−E[M|ℰ]‖₂≥1/4 が Cauchy–Schwarz で従う。従って M が外部観測で吸収されるとこの条件は成立しない。外部を増やすごとに R を再評価する。片側の末尾上界だけで両側の R を制御したことにはならない。

費用について C≥‖M‖∞（例えば ‖f‖∞）、A≥E|U²M| と置く。v=‖UM‖₂ とすると、UM と M の積を部分積分して

    v²≤C(A+‖dU‖₂ v)≤C(A+5v/4),   v≤2C+A.
    K=16 E|U²M|+9 E|dU·UM| ≤ 16A+(45/4)(2C+A).

後半は cost。‖dU‖₂≤1 を使えば係数 45/4 は 9 にできる。これで混合項の一様制御を独立な仮定から外した。ただし Poisson 解の存在だけから A の一様性は得られない。例えば積計量で
    A ≤ ‖Hess M‖∞ E‖U‖² + ‖grad M‖∞ ‖∇U‖₂ ‖U‖₂.
これは検証すべき幾何学的入力の一組であり、実列での成立は未確認。閉路が有界でも規格化前の分散が潰れれば C は発散し得る。

### 補助辺と外部固定の両立

水平ブロックから離れた補助辺 e を用い、U の係数が条件付き密度に現れる境界層にしか依存しないことを使う。e はその境界層および作用面の隣接域の外に置く。外部の全生リンクを固定する場合、このままでは e を動かせない。そこで実際の保護対象を、ブロックと e 以外のリンクで生成される σ 代数に限定できる場合を考える。e とブロックは残りを条件とすると独立なので e を含めても除いても R は同じで、両端の時間面は保持できる。e の固定が必須ならこの配置には適用しない。

BLQ の二つの滑らかな切断場 Vᵢ と Xᵢ=dVᵢ U−dU Vᵢ−[U,Vᵢ] を取る。正の滑らかな有限格子密度、または無限経路の固定外部での有限自由辺の条件付き密度を使う。有限積群上の完備性と BLQ_weak の部分積分、滑らかな試験を流れと合成した関数の微分交換があれば stationary により積分は時間に依存しない。滑らかな試験の稠密性から測度保存。外部を積分して元の測度へ戻す。Lean での stationary は微分交換と弱式を入力にする。

    S₁+S₂≥p/91≥1/364,    Dᵢ≤K.

select, ratio により少なくとも一つの許容候補で Sᵢ≥1/728, Sᵢ²/(2Dᵢ)≥1/(1059968 K)。Dᵢ>0 は正応答と完備軌道上の有界性から従う。BLQ の定数を有理化した。ここで Sᵢ=E|XᵢM|, Dᵢ=E|Xᵢ²M|。特定の別の規約への移送には一致確認が必要。

## 7　共通試験の限界

必要な入力は同一の f に対する一段上界と両側の R、同じ M に対する C,A、および許容される補助辺。前二者を独立に評価する候補は実有限スラブでの条件付き分散 E Var(f|ℰ)≥15/16 と E(f(X₁)−f(X₀))²≤2a。前者は R の条件の言い換えで、独立証明として数えない。時間反射に適合するこの構成から斜め反射は従わない。ベクトル一つの正の差だけでは真空直交空間全体の強圧性にもならない。共通反射状態、形式核での一様評価および非自明な連続極限は未解決。

## 8　Poisson 逆を使わない有限試験の設計（紙上）

閉路を選んでから調整列の各格子で候補場を固定する。例えば自由辺上の平滑化閉路の勾配を取り、異なる表現次数、中心時間からの時間シフト、平滑化時間、自由辺の部分集合で候補 Uᵢ を増やす。時間面外の e とその隣接域から離し、保護対象を動かさない。切断は事前に指定した辺に関するもので、ゲージ作用に対して共変。Sᵢ=−div_μ Uᵢ、Gᵢⱼ=E Sᵢ Sⱼ、bᵢ=E Uᵢ f とする。部分積分で bᵢ=E f Sᵢ。各 Sᵢ は ℰ に条件付けて平均ゼロ。G の核方向は b と直交する。

    U=Σ cᵢ Uᵢ,    η=2 cᵀ b−cᵀG c,    ‖f+div U‖²=1−η.

η≥15/16 の有限証人が一つあれば、条件付き期待値の縮小性から ‖R‖≤1/4。さらに speed も同じ U で適用できる。G の像内の最適値は bᵀ G⁺ b であり、費用を抑えるため η の閾値を満たす他の c を採用してもよい。この判定は長時間相関差を使わず、必要な期待値は選んだ有限ブロック内で測れる。有限族が十分な識別能力を持つことは未証明。全候補が f の変化に直交すれば η≤0 で失敗する。

### 一段核からの費用上界

時間面の Markov 核が固定基準測度に関する滑らかな正の密度 P(x,y) を持ち、f は滑らかかつ |f|≤C とする。x=X₀ を入れた経路関数として微分し、y は積分変数として固定する。U による係数微分も U² に含める。M=(1−r)f+r TM なので、各格子のコンパクト性と微分交換から

    E |U² M| ≤ (1−r) E |U² f| + r C E ∫ |U² P(X₀,y)| dy.

右辺に未知の M の微分はない。G と同じ c を使い、Fᵢⱼ=E|Uᵢ Uⱼ f|、Jᵢⱼ=E∫|Uᵢ Uⱼ P(X₀,y)|dy とすれば、
    
    A ≤ Σᵢⱼ |cᵢ cⱼ| [(1−r)Fᵢⱼ + r C Jᵢⱼ].

P の正規化因子や基底状態因子が x に依存する場合もすべて微分する。未規格化の Wilson 重みをこの P と置き換えない。混合項の相殺が重要なら絶対値を和の外に置いた先の評価を使う。一段核が鋭く集中すると J は発散し得る。この場合、任意の m≥1 で恒等式 M=(1−r)Σ_{j<m} r^j T^j f+r^m T^m M を使い、初期有限和の費用と m 段核の費用を分ける。全格子で η と費用を同じ c で両立することが実データ側の残る課題である。

### 検算

check.py は可逆二状態鎖の条件付き両端予測を格子幅 1/m、m=1,…,256 で有理数検算する。λ=1−1/m, n=2m、条件付き予測の二乗ノルムは 2λ^{2n}/(1+λ^{2n})。別に実数角積分を中点則で 8 条件検算する。いずれも Wilson 調整列の観測データではない。

## 認証済み宣言

- [p4Q2PZ37BLR_series](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L293)
- [p4Q2PZ37BLR_resolvent](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L304)
- [p4Q2PZ37BLR_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L317)
- [p4Q2PZ37BLR_telescope](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L326)
- [p4Q2PZ37BLR_size](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L336)
- [p4Q2PZ37BLR_energy](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L347)
- [p4Q2PZ37BLR_construct](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L359)
- [p4Q2PZ37BLR_angles](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L379)
- [p4Q2PZ37BLR_fourth](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L399)
- [p4Q2PZ37BLR_minor](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L409)
- [p4Q2PZ37BLR_score](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L416)
- [p4Q2PZ37BLR_speed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L427)
- [p4Q2PZ37BLR_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L434)
- [p4Q2PZ37BLR_select](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L444)
- [p4Q2PZ37BLR_ratio](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L450)
- [p4Q2PZ37BLR_stationary](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L458)
- [p4Q2PZ37BLR_reflect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L468)
- [p4Q2PZ37BLR_local](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L477)
- [p4Q2PZ37BLR_tangent](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/d6953a0fca30639a8e46a4cf80e98105ad5022e1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR.lean#L492)
