# PZ37BLQ　短時間の試験とゲージ共変な交換

基点は BLP R2、52f74a66fbe65c436e8ddbccce3f5986ac30fc8e。Lean 宣言は BLQ_ 以下の短名で示す。実配置への適用は紙上と明記し、特に連続極限や一様な物理質量ギャップは主張しない。

## 1　Haar と角度

haar は既証明 BHA_frame の右移動三項をそれぞれ正規化 Haar で積分し、半トレース z の二次モーメントを 1/4 と決定する。sine は漸化式の解に uₙ(cos θ)sin θ=sin((n+1)θ) を示す。端点での除算はない。紙上では SU(2) を単位四元数とし、左乗法が球面等長なので正規化面積は Haar。一点を極とする計量 dθ²+sin²θ dΩ² より周辺は (2/π)sin²θ dθ。対角形 diag(e^{iθ},e^{-iθ}) の対称冪の単項式基底の固有値は e^{i(n−2j)θ}。和は上の漸化式を満たす。角分布と対称冪のこの同定は未形式化。

## 2　多表現 Gram

共通の平滑化閉路と同じ係数について G を零時刻 Gram、D を移送損失、E を二次損失とし、qD−2q²E−δG の二次主行列の成分を A,B,C とする。A<0, AC<B² から gram は係数 (−B/A,1) の正方向を示す。これは BLP_mix の係数を二番目が 1 となるよう再規格化したもの。元の G がこの方向で正であることを確認してから使う。実 Wilson 行列の交差項の符号は未確定。

## 3　格子ごとの全時間解

uniform は局所時間を縮められる性質とコンパクト性から共通正時間を取り出す。complete は各点の近傍ごとの局所解と C¹ ベクトル場から BLP_global を通し一意な全時間曲線を与える。格子間で共通の時間幅は要求しない。有限格子の空間 Wilson 場は P(Cₑ Vₑ†)Vₑ。三辺積の和 Cₑ と反エルミート無跡射影 P は滑らかで、行列計算から接ベクトル性が従う。これを具体的な多様体構造に載せて近傍局所存在を示す箇所は紙上。拡散尺度を固定する s=τ/a² は各格子で有限である。

## 4　元の観測の二次損失上界を外す

実 Hilbert 空間で T を正の自己共役縮小、a>0, B=(1−T)/a、‖f‖=1 とする。u=(1+B)⁻¹f と置く。紙上では

    u = Σ_{j≥0} a/(1+a)^{j+1} T^j f

が作用素ノルムで収束する。これは片側時間平均。空間平滑化とは別操作で、単一時間面、有限周期箱の局所観測、または同じ交換クラスに自動で戻るとは限らない。Lean では解の等式 f=u+Bu を入力とする。

* resolve は正値性から ‖u‖≤1, ‖Bu‖≤1 を与える。従って ‖(1−T)u‖²≤a²。元の f の二次損失が O(a²) である必要はない。
* trial は試験 t について 2⟨t,f⟩−‖t‖²−⟨t,Bt⟩≥1/2 なら ⟨u,f⟩≥1/2 を与える。例えば t=f/2 で ⟨f,Bf⟩≤1 なら十分。
* probe は別の h について ‖f−Bh‖≤1/4, k⟨h,Bh⟩≤1/4, k>0 なら ⟨u,Bu⟩≥k/4 を与える。実際 ⟨u,Bh⟩≥1/4、あとは u−kh の正値性。h=B⁻¹f の存在や逆作用素の一様有界性は仮定しない。
* filtered は 0<L≤qa, 16qa≤k のとき q⟨u,(1−T)u⟩−2q²‖(1−T)u‖²≥kL/8。BLO の窓へは ‖u‖∈[1/2,1] で規格化する。有限正スペクトル表示で規格化相関差は k²L²/1024 以上、元の u の差も k²L²/4096 以上。

反例と改善例。a=1/n, B=diag(1,n), f=(√(1−1/n),1/√n)。元の二次損失は (1−1/n)/n²+1/n で O(a²) でない。n≥16 なら t=(√(1−1/n)/2,1/√n/(1+n)) は重なり (1−1/n)/2+1/(n(1+n)) で 1/2 に届かない。このままでは trial の反例。第一固有値を 1/2 に変更し B=diag(1/2,n) とすれば、t=(2√(1−1/n)/3,0), h=(2√(1−1/n),0), k=1/8 が全条件を満たす。元の二次損失の破綻と両試験の成立が同居する。逆に B=0 なら probe が成立しない。実調整列で t,h を独立に構成する課題は残る。

## 5　全ゲージ共変性の障害と代替構成

orbit は群上で全左移動に不変な係数が定数になることを示す。従って BLP の一辺 h をゲージ座標として z=χ(h) だけを水平速度の非定数係数に使う形では、水平成分が非零のときその頂点の全ゲージ変換と可換にはならない。vertical は球面発散の数値相殺、rate は BLP の球面定数付き比較である。以下は異なる方法。

正の滑らかな密度 μ 上で共変な滑らかな場 U,V と加重発散 dU,dV を取り

    X = dV U − dU V − [U,V]

とする。[U,V]f=U(Vf)−V(Uf)。bracket は発散交換式を仮定した相殺、weak は部分積分の二式だけから ∫Xf=0 を与える。有限格子の滑らかな場ではこの弱式を f∘Φₛ に適用し、コンパクト性で積分と微分を交換して Φₛ の測度保存が従う。μ 不変なゲージ作用に対し各発散も不変なので X は共変。共に外部変数を保存すれば括弧も保存する。時間反転や独自の交換クラスの追加要件は別途検証する。

## 6　実 Wilson 一辺による一様な補助応答（紙上）

有限格子で正の Wilson 密度、同一辺が一作用面に重複しないことを仮定。U が動かす辺と作用面を共有しない辺 e を選ぶ。U の係数と観測 M は e に依存せず、外部固定は U と e の両方を動かすことを許すとする。従って dU は e に依存しない。この条件は時間平均した観測について自動ではない。例えば時間リンクを使わない観測に時間方向の補助辺を選べるかを具体的に点検する必要がある。

e 以外を固定する。BHA_axis, BLO_radial の状況で、四元数 y∈S³ に関する密度は exp(A·y)/Z。A は重み付きステープル和に対応する実四元数で、両端ゲージ作用のもと y と同様に変換する。t=|A|。以下で E はこの一辺の条件付き期待値。

### 強い軸の領域

t>0 で z=(A/t)·y, V=grad z。D=dV=t(1−z²)−3z で、V D=(−2tz−3)(1−z²)。境界のない球面の部分積分から

    E D²=−E VD=1+5E z² ∈ [1,6],     E|VD|≤9.

実際 E D=0 と E(zD)=−E(1−z²) より tE(1−z²)=3Ez, tE[z(1−z²)]=4Ez²−1。Y=t(1−z²) と置いて V に関する部分積分を Y^{j−1} に適用すると E Yʲ=(2j+1)E[zY^{j−1}]。j=1,2,3,4 で E Y⁴≤945。従って E D⁴≤8(945+81)=8208、Hölder により E|D|≥1/√8208。この見積りは t の上限を用いない。

### 零軸近傍と滑らかな貼り合わせ

t≤1/4 では e と同じ向きの任意の固定迂回路の単位四元数 b を使い z=b·y とする。b はゲージ共変で U の変動域から離す。V=grad z に対し D=−3z+A·(b−zy)。補正の絶対値は t 以下。密度比は Haar に対し e^{-2t} 以上、haar より E_Haar|z|≥1/4。従って E|D|≥3e^{-1/2}/4−1/4≥1/8。|D|≤4, |VD|≤3+2t≤4。

t² の滑らかな切断 ρ を 0≤ρ≤1、t≤1/8 で 0、t≥1/4 で 1 とする。大軸側を ρV、大軸が消える場所でゼロ延長し、小軸側を (1−ρ)V とする。二場を先に足すと相殺し得るので別々の交換候補にする。切断は U と e の両方向で不変。各候補 i で [U,Vᵢ]=0, U dVᵢ=0, VᵢM=0 だから

    XᵢM=Dᵢ UM,   Xᵢ²M=Dᵢ² U²M−dU (VᵢDᵢ) UM.

Sᵢ=Eμ|XᵢM|、Dcostᵢ=Eμ|Xᵢ²M| と置く。条件付き積分と ρ+(1−ρ)=1 より
    
    S₁+S₂ ≥ Eμ|UM|/√8208,
    Dcostᵢ ≤ 16 Eμ|U²M| + 9 Eμ|dU·UM| = K.

従って Eμ|UM|≥p>0, K<∞ なら少なくとも一候補の Sᵢ²/(2Dcostᵢ) は p²/(65664 K) 以上。Dcostᵢ=0 なら正の密度と連続性から Xᵢ²M=0 が全点で成立し、完備軌道上で M は有界な一次関数だから Sᵢ=0。正応答の候補ではこの退化はない。absorb は数値比較を担う。切断後の一様定数は補助辺の寄与であり、実列で p,K を独立導出したという意味ではない。予測領域が M を決定する反例はそのまま残る。

## 7　順序を固定した極限

dense は固定試験 j の格子極限 n→∞、次いで形式ノルム近似 j→∞ へ同じ定数の不等式を移す。極限順序を交換しない。共通反射状態の構成、近似の稠密性、全方向の一様強圧性、連続極限の非自明性と物理質量は未証明。空間流と時間平均を施した観測、交換場で微分する観測、極限に送る観測の同一性の検証を要する。

## 認証済み宣言

- [p4Q2PZ37BLQ_haar](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L292)
- [p4Q2PZ37BLQ_sine](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L317)
- [p4Q2PZ37BLQ_gram](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L339)
- [p4Q2PZ37BLQ_uniform](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L351)
- [p4Q2PZ37BLQ_complete](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L372)
- [p4Q2PZ37BLQ_resolve](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L388)
- [p4Q2PZ37BLQ_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L399)
- [p4Q2PZ37BLQ_probe](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L412)
- [p4Q2PZ37BLQ_filtered](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L427)
- [p4Q2PZ37BLQ_orbit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L446)
- [p4Q2PZ37BLQ_vertical](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L452)
- [p4Q2PZ37BLQ_bracket](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L456)
- [p4Q2PZ37BLQ_weak](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L460)
- [p4Q2PZ37BLQ_rate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L467)
- [p4Q2PZ37BLQ_absorb](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L477)
- [p4Q2PZ37BLQ_dense](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/901c8fab80617f868b038c05f0ca92e79cb4a744/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ.lean#L483)
