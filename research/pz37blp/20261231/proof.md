# PZ37BLP　SU(2) 平均、短時間の試験と内部交換場

BLO R2 の正本 db5f7b0f8c3a1746e513a78a18810125146ad2b7 に追加した。下記で Lean の範囲は宣言名を明示する。その他は紙上の構成または今後必要な評価である。

## 1　中心重みと角度

有限次元非零複素空間上で連続な表現 R、連続な共役不変重み w を取る。A=∫w(h)R(h)dh とする。Haar の左右不変性で h↦ghg⁻¹ と置換し、A R(g)=R(g) A を得る。複素固有値 c を一つ取り、その固有空間は非零かつ不変なので既約性から全空間になる。BLP_schur, average はこの流れを実 SU(2) と正規化 Haar で扱う。指数重みは複素数に埋め込んで使う。得られる c は非規格化積分で、Gibbs 平均には分配関数で割る。

紙上では半トレース χ が共役不変なので w=exp(tχ) に適用できる。次数 n の既約指標を uₙ とすると c=(∫w uₙ)/(n+1)。単位四元数の球面測度で極角の周辺密度は (2/π)sin²θ。BLP_angle は sin³θ exp(t cos θ) を微分して 0 から π まで積分し、
    
    ∫(3 cos θ − t(1−cos²θ)) sin²θ exp(t cos θ) dθ = 0

を直接証明する。t=0 でも割り算は不要。これを角分布で規格化すると 3 Eχ=t(1−Eχ²)。Haar とこの角分布の同定、指標漸化式と行列表現の同定、条件付き核からの全工程の合成は未形式化。

## 2　同一係数による Gram 最適化

BLO_gram の同時刻中心化 Gram G と同じ族 fᵢ で Dᵢⱼ=⟨fᵢ,(1−T)fⱼ⟩, Eᵢⱼ=⟨(1−T)fᵢ,(1−T)fⱼ⟩ を作る。自己共役の正縮小 T を仮定する。H=qD−2q²E と置く。G の核は線形結合が零となる方向なので D,E の核に含まれる。有限次元で核の直交補に制限し、最大値は G^(-1/2) H G^(-1/2) の最大固有値。D と E に別々の最適係数は使わない。

二表現の閾値判定では H−δG の対角を A,C、非対角を B とする。A<0 かつ AC<B² なら v=(−B,A) に対し vᵀ(H−δG)v=A(AC−B²)>0（BLP_mix）。例えば G=I, q=1, D の対角は 1/2、非対角は −1/4、E=D²。H の対角は −1/8 でも和方向の値は 1/8。単一観測だけの棄却では不足する具体例である。BLP_best は v=(x,1) における rG−H の二次式が判別式ゼロで正の最高次係数を持ち、接点で最大比 r を達成することを示す。残る方向 (1,0) も最高次係数の符号で処理できる。一般次元の固有値計算と Wilson 列への適用は紙上。

## 3　ODE

各時間面の有限空間格子で Vₑ'=P(Cₑ Vₑ†)Vₑ とする。Cₑ は四本の空間迂回路の積の和、P は反エルミート無跡射影。行列積と共役転置から滑らかで、反エルミート性と無跡性から Vₑ†Vₑ と行列式を保つ。有限積 SU(2) は境界のないコンパクト多様体。各点の近傍で共通の局所存在時間を取り、有限部分被覆からその最小値を得る。BLP_global は C¹ ベクトル場とこの一様局所存在を入力として全実時間解の存在・一意性を示す。固定格子ごとに一様ならよく格子間の共通局所時間は不要。具体的な場の多様体上の構成と局所存在時間の抽出は未形式化。

## 4　短時間から正の余裕を作る条件

‖f‖=1, A=1−T とし、d=⟨f,Af⟩, b=‖Af‖²。任意の試験 h について ⟨f−h,A(f−h)⟩≥0 から d≥2⟨f,Ah⟩−⟨h,Ah⟩（BLP_witness の数値入力）。例えば h が A の像でない固定試験でもよい。近似 u について ‖Af−u‖,‖u‖≤k a なら b≤4k²a²（BLP_residual）。ここで k は格子によらない必要がある。

    d ≥ c a,  b ≤ K a²,  0 < L ≤ qa,  4Kqa ≤ c
    ⇒ qd−2q²b ≥ cL/2.

BLP_margin と BLO_gap を利用した BLP_contrast から有限スペクトル表示なら Cq−C2q≥c²L²/64。これは短時間の試験を長時間差へ送る一方向の評価である。q を固定すると L が消える。N/4 が指定されているときには時間幅を勝手に変更しない。λ=0 に質量 a、λ=1 に残りを置くと d=b=a で一次だけでは破綻する。λ=1−a² の一点なら b は十分小さいが d/a→0。さらに正の差があっても、λ=1−1/(4q) と 0 に等分した場合は二次の汚染で余裕が負になり得る。実調整列からの独立な短時間評価は未証明。

## 5　補助円周を使わずに元の有限格子へ戻す方法（紙上）

BLO の円周構成で ∂θ(−sin θ d)=−cos θ d（BLP_divergence）。円周を一点に固定するだけでは一般に測度保存は失われる。ここでは格子上の余分なゲージ自由度を一つ使う。

異なる端点 v→w の辺 e を一つ選ぶ。h=Uₑ とし、v だけに h⁻¹ を作用させた配置を Y として Yₑ=1。逆は Y に v で h を作用させる。h を固定すると他辺の変換は左右の Haar 移動であり、Wilson 作用は不変。従って測度は Y 上の正の密度 ν と h 上の正規化 Haar の積になる。ゲージ不変な M と外部観測は Y のみの関数。観測自体を代表元と同一視せず、変換と逆を保持する。

h∈SU(2)≃S³ の実部を z とする。単位球面上の勾配は e₀−zh、発散は −3z（接ベクトル方向の共変微分は −z 倍）。Y 上で外部変数を固定する滑らかな V を選び d=div_ν V とする。積空間に
    
    X = z V + (d/3) grad z

を置くと加重発散は zd−dz=0。コンパクト性と流れに沿う体積要素の微分公式から積測度保存。逆変換で元の有限格子上の Wilson 測度保存流を得る（BLP_transport が測度保存の合成を担当）。z の符号を反転する球面反射で時間反転も実現する。外部関数を差し引いても変位は同一（BLP_external）。外部が生のリンクを指定するなら v に接続する辺の変換を許すかを個別に確認する。特定の v を選ぶため全ゲージ群に関して流れ自体が共変とは限らない。許容交換がそれを要求する場合にはこの構成だけでは足りない。

## 6　応答確率と費用

    XM=z VM,   X²M=z²V²M + (1−z²)d VM/3.

球面対称性で E z²=1/4、角積分で E|z|=4/(3π)。S=E|XM|, D=E|X²M| とする。従って S=4 E|VM|/(3π)、D≤(E|V²M|+E|d VM|)/4。これは BLO の補助円周系とは定数が異なる。

予測変数を固定した自由方向の勾配を G、U=‖G‖² とし V=G/(ε+U)。自由方向は滑らかな固定積因子とする。U≥ε で VM≥1/2。BLP_response は有限分布について E U≥m>0, E U²≤b なら P(U≥m/2)≥m²/(4b) を証明。一般分布でも同じ点別二次式を積分できる。ε=m/2 として p=P(U≥ε)、費用和≤K, D>0 の場合

    S²/(2D) ≥ 8p²/(9π²K) ≥ m⁴/(18π²b²K).

BLP_budget は係数を吸収した p′≤πS, 2D≤K′ からの比較。p′=2p/3, K′=K/2 として使う。費用の十分条件も明示できる。W=div_ν G, J=Hess M(G,G) とすれば GU=2J,
    
    V²M=2εJ/(ε+U)³,   d=W/(ε+U)−2J/(ε+U)².
    |V²M|+|d VM| ≤ |W|/ε + 2|J|/ε².

従って E|W|, E|J| の上界で K を制御可能。W は通常の発散と作用の微分の差なので、各項別の絶対値評価では体積依存を失い得る。外部観測が M を決めれば VM は恒等的に零であり一様な p は不可能。実列における m,b,K の一様評価と元の S,D の規約への完全な照合は未解決。

## 7　反射と極限

BLP_limit は Gₙ→g>0, Hₙ→h と同一の δ>0 で δ²Gₙ/16≤Hₙ から h>0 を導く。H が相関差なら正スペクトル表示で Cq≥H、従って長時間の非消失も従う。全試験ベクトルへの一様正下界は別問題。時間反射を保つ空間流は斜め反射を一般には保たない。共通の未平滑化測度の部分列を使い、両反射の元の正値不等式をそれぞれ固定円筒関数について極限へ渡す条件と、平滑化観測を同じ状態で近似できる条件が必要。真空直交空間の強圧性には稠密な形式核上で共通の定数と閉性を要する。連続極限と正の物理質量の同時実証を主張しない。

## 8　可観測な試験による応答の別評価（紙上）

元の格子内の上記 S³ 構成に V=G のまま入れると、VM=U、V²M=2J、d=W。したがって

    S=4 E U/(3π),    4D≤2 E|J|+√(E W² E U²).

積因子の単位計量を固定する。予測変数を保存する滑らかな試験場 F について E⟨F,G⟩=−E[M div_ν F]。Cauchy–Schwarz により E‖F‖²≤C, |E[M div_ν F]|≥r>0 なら E U≥r²/C である。試験場を M の未知の応答から逆算しないこと。E U²≤b なら ε=r²/(2C) において p≥r⁴/(4C²b)。V=G で上記の 4D の右辺が K₀ 以下、D>0 なら

    S²/(2D) ≥ 32 r⁴/(9π² C² K₀).

この経路は閾値化を経ず、二次変動の制御を費用評価にだけ使う。M が外部だけで決まれば試験の相関はゼロである。実配置での候補は外部を変えない方向の固定された小閉路の勾配で、r の非消失は物理尺度の流れを跨ぐ新しい評価となる。交換クラスと係数規約を固定してから適用する。

## 認証済み宣言

- [p4Q2PZ37BLP_schur](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L292)
- [p4Q2PZ37BLP_average](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L305)
- [p4Q2PZ37BLP_angle](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L334)
- [p4Q2PZ37BLP_mix](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L354)
- [p4Q2PZ37BLP_best](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L358)
- [p4Q2PZ37BLP_global](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L371)
- [p4Q2PZ37BLP_witness](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L384)
- [p4Q2PZ37BLP_residual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L388)
- [p4Q2PZ37BLP_margin](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L396)
- [p4Q2PZ37BLP_contrast](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L406)
- [p4Q2PZ37BLP_transport](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L415)
- [p4Q2PZ37BLP_external](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L424)
- [p4Q2PZ37BLP_divergence](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L430)
- [p4Q2PZ37BLP_response](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L437)
- [p4Q2PZ37BLP_budget](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L460)
- [p4Q2PZ37BLP_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/52f74a66fbe65c436e8ddbccce3f5986ac30fc8e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP.lean#L470)
