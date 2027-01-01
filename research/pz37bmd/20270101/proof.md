# BMD　発散を部分的に補正する適合場と端点費用

[BMC](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c642a398fb59956234cac4a6e85e064c4a6e3b12/research/pz37bmc/20270101/proof.md) の有限箱、規格化、符号を使う。以下、Wilson 測度、楕円作用素とその定義域、最適化の確率過程への適用は紙上の導出。Lean の対象は末尾に区別した。

## 1　時間リンクと符号

正の滑らかな基底状態 ψ、空間作用 H、規格化 Haar、有限 β>0、周期空間箱とし、b₀=exp(−H/2)ψ はゲージ不変。単位四元数表示で時間リンクを終点のゲージ変換に吸収すると

    qₓ(dy) ∝ exp(β Σ ⟨xₑ,yₑ⟩) b₀(y) dy,
    Bₓv = −∂ᵥ log qₓ = −β Σ ⟨vₑ,yₑ−EₓYₑ⟩,   Fₓ=Bₓ*Bₓ.

ゲージ平均 P は Haar の反転不変性と積分の交換から自己随伴、左不変性から冪等。T_q は P と可換。元の一歩作用素は T_q P なので、不変な f の一歩損失は同じ。実端点スコアは q のスコアを終点のゲージ乱数を含む拡大確率空間で (X₀,Z) に条件付けたもの。二乗損失の差は条件付き残差の二乗。ゲージ軌道上の単純 Haar 平均を密度付き条件付き期待と同一視しない。球面接射影から

    Eₓ|grad_y Bₓv|² = β² Eₓ Σ (|vₑ|²−⟨vₑ,Yₑ⟩²) ≤ β² |v|².

平均零・分散1の f に対して始点 V を −divπ V=f で選ぶ。D=−div_q とする。次の実速度を −w と書くと、現段残差は Bv−Dw。次段には −w が入る。費用は速度の偶関数なので次段の二次形式は符号によらない。現段の速度は過去可測で、各残差は一段条件付き平均零、従って異なる段で直交。固定した始点の下で内部変数の発散は積分で消え、終端速度零なら残差総和の端点射影が h=−∂ᵥ log pₙ。始点自身の負の発散 f は片側残差には含めない。

## 2　各段の最小化

K₁=F。残り r+1 段、次段の費用 K=Kᵣ(y) に対して U の内積を Eₓ⟨w,K u⟩ とする。G=K⁻¹ grad は D の随伴。A=DG。b=Bₓv とし

    t=(I+A)⁻¹ b,   w*=Gt,   Kᵣ₊₁=Bₓ*(I+A)⁻¹ Bₓ.

t+Dw*=b。展開して交差項を随伴性で消すと任意の w に対し

    ‖b−Dw‖² + ‖w‖²_K
      = ⟨t,b⟩ + ‖w−w*‖²_K + ‖D(w−w*)‖².

従って二つの誤差を同時に評価できる。固定箱で F は正定値（非零 v の線形関数は全支持上で非定数）。K が滑らかで正定値ならコンパクト性からその箱で一様楕円的。弱形式 ⟨t,s⟩+⟨Gt,Gs⟩_K は H¹ 上強圧的。正則性とパラメータ微分により次の K も滑らか。⟨t,b⟩=‖t‖²+‖Gt‖²_K で正定値が保存される。有限 r について帰納できる。箱、β、段数に一様な逆作用素定数を仮定しない。β=0 では B=0 で片側費用零、K⁻¹ は使わない。無限次元の D は一般に非有界であり、Lean の抽象的な全域線形写像を無条件には使わない。滑らかな場では上記の部分積分が直接成り立つ。

実速度を上式で更新し、最後の一段は w=0。各履歴で条件付けてから和を取ると

    Iₙ + E|s−h|² = Eπ Kₙ(V) + Σ E gapᵢ.

gap は上の二つの誤差二乗の和。従って Kₙ はこの適合場族での試行費用の最小形式。端点に射影した後の最小値との等号は一般には従わない。BMC の等配分を実速度 αᵢvᵢ として代入できるため、同じ初速度ならその費用以下。終端の正則化は不要。次段費用が下がると各試行費用が下がり、w=0 が使えるので Kᵣ₊₁≤Kᵣ≤F。非減衰速度の ℒF≤F を使っていない。

## 3　始点場と物理時間

各 n≥1 で Aπ=−divπ Kₙ⁻¹ grad として、平均零で Aπ φ=f を解く。V*=Kₙ⁻¹ grad φ。任意の −divπ V=f について

    Eπ Kₙ(V) = ⟨f,Aπ⁻¹f⟩ + Eπ Kₙ(V−V*).

同じ f を使う。K の同時ゲージ共変性と解の一意性から V* も共変。BMC の二形式の同時検査で Z をこの Aπ⁻¹ に替え、上限を 1/30 とする。以前の n² 因子はこの規格化には入らない。n≤floor(1/(5ka)) でこの検査が通れば両予算が閉じる。近似場なら始点・各段の誤差も加算する。異なる場の三次・四次や加速度を流用しない。

## 4　独立な有限箱判定と障害

完全発散補正 U（DUv=Bv）を一つ作り、F≤bI, Eₓ U*U≤gI（b,g>0）とする。Kᵣ≤qᵣI のとき w=tUv を代入して

    q₁=b,   qᵣ₊₁=min_t ((1−t)² b + t² g qᵣ)
                 = b g qᵣ/(b+g qᵣ) = b / Σ_{j=0}^r g^(−j).

最後の式は逆数の一次漸化式。b,g は各箱で一層から計算できる。G₀=B*(−div_q grad)⁻¹B は完全発散補正の最小速度行列。Cₓ を qₓ の Poincaré 定数とすれば §1 より b=β² sup Cₓ、g=β²(sup Cₓ)² が使える。実際は全関数での定数より F,G₀ の最大固有値を使えばよい。辺独立性は要らない。任意の実現可能な始点 V で R=Eπ|V|² とすると、

    30 b R ≤ Σ_{j<n} g^(−j),   n=floor(1/(5ka))≥1

は一歩データだけの十分条件。g>1 でも有限 n で利用可能。g≥1 の場合の右辺上限は g>1 なら g/(g−1)、g=1 なら n。g≤exp(ca)（c≥0）なら右辺は n exp(−c/(5k)) 以上。従って a b R≤M、5k(30M exp(c/(5k))+a)≤1 なら成立する。これにより厳密な非増加条件 g≤1 を O(a) の増加に緩められる。

**直接構成できる粗い上界の限界。** 空間辺数 N とする。Haar 密度の最大最小比は qₓ で exp(2βN+osc log b₀) 以下。単位3球の第一非零固有値3と積の分散分解、重み比較から sup Cₓ≤exp(2βN+osc log b₀)/3。π についても Cπ≤exp(osc log π)/3。通常の勾配 Poisson 解で R≤Cπ。固定箱では有限でも、この指数評価は一般に調整列を閉じない。実際 β→∞、N≥1 としてこの粗い b,g,R の上界をそのまま使うと左辺は発散し右辺は高々 g/(g−1)→1。これは評価法の棄却で、実際の最適費用の棄却ではない。

**同一観測による必要条件。** 一歩損失≤a<1 のとき Eπ⟨V,grad Tf⟩=⟨f,Tf⟩ と条件付き Cauchy–Schwarz より bR≥(1−a)²/(2a−a²)。従って g=1 と置くスカラー証明で a→0 なら k≤1/75 が必要。これはこの証明に固有の制約。例えば k=1/160 ならこの障害だけでは排除されない。BMA_predict による本来の端点予測の必要条件と区別する。g を任意に小さく取れるわけでもない。DU=B を用いた部分積分から |grad Tf|²≤g T|grad f|²。固有観測 Tf=ρf で非定数なら定常平均により g≥ρ²。一層の高相関があるほど強い一様収縮は難しい。

**可解な検算。** 定常実 Gaussian AR(1)、0<ρ<1 で f=x, V=1 とすると b=ρ²/(1−ρ²), g=ρ²。スコアは一次の固有関数で、最小化はスカラー試行で達成され Kₙ=ρ^{2n}/(1−ρ^{2n})。端点の直接計算と等しい。これは Wilson 列についての等号の証拠には使わない。

## 5　同じ補正場の微分と極限移送

固定の左自明化座標を使い r+Dw=b, w=Gr を方向微分する。s=δr, z=δw, d=δb−(δD)w, c=(δG)r とおけば s+Dz=d, z−Gs=c。現配置の内積で試験すると

    ‖s‖²+‖z‖²_K=⟨s,d⟩+⟨z,c⟩_K ≤ (‖s‖²+‖z‖²_K + ‖d‖²+‖c‖²_K)/2.

従って逆作用素ノルムでの別々の増幅を避けられる。固定 y で始点だけ微分すると、将来の Kᵣ(y) は現在の始点には依存せず δG=0。δD は −⟨grad_y δ log q,w⟩ で、球面接射影から |(δD)w|≤β |δx| |w|。外在座標で δb=B δv + Eₓ[(βΣ⟨v,Y⟩)(βΣ⟨δx,Y−EₓY⟩)]（B の式を外在方向にも線形延長）。定数項は F(v) と F(δx) の幾何平均で抑えられる。実経路の終点方向微分にはさらに ∇_y w[δy] があり、この評価だけでは消えない。K 重みを外す際にも最小固有値が要る。これらを含む一様な微分費用は未解決。絶対値評価は同じ h,L で BMC_cost の積条件を確認する場合に限る。

共通 Hilbert 表示で ‖u‖,‖v‖≤C, ‖u−v‖≤δ なら二乗差≤2Cδ。従って各固定 j で C_j δ_{j,n}→0 なら、エネルギーと Gram 両方の比較誤差を足して BMC_transfer に入れられる。例えば m‖u‖²≤‖w‖² のとき比較先 v,z に対し m‖v‖²≤‖z‖²+2m C δ+2C'δ'。共通極限状態の存在や全方向の一様強圧性を一つの f から導くことはできない。非自明な連続極限と正の物理質量ギャップは未証明。

## 6　Lean と検算の範囲

gauge は自己随伴な冪等作用素、sphere は単位球面の接射影。poisson は BMC_solver を再利用した最小ノルム右逆、gap と resolve は随伴性および指定した強圧的表示の下での残差最小化。discount はスカラー一段評価。backward と endpoint は実数列の再帰・直交増分・射影による費用恒等式。joint は同じ場の初期費用と誤差予算、整数時間幅の条件から両目標を導く。derivative は微分した弱等式からのノルム評価、compare は比較ベクトル間の二乗ノルム誤差。実 Wilson 核での仮定の無条件導出、楕円正則性、作用素列の存在、同一場での一様評価はこれらの Lean 宣言の結論に含まない。

- [p4Q2PZ37BMD_gauge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L71)
- [p4Q2PZ37BMD_sphere](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L80)
- [p4Q2PZ37BMD_poisson](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L86)
- [p4Q2PZ37BMD_gap](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L107)
- [p4Q2PZ37BMD_resolve](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L121)
- [p4Q2PZ37BMD_discount](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L142)
- [p4Q2PZ37BMD_backward](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L156)
- [p4Q2PZ37BMD_endpoint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L165)
- [p4Q2PZ37BMD_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L178)
- [p4Q2PZ37BMD_derivative](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L196)
- [p4Q2PZ37BMD_compare](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0300463e3e0c52f707cf5e64d4c6022377e258f2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD.lean#L205)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8890) の [ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53066623491) で Lean MCP・直接 Lean が初回成功。11宣言の公理は Classical.choice, Quot.sound, propext の範囲。警告・エラーは0件。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8891) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53067892083) と統合前照合12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53068760591) は同じ成果物を再利用し、再ビルドなし。

check.py は有限行列による最小化・微分、Gaussian 鎖の厳密有理数再帰、有限点でのスコア微分を検算した。実調整 Wilson 列の数値観測とは区別する。

## 7　BME の焦点

1. SU(2) 時間リンクの変数変換を条件付き分布と微分の等式に接続。
2. 閉な発散作用素のグラフノルムで弱解を構成し、非有界作用素を扱う。
3. K の単調性、スカラー上界と逆数和を Lean 化。
4. 全配置での最大固有値を避け、到達する速度方向での平均費用を直接評価。
5. 同じ不変 f で低損失と始点費用を同時検査し、発散残差を補正。
6. ∇_y w と重み付きノルムから通常ノルムへの移送を、同じ場の三次・四次とともに制御。
7. 共通反射表示の比較誤差と全方向の強圧性を独立導出。
