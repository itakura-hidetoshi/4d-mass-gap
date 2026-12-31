# PZ37BLT　SU(2) 一辺の応答と外部固定の費用

BLS R4 正本 37f60dc58a0e7158c145b4031cf9e7ef5a533f56 に追記。末尾の Lean 宣言の接頭辞は p4Q2PZ37BLT_。以下は各宣言の射程と、そこから先の紙上の構成を区別する。

## 1　Haar から直接出す一様な一辺評価

χ は半トレース。Haar 分布で z=χ(y)、w=χ(yq)、q は純虚単位四元数。BHA_blend の半径は cos²s+sin²s=1 と χ(q)=0 から 1。従って X=cos(s)z+sin(s)w は各 s で z と同じ分布。F が C¹ ならその原始関数 H に対し ∫H(X) は定数。二回微分して s=0 とすれば ∫[F′(z)w²−F(z)z]=0。微分の交換には各 s の閉近傍と群の積のコンパクト性を使う。BHA_frame の三方向を加えれば

    ∫ [(1−z²)F′(z)−3zF(z)] dHaar = 0.

diff, rotate, stein がこの実群上の議論。角度分布の仮定は要らない。BLO_radial で実六ステープル v の Wt を右移動し t=β RadK(v), W=exp(tz) とする。F=gW により規格化期待値で E[Sg]=0,

    D=t(1−z²)−3z,   Sg=Dg+(1−z²)g′,   L=(1−z²)(2tz+3)=2zD+3+3z².

紙上で S(D+2z)=D²−1−5z², S(D³)=D⁴−3D²L。よって ED²=1+5Ez², ED⁴≤72ED²。後者は

    2S(D³)−D⁴+72D²=D²[(D−6z)²+54(1−z²)] ≥ 0

による。さらに |D|(|D|−10)²(|D|+20)≥0 より 2000|D|≥300D²−D⁴。Lean ではこの三つを一つの試験関数 g=228(D+2z)−2D³ にまとめ、Sg+200≤2000|D| を示し積分した。polynomial, response, link は先行 BLS_link の二次・四次仮定を外し、β≥0 で Part/10 以下に絶対応答の積分が落ちないことを示す。t=0 でも成立。右移動 u の存在は各 v ごとであり、可測な同時選択や交換場全体のゲージ共変性は含まない。これは補助辺の評価で、観測本体の応答 p とは別量。

角分布自体への接続は次の紙上証明。m_j=E z^j とし F=1,xⁿ で m₁=0, (n+3)m_{n+1}=n m_{n−1} (n≥1)。一方 θ∈[0,π] に (2/π)sin²θ dθ を置くと sin³θ F(cos θ) の微分を積分して同じ式を得る。両者は m₀=1、台は [−1,1]。多項式の一様稠密性と連続関数による有限測度の一意性より一致する。arccos で戻せば角分布が得られ、正の W による傾斜も一致。測度の等式そのものと個々のモーメント等式の全 Lean 化は残る。

## 2　有限空間箱の実核から定常鎖へ

紙上で空間辺断面 x,y と時間辺 g に対し空間作用の指数を w(x)>0 とする。時間プラケットの指数を含めて

    k(x,y)=√(w(x)w(y)) ∫ exp(β Σ_{e=(i,j)} χ(x_e g_j y_e⁻¹ g_i⁻¹)) dg

と取る。g→g⁻¹ と χ の巡回・逆元不変性で対称。有限積群上で滑らか、上下に正の定数が存在する。時間辺の変数変換で両端の独立なゲージ変換に不変。積分作用素は連続核でコンパクト。最大 Rayleigh 値は定数試験で正、最大化固有関数を絶対値にしても値は下がらず、固有方程式から滑らかな正の h が得られる。正負に分かれる最大固有関数は絶対値で厳密に改善されるから単純。負の同絶対値の固有関数も三角不等式の等号と厳密な核正値性で排除。∫h²=1 に取る。

    p(x,y)=k(x,y) h(y)/(λ h(x)),   π(dx)=h(x)² dx.

transfer は固有方程式と対称性・正値性を入力に、この密度の存在、行和、詳細釣合、定常性を積分で証明する。可測核の組立と固有対の構成は紙上。有限区間の積は λ^{-N} h(x₀) h(x_N) Π k であり、基底状態境界の Wilson 鎖となる。有限周期箱の同一視は避ける。固定空間箱で周期長を先に無限にする場合、Hilbert–Schmidt 核なので λ で割った作用素の冪は二乗可和性と上の単純性からランク一射影にトレースノルム収束する。格子間で一様な速度は使えない。

時間面反射では前後の条件付き独立と可逆性より E[(ΘF)F]=‖E[F|X₀]‖²。辺反射には作用素の非負性も必要。β≥0 で exp(βχ(xy⁻¹)) は四元数内積のテンソル冪の正係数和ゆえ正定値。全空間辺の積核は同時ゲージ変換と可換で、時間辺積分はゲージ不変部分への直交射影。両側の √w の乗算後も非負。斜め反射との共通極限は別の課題。

## 3　基準面を動かし、外部を固定する場

両側鎖の基準面を x、±n の二境界を z、残る内部を y とする。経路密度を π(x) q(z|x) ρ(y|x,z) と分解する。外側の条件付き法則は z だけを見る。V=V(x) を取り U=(V,0,W) とすれば基準面への射影と外部固定が両立する。d=div_μ U と書き、

    s=−div_π V, b=−V log q, v=V log ρ, w=div_ρ W,
    d=−s−b+v+w.

v の条件付き平均は零。固定格子上、連結コンパクト積群と滑らかな正密度で div_ρ grad ψ=−v の平均零解を取り W=grad ψ。BLS_poisson の弱解から滑らかさには楕円正則性が必要。パラメータの滑らかさは定数核を平均射影で補った可逆作用素の局所逆の滑らかさから得る。V がゲージ共変なら不変計量と解の一意性で W も共変。boundary は代入部分のみを Lean 化。軌道空間で特異断面を選ぶ必要はない。さらに中心化した滑らかな f に対し同じ方法で div_π V=−f とできるが、V の一様制御は従わない。

任意の W について E[−d|x,z]=s+b。従って残差の二乗は ‖f−s‖²+‖b‖² 以上、上の補正が等号を達成する。ここで E[b|x]=0。固定 V のままではこれ以上小さくできない。

## 4　外部 Fisher 情報を観測本体の利得に変換する

optimal は候補の任意の一次結合に対し B=⟨f,s⟩, G=‖s‖²+‖b‖²>0 で η(c)=2cB−c²G の最大値が B²/G、合格条件が 16B²≥15G であることを示す。G=0 は応答も零。複数候補には BLS_best を使える。s=f, ‖f‖₂=1 なら必要十分条件は 15‖b‖²≤1。same はこのとき実際に共通係数 15/16 で残差、応答、費用を同時に満たすことを示す。係数は発散にも二階微分にも反映する。

実核について左右の境界は条件付き独立で、

    ‖b‖² = 2 ∫π(dx)∫ (Vₓ pⁿ(x,z))² / pⁿ(x,z) dz.

この右辺には未知の長時間 Gram も u もない。さらに初段の密度を微分した後の条件付き期待値が n 段スコアとなる。J_j=Vₓ log pʲ(x,X_j) と置くと

    E[J_j | X₀,X_{j+1}] = J_{j+1},
    ‖b‖²/2 = E J₁² − Σ_{j=1}^{n−1} E (J_j−J_{j+1})².

固定箱では p が連続かつ厳密正なので ε=min p(x,z)/h(z)²>0。各ステップを確率 ε の独立 π 再抽出と残りの核に分解し、抽出フラグも条件付ければ、再抽出枝の条件付き平均は零であり E J_{j+1}²≤(1−ε) E J_j²。従って各固定箱では十分大きい n で合格する。ε は体積で急減し得る。BLS_common の時間予算 5kna≤1 と同時に使える n はまだ得られていない。

### 実作用で評価できる別の十分条件

同じ V に対し補正前の試験延長 U* を任意に選び、d*=div_μ U* とする。射影の最小性から s=f の場合

    ‖b‖² ≤ E[(d*)²]−1 = −E[U*d*]−1.

右辺は Poisson 補正場の微分を含まない。具体的に時間辺を積分前に戻し、各空間辺 e の左自明化した V_e(x) を時間辺の積の随伴作用で時刻 j に平行移動、重み α_j (α₀=1, α_{±n}=0) を掛ける。時間辺は固定。この延長はゲージ共変、外部固定、基準面射影可能で、j≠0 の係数はその時刻の空間辺に依存しないので積 Haar 発散は基準面の div V だけ。時間辺の消去も条件付き期待値なので上界は保たれる。ブロック内の対数重みを ℓ とすれば

    E[(d*)²] = −E[V div V] − E[(U*)²ℓ].

時間プラケットを時間方向の共通座標に戻す。隣接辺を X,Y、生成元を虚四元数 ξ とすると同時左移動の共通部分は半トレースから消え、

    (U*)²χ(XY⁻¹) = (α_j−α_{j+1}) χ((Vξ)XY⁻¹)
                      − (α_j−α_{j+1})² |ξ|² χ(XY⁻¹).

ここで時間輸送は U* により変化しない。従ってテント重み α_j=1−|j|/n では平方差の総和は 2/n。一次差項には符号が残り、消えると仮定してはならない。空間プラケットの変分も残る。これらを含む全期待値が 16/15 以下なら境界条件を満たす。未知の η を仮定し直すことなく局所作用と V の試験に帰着したが、実調整列での数値上界は未証明。

## 5　一段の障害と時間方向の相殺

BLS と同じ f、r=1/(1+a)、T を使い F=(1−r)Σ rʲ f(X_j), M=PF=u(X₀), P=E[·|X₀]。以下 U は共通係数を掛けた場。u=f−Bu, B=(1−T)/a から ⟨u,Bu⟩=1/4−‖u−f/2‖²≤1/4。定常二乗増分は 2a⟨u,Bu⟩≤a/2。u=(1−r)f+rTu で規格化核の微分を取り、一段スコアの平均零と Cauchy–Schwarz から

    p=E|UM| ≤ (1−r)E|Uf| + r √(I a/2).

fisher は p≥1/4、初項≤1/8 の下で I≥1/(32r²a) を示す。これは応答を保つ場合の発散であり、A の発散を意味しない。

d=div_μ U, e=d−Pd とする。基準面関数への部分積分を二通りに計算すると U(PF)=P(UF+eF)。cancel はこの交換公式を二度用い Leibniz 則で

    U²M=P[U²F+2e UF+(Ue+e²)F]

を証明。特に最小補正場では e=−(15/16)b、従って E e²≤15/256。従来の全発散での評価を改善できる。Ue は x と固定境界だけを微分する。|f|≤C とすれば

    A=E|U²M| ≤ E|U²F| + (√15/8) ‖UF‖₂ + C(E|Ue|+15/256).

同じ係数の U²F, UF には補正場の微分が入る。代わりに境界に関係しない m 段公式
    A ≤ (1−r) Σ_{j<m} rʲ E|V_c²Tʲf| + rᵐ C E∫|V_c² pᵐ|
も使える。V_c=(15/16)V とし、m は物理時間で選ぶ。各格子での微分交換は有限和または滑らかな積分核を介する。

## 6　同じ場での費用と反例

same の残る入力は BLS_exchange と共通。‖u‖≤1, ⟨u,f⟩≥1/2 は一段損失≤a のとき正の B と resolvent の変分評価から出る。部分積分により p≥⟨u,−d⟩、v=‖UM‖₂ について v²≤C(A+5v/4)。BLR の費用条件を満たす交換なら

    p≥1/4,    K≤16A+(45/4)(2C+A).

p は絶対微分の平均。確率そのものへの移送には別途切断・事象の評価が要る。規格化前の有界性だけでは C は出ず、分散下界も要る。

紙上の可逆ガウス鎖で障害を検査する。標準正規、相関 ρ=exp(−a), f(x)=x, V=∂x, λ=ρⁿ なら s=x、二境界の情報 L=2λ²/(1−λ²)。window は合格条件 λ²≤1/31 を示す。これは V の定数倍についての最適性。内部シフト α_j=sinh((n−|j|)a)/sinh(na) は両端で零、中心で一、内部で (1+ρ²)α_j=ρ(α_{j−1}+α_{j+1})。ガウス密度の微分から内部スコアが消え、上記最小値を達成。u=γx, γ=a/(a+1−ρ)≥1/2。共通係数なら p=15γ/16, U²M=0。一段 Fisher は係数の二乗倍の ρ²/(1−ρ²) で発散する。f は非有界なので C に基づく証明の例にはならない。n 固定では一段損失が小さくても該当候補は不合格になる。Wilson の反例とは区別する。

## 7　共通状態と極限

外部を固定するため E[−d|外部]=0。塔則で ‖Tⁿf‖≤‖E[f|外部]‖≤1/4、よって同じ u で BLS_common の時間予算ほかを満たせば kL/8 の下界に接続する。単一観測の下界は直和で低エネルギー方向を追加しても保てるので、全真空直交空間の強圧性を含意しない。limit は BLQ_dense と同じ二段極限の不等式。全方向の共通定数、共通の反射状態、極限の稠密領域と形式収束、非自明な連続極限と正の物理質量は未解決。C60 や DO η の圏論的な移送に必要な測度・微分・定数の保存写像も仮定していない。

## 独立検算

check.py は角積分を 8192 分割し、t=0 から 4096 の 10 点で重みを exp(t(z−1)) に再規格化。二次等式と Sg の積分残差、四次上界、応答を確認。ガウス橋では有理数 544 組で内部相殺、境界情報、テント延長との比較、係数と最適閾値の一致を厳密に検算した。利得合格 275 組、条件未達 269 組。実調整列をサンプルした数値証拠ではない。

## 認証済み宣言

- [p4Q2PZ37BLT_diff](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L296)
- [p4Q2PZ37BLT_rotate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L311)
- [p4Q2PZ37BLT_stein](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L361)
- [p4Q2PZ37BLT_polynomial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L381)
- [p4Q2PZ37BLT_response](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L395)
- [p4Q2PZ37BLT_link](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L451)
- [p4Q2PZ37BLT_transfer](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L463)
- [p4Q2PZ37BLT_cancel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L484)
- [p4Q2PZ37BLT_boundary](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L496)
- [p4Q2PZ37BLT_optimal](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L500)
- [p4Q2PZ37BLT_same](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L512)
- [p4Q2PZ37BLT_fisher](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L526)
- [p4Q2PZ37BLT_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L536)
- [p4Q2PZ37BLT_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e698270b16bce353cba893371ef35df43f67000f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT.lean#L541)
