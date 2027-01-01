# BMQ　実相関からの帯域検査と、残差・料金を同時に扱う多段補正

[BMP の定義と有限箱の証明](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/18442f1a93b15aed642a9abb4d58dae0b522f658/research/pz37bmp/20270101/proof.md)を引き継ぐ。Lean 宣言は末尾の個別リンクを参照。Wilson 核への適用、条件付き微分、漸近解析、作用素による最適化は紙上である。

## 1　三中心荷

SU(2) の二つの断面反転を σ,τ とし、A,B を二方向の巻き付きループとする。c=−1 は中心かつ c²=1。BMQ_charge により同じ面に二度現れる c は消える。逆向きの辺でも c⁻¹=c。したがって同時刻の空間作用、前後同時反転の時間作用は不変。積 Haar の左右不変性と正の基底状態の単純性から定常分布も不変。Re A, Re B, Re AB の (σ,τ) に関する符号は (−,+),(+,−),(−,−)。任意の二者の積に BMQ_pair を適用すると、全ての時刻差で交差相関は零。移送と S=(I+T)/2 はこれらの反転と可換なので平滑化後にも成立する。契約可能な局所面だけに限る観測代数では巻き付き観測の使用は別途正当化が必要である。

BMP_strip と一面費用を使った E|AB−BA|²≤2 L⁴ Pβ/β および BMP_trace の期待値に BMQ_box を適用する。L⁴Pβ≤β なら三観測の少なくとも一つは二乗平均≥1/12。三つの交差項の消去により任意の実係数の混合は対角三成分の重み付き和となる。各成分の規格化相関の最大値を超えない。三つを混ぜれば必ず検出が改善するという推論は使えない。

## 2　β を動かさずに検査する三相関

固定された実 Wilson 核 T と a>0 に対し、規格化された平均零の同じ観測 v の C=1,D=〈v,Tv〉,E=‖Tv‖² を使う。λ=1−a/2、B=(I−T)/a、δ=1/4、θ=1。BMQ_tune の検査は

    |D−λ|≤a/16,    E−2λD+λ²≤a²/128.

実際 x=〈v,(B−1/2)v〉, y=‖(B−1/2)v‖² とすれば b=1/8+x/4−y≥13/128>1/10。BMP_moments と BMQ_window がこれを与える。誤差込みで検査するときは D の区間両端、E の上端と −2λD の上端を取る。第二条件は二次モーメントが必要で、例えば B の固有値 0.1 と 0.9 に等質量を置くと x=0 でも b<0。厳密な b 下界を入力に使っていない。BMP の選択可能な結合定数と有限多項式近似では ‖(B−1/2)v‖≤5/128 から両条件が成立する。外部指定の列でこれを満たす v の存在は残る。

一定帯域に入ることと有限箱ごとに正であることは異なる。全ての観測で D≤1−a のようなセクターは上の検査を通らない。a=1/L,β=L⁶ の BMP の遅い観測も正の検出だけで一定帯域の証人にはならない。

## 3　各段の上限を使わない正確な残差予算

ここから固有観測 f、Tf=λ f、0<λ<1、‖f‖₂=1、−divπ V=f の場合を考える。近似 v への無条件の置換はしない。BMP の非減衰の持ち上げを使う。時刻 i のスコア s_i、Δ_i=f(X_{i+1})−λf(X_i) に対し、条件付き平均零、内部発散の積分消去、始点の部分積分により E[s_i Δ_i]=−λ^{i+1}。‖Δ_i‖²=1−λ²。BMQ_residual により

    x_i=λ^(−2i), d_i=x_{i+1}−x_i,
    e_i=‖s_i+λ^{i+1}Δ_i/(1−λ²)‖²,
    S_i=‖s_i‖²=1/d_i+e_i.

BMQ_deficit, BMQ_sum, BMQ_budget, BMQ_clock から次の必要十分条件を得る。

    R=Σ 1/S_i≥60  ⇔  Σ d_i² e_i/(1+d_i e_i) ≤ λ^(−2n)−61.

一段で失う量は d_i 未満。任意の悪い段集合 J について、そこで残差を測らず Σ_J d_i で代用できる。例えば λ=1−a/2 で na→T>log 61 のとき max d_i=O(a)。個数 o(1/a) の悪い段の寄与は残差が無制限でも消える。残りで d_i e_i≤ρ なら、R≥(λ^(−2n)−1−Σ_J d_i)/(1+ρ)。5kT<1 を満たす同一の T で e^T>61+60ρ なら十分小さい a で条件を達成する。時間窓が短い場合に段数を勝手に増やせない。これは BMP の一様条件を緩める。R≥60 は料金を別に 1/60 に抑える経路のための条件であり、以下の料金込み経路の必要条件ではない。

### 固有観測を使わない有限相関版（紙上）

さらに一般の規格化された平均零の f に対し、終点の試験関数を g とし、m=〈f,Tⁿg〉≠0 とする。Δ_i を次で置き換える。

    Δ_i=(T^{n−i−1}g)(X_{i+1})−(T^{n−i}g)(X_i).

過去に条件付けて平均零なので、内部発散の消去と始点の部分積分から全段で E[s_i Δ_i]=−m。v_i=‖Δ_i‖²=‖T^{n−i−1}g‖²−‖T^{n−i}g‖² は正である。零なら m≠0 に矛盾する。よって d_i=v_i/m², e_i=‖s_i+(m/v_i)Δ_i‖², x_0=1, x_{i+1}=x_i+d_i として、BMQ の同じ代数を適用できる。

    R=(‖g‖²−‖Tⁿg‖²)/m²−Σ d_i² e_i/(1+d_i e_i).

特に g=f で第一項は f の n 段、2n 段の二相関から出る。固有方程式は必要ない。m=0 のとき割らない。別の試験を選ぶか、元の S_i で評価する。残差の大きさは二相関だけからは決まらない。

‖(T−λ)f‖≤aη, λ=1−a/2, 0<a≤1 なら縮小性と差の展開から ‖Tⁿf−λⁿ f‖≤2η(1−λⁿ)。従って λⁿ>2η(1−λⁿ) のとき g=f で m>0。u=λⁿ+2η(1−λⁿ) と置くと u<1 なら第一項は u⁻²−1 以上。残差損失の和が u⁻²−61 以下なら R≥60。η は同じ最終 f で評価する。BMP のフィルター W(B) を通すなら ‖(B−1/2)f‖≤‖W(B)‖ ‖(B−1/2)v‖/‖W(B)v‖。W の単調性から作用素ノルムは 1 以下。分母は BMP の規格化評価が必要である。BMQ_tune の二条件だけでは上の時間条件まで保証できない。

逆に全ての g で第一項は R の上界である。中心化部分で ‖T‖<1 の固定箱では、Tⁿ f≠0 なら g=(I−T^{2n})⁻¹Tⁿ f を選び、重み付き Cauchy から最も小さい上界

    R ≤ 1 / Σ_{j≥1} ‖T^{jn}f‖²

を得る。有限部分和が 1/60 を超えた時点で、この分割予算の経路を排除できる。1/60 だけでは料金込みの全補正場に対する不可能性には広げない。

ただし同じ端点スコア σ=E[s₀|X₀,X_n] に対し E[σ(g(X_n)−Tⁿg(X₀))]=−m。従って Cauchy と同じ最適化から

    I_n≥Σ_{j≥1} ‖T^{jn}f‖².

こちらは持ち上げの方法に依存しない。有限部分和が 1/30 を超えればこの f,n と発散条件で端点目標は不可能である。係数は全て正なので、許される最大 n で検査すればそれ以下の全段数を同時に排除できる。固有観測なら λ^{2n}/(1−λ^{2n}) に戻る。二つ以上の固有値絶対値を持つ観測では Jensen による ‖Tⁿf‖²/(1−‖Tⁿf‖²) より厳しくなる。

## 4　速度料金を含む重みの構成

BMP の固定した持ち上げ w_i に対し B_i=E|w_i|²/t、t>0。α₀=1、α_n=0 として内部出力に α_{i+1}w_i を置く。最後は速度零。スコアの直交性と発散の相殺により費用は

    P=Σ [ S_i(α_i−α_{i+1})²+B_i α_{i+1}² ].

n≥1、S_i>0 とする。H_{n−1}=S_{n−1} と置き i=n−2,…,0 の順に

    C_i=B_i+H_{i+1},  H_i=S_i C_i/(S_i+C_i).

次に前向きに α_{i+1}=α_i S_i/(S_i+C_i) を終端直前まで使う。0≤α_{i+1}≤α_i。最終段では必ず α_n=0。BMQ_bellman, BMQ_split の平方完成で各段の余剰は (S_i+C_i)(α_{i+1}−α_i S_i/(S_i+C_i))²。BMQ_trial, BMQ_potential で和を取れば最小値 H₀。例えば S₀=S₁=1, B₀=2 なら等重みの費用は 1、最適な α₁=1/4 で 3/4。t を固定しても二つの料金の配分を最初から半分に決める必要はない。

## 5　入力方向ごとに補正場も決める方法（紙上）

有限箱で一歩の条件付き出力 ξ=(y,u) を考え、D_x を出力の負の重み付き発散、D_x* を勾配、P を空間速度への射影とする。入力速度 z の負の対数微分を s_x(z) と書く。w は出力で選ぶ場。実行経路に沿って z₀=V, z_{i+1}=P w_i と更新する。各段の残差 s_{X_i}(z_i)+D_{X_i}w_i は過去に条件付けて平均零なので直交。全ての段を足すと始点スコアと内部経路発散の和になる。従って端点への射影で同じ端点スコアを与える。最後の段は w=0 を固定する。

最終段の二次形式を Q_{n−1,x}(z)=E_x s_x(z)² とする。直前から順に、A(ξ)=t⁻¹ Id+P*Q_{i+1,y}P として条件付き Hilbert 空間上で

    (Id+D_x A⁻¹ D_x*) r = s_x(z),
    w = −A⁻¹ D_x* r,    Q_{i,x}(z)=〈s_x(z),r〉.

実際 r=s_x(z)+D_x w。任意の別の w+v の費用 ‖s_x(z)+D_x(w+v)‖²+〈A(w+v),w+v〉 と最小値の差は ‖D_x v‖²+〈Av,v〉。交差項は D_x* r+Aw=0 で消える。BMQ_lift は直交分解の抽象部分。各固定箱では滑らかな正密度、コンパクト性、t 有限により A は正定値で有界。逆向きの有限帰納で一様楕円型の弱解を得る。恒等項が定数核を除き、滑らかな係数とパラメータ依存性は局所座標で方程式の差商と楕円正則性から引き継ぐ。線形性と一意性からゲージ共変性も保存する。箱をまたぐ一様楕円性は仮定していない。

上側比較形式を使ってもよい。実際の w_i で各段の残差二乗平均、速度料金、次段の比較形式の和が現段の比較形式以下なら BMQ_transport で全費用は Eπ Q₀(V) 以下。これは決定論的な重みを含む全ての予測可能な入力速度と現在の出力だけを使う構成に適用できる。将来の配置まで利用する非適合場の最適性は主張しない。端点情報は入力せず、同じ n と t で Eπ Q₀(V)≤1/30 を示すことが残る。

独立に一歩の上側比較を作るには、候補 r₀ に対して w₀=−A⁻¹D_x* r₀ を実際に使う。d=s_x(z)−(Id+D_x A⁻¹ D_x*)r₀ とすると実行費用は 〈s_x(z),r₀〉+〈d,r₀〉+‖d‖²。これは展開して確認でき、残差 d を捨てない。上側比較の構成を数値的な逆行列の精度に依存させず、有限近似の誤差を評価できる。

## 6　同じ中央場で絶対値費用を抑える条件

Tf=(1−a/2)f では M=2f/3。一般にも平均零の M と同じ V に対し VM=c−d M²+e と分ける。c,d は各箱の定数。c は E[VM]=E[fM] から E e=0 に決められる。BMQ_stein は

    E|V(VM)|≤2 |d| ‖M‖₂ ‖VM‖₂+ E|Ve|

の点ごとの絶対値評価を扱う。‖VM‖₂≤C, |d| ‖M‖₂≤D, E|Ve|≤ε とし、左右に同じ補正場を中央配置に条件付き独立に鏡映する。中央観測には内部微分は直接作用せず、BMP と同じ BMJ の費用分解が適用できる場合、BMQ_joint で

    I_n≤P≤1/30,   T_abs≤32 D C+16 ε+(45/4)C.

全方向の微分を要求しない。e の振幅だけでは足りない。例えば円上 V=∂θ、e_m=sin(m²θ)/m なら ‖e_m‖∞→0 でも E|Ve_m|=2m/π。これは微分の論理的な反例で、Wilson 場の反例ではない。

確認例として単位 S³ の Haar と実部 x を使う。f=2x, V=grad(f)/3 なら −div V=f。M=2f/3 で VM=(8/9)(1−x²)=8/9−M²/2。中心反転と整合し e=0 となる。積 Wilson の中央密度は Haar とは異なり、同じ恒等式は移せない。

## 7　四方向と極限

共通の反射 Hilbert 空間で各方向の差観測が異なる中心指標を持ち、同一の等長作用で実現されるなら BMQ_pair の符号消去により直交する。BMQ_sectors は四つの対角下界 m から和の二乗ノルム≥4m を与える。二つの断面反転だけでは非自明な指標は三個しかない。四番目を自動的に得たとはみなさない。同一指標では BMP_axes の距離条件を使える。共通反射状態、一様強圧性、非自明な極限が別途必要。

## 次の検証

外部指定の調整列での二次モーメント、近似固有関数の実際の誤差定数、実際の Q₀ と料金、同一 V の方向微分誤差、共通状態と質量ギャップが残る。check.py は全て有理数の独立検算で、Wilson 系の実測値ではない。

## Lean 宣言と証拠

- [p4Q2PZ37BMQ_pair](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L71)
- [p4Q2PZ37BMQ_charge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L79)
- [p4Q2PZ37BMQ_box](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L91)
- [p4Q2PZ37BMQ_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L99)
- [p4Q2PZ37BMQ_tune](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L104)
- [p4Q2PZ37BMQ_residual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L114)
- [p4Q2PZ37BMQ_deficit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L123)
- [p4Q2PZ37BMQ_sum](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L132)
- [p4Q2PZ37BMQ_budget](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L138)
- [p4Q2PZ37BMQ_clock](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L149)
- [p4Q2PZ37BMQ_bellman](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L161)
- [p4Q2PZ37BMQ_split](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L170)
- [p4Q2PZ37BMQ_potential](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L178)
- [p4Q2PZ37BMQ_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L186)
- [p4Q2PZ37BMQ_transport](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L206)
- [p4Q2PZ37BMQ_lift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L213)
- [p4Q2PZ37BMQ_stein](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L220)
- [p4Q2PZ37BMQ_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L228)
- [p4Q2PZ37BMQ_sectors](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/01da39692da1e917ec4aa8429511568dd6d80e13/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ.lean#L235)

[二つの独立実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53130961734) ・ [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8934) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53132816375)
