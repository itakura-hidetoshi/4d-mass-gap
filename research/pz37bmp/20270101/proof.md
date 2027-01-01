# BMP　中心対称な巻き付き観測、有限相関からの帯域検出と多段スコア

[BMO 証明解説](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/f6ab156f2aee12b54c440786652f753ef401af66/research/pz37bmo/20270101/proof.md) の有限箱と記号を使う。BMP_ は MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_ の略。Lean の正確な入力は末尾の宣言を参照。格子から核への同定、固有関数、積分・微分を使う議論、漸近的な適用は紙上。正規化実トレースは単位四元数の実部である。

## 1　実 Wilson 核で遅い初期観測を選ぶ

空間は三次元立方周期箱、各周期 L≥2、頂点数 Vₛ=L³。各空間辺と時間リンクに確率 Haar、SU(2) の計量は単位 S³。作用を定数だけずらして一面の費用を 1−Re P とする。移送核 exp(−β H) では前後の空間費用を半分ずつ、時間面を全部数える。H≥0。正の対称核の正規化された基底状態 ψ、固有値 λ、定常分布 π=ψ²、時間リンクを残す遷移密度 exp(−βH)ψ(y)/(λψ(x)) を使う。β≥1。基底状態の正値と単純性は有限箱での連続な狭義正核による。

### 一面費用の上界

各空間辺と各時間リンクを単位元からの球面距離 ρ=β^(−1/2) 以内に取る。球の Haar 質量は (2/π)∫₀^ρ sin²t dt ≥ cρ³、c=8/(3π³)。各面の距離≤4ρ、費用≤8ρ²。空間球積集合の指示関数を L² 規格化して Rayleigh 商を取れば、空間二層の片方の体積が約分される。時間リンクを合わせて

    λ ≥ exp(−48 Vₛ) (c β^(−3/2))^(4 Vₛ).

遷移密度の積 Haar に対する相対エントロピーを始点で平均する。定常性で log ψ の差が消え、0≤−β E H−log λ。従って Pβ=48+4 log(1/c)+6 log β とすると E H≤Vₛ Pβ/β。正の基底状態の一意性により空間平行移動不変。固定向きの時間面、空間面のそれぞれの期待費用は Pβ/β 以下。空間面は定常性で前後が等しい。時間と空間の交換対称性は不要。

### 三つの中心荷

同一点から1、2方向に一周するホロノミーを A,B とし x=Re A、y=Re B、z=Re(AB)。一方向の断面を横切る全辺に中心 −1 を掛ける。空間面では符号が対で消え、時間面では両時刻で同時に掛けると消える。よって π 不変。各観測には符号を反転する断面があり平均零（BMP_center）。三つの観測は別々の中心指標を持つ。

四元数の虚部を a,b とすれば、|AB−BA|²/4=|a×b|²=(1−x²)(1−y²)−(xy−z)²。BMP_trace で 1−|AB−BA|²/4≤2(x²+y²+z²)。基本正方形の境界は交換子。普遍被覆の L×L 正方形を順に掃き、隣接二辺の順を一面ずつ交換する。各交換の弦距離はその面の弦距離で、共役、左右乗法、逆元で保存される。BMP_strip は両側不変距離での積の評価。Cauchy より E|AB−BA|²≤2L⁴ Pβ/β。従って

    L⁴ Pβ ≤ β

なら BMP_pick により三つのうち少なくとも一つ g₀ に Z=E g₀²≥1/12。単独の x はトレース零近傍に集中する可能性があり、この選択が必要である。

出力辺を時間リンクで整列させる。閉路では端の共役がトレースから消える。同様の積評価を長さ≤2L の時間帯に適用すると E|g₀(X₁)−g₀(X₀)|²≤8L² Pβ/β。B=(I−T)/a、u₀=g₀/√Z とすると M₀=〈u₀,Bu₀〉≤48L² Pβ/(aβ)。そこで

    0<a≤1,   384 L² Pβ ≤ aβ

を課せば BMP_seed で M₀≤1/8。この二つの箱条件は明示的な十分条件に限る。β の指数関数で増える格子辺数などに無条件に適用できない。

## 2　有限回での検出と分母

S=(I+T)/2、u_i=S^i u₀ とする。B のスペクトルは [0,2/a]。中心化部分では B≥γI、γ=min(1/8,exp(−2β·3Vₛ)/a)>0 とできる。実際 BMO の共通部分から振幅収縮を得る。T はコンパクト自己共役で非零固有値の固有関数は連続。非定数の正の固有値は 1−exp(−2β·3Vₛ) 以下。ここでの γ は検出回数の有限性にだけ必要であり物理質量の下界ではない。

    Z_i=‖u_i‖²,   M_i=〈u_i,Bu_i〉,   Y_i=‖Bu_i‖²,    δ=γ/4,
    b_i=(1+δ)M_i−Y_i−δZ_i.

C=Z_i、D=〈u_i,Tu_i〉、E=‖Tu_i‖² と置くと

    a² b_i = [2−a(1+δ)] D − (1−a)(1−aδ) C − E.

BMP_moments と BMP_interval で誤差を含む検査ができる。C,D,E は g₀ の次数 2i+2 までの相関の二項和。誤差区間での未検出は負の証明とは異なる。

BMP_smooth, BMP_drop により Z_i−Z_{i+1}=aM_i−a²Y_i/4、M_i−M_{i+1}≥aY_i/2。後者は aB≤2I を Bu_i に適用する。Z_i≥1/2 で b_i≤γ/8 なら、δZ_i≤M_i/4、γ/8≤M_i/4 より Y_i≥M_i/2。BMP_step は

    Z_i−Z_{i+1} ≤ aM_i ≤ 4(M_i−M_{i+1}),
    aγ ≤ 8(M_i−M_{i+1})

を与える。BMP_survive で未検出の間は Z_i≥1/2+4M_i、iaγ+8M_i≤1。BMP_hit により Naγ>1 とすれば必ず r<N で b_r>γ/8、Z_r≥1/2+4M_r。検出までの有限性と検出値の一様正値は異なる。N の保証は体積に対して大きくなり得る。

ℓ=ceil(2/a) とすると 2≤ℓa≤3。BMP_mass により ‖g‖²=Z_{r+ℓ}≥1/2。ここで g=S^ℓu_r、d=‖g+Bg‖、f=(g+Bg)/d、M=g/d。BMO_band と BMP_normalize により

    d²≥1/2,     〈f,M〉≥1/2,     1−〈f,Tf〉<a.

γ が縮んでも分母下界は縮まない。これは上で構成した有限 Wilson 箱に対する紙上の合成であり、全移送核の Lean 実装を主張しない。例えば a=1/L、β=L⁶ なら両箱条件は十分大きな L で満たされるが、次の時間障害も生じる。

### 遅すぎる観測の反例

全重み s(x)^{2r}[(1+x)s(x)^ℓ]² は BMO_decay により非増加。独立コピーとの積から重み付き平均は元の平均以下。従って 〈f,Bf〉≤M₀。上記の例では M₀→0。na を有界に保つと ‖Tⁿ f‖≥1−naM₀→1。31‖Tⁿ f‖²≤1 には反する。帯域検出成功だけでは時間窓内の端点条件は出ない。必要な物理スケールを検出条件から逆に仮定しない。

### 中心荷を用いた別の調整列（紙上）

さらに有限箱ごとに結合定数を選んでよい場合には、帯域の重み自体にも定数下界を作れる。極限の物理的調整を満たすとは仮定しない。次の議論は低損失、帯域、規格化を独立に扱う。

共通の積 Haar L² 上で、対称移送作用素を最大固有値で割ったものを Kβ とする。ゲージ不変かつ上の三つの非自明な中心指標に属する閉部分空間の直和を固定する。射影はコンパクト群平均と中心指標平均の積であり β に依存しない。ψ は正、ゲージ不変かつ中心に関して偶なので、ψ を掛けるユニタリ写像は L²(π) からこの表現へ各セクターを保って移す。λ*(β) をこの直和上の Rayleigh 商の上限とする。

有限箱の連続核は有界な β 区間で一様連続。従って作用素ノルムで連続であり、正の最大固有値で割った後も λ* は連続。β=0 では K₀ は定数射影なので λ*(0)=0。上の三ループ評価で固定 L、β→∞ のとき λ*→1。観測の選択が β で変化しても直和上の上限に対する下界は維持される。任意の 0<a≤1 で中間値の定理から λ*(β*)=1−a/2 の有限 β*>0 が存在する。単調性や一意性は不要。正の固有値なのでコンパクト性から達成される。一つの中心指標への非零射影を取って規格化した固有観測 u に対して

    Bu=u/2,   δ=1/4,  θ=1,   b=1/8.

固有関数は正の ψ と滑らかな積分核により滑らか。ℓ=ceil(2/a) で d²=(9/4)(1−a/4)^{2ℓ}。Bernoulli で (1−a/4)^ℓ≥1−ℓa/4≥1/4 より d²≥9/64。厳密固有観測なら g と入力のスカラー比が消え f=u、M=2u/3、‖Tⁿ f‖=(1−a/2)^n。従って予測上界に必要な極限時間は少なくとも log 31 となり、先の遅すぎる例とは異なる。

有限相関による証人も存在する。SU(2) の四元数成分の多項式を辺ごとに取れば点を分離する実代数。コンパクト性と Stone–Weierstrass で一様近似できる。ゲージ平均と中心指標平均は多項式次数を上げず、単位球群作用の各変数に対する線形性から有限多項式性を保つ。SU(2) の基本表現と双対の縮約でゲージ不変な有限観測として扱える。固定箱で規格化して ‖v−u‖≤a/64 を満たせば ‖(B−1/2)v‖≤(2/a+1/2)a/64≤5/128。従って

    b(v)=1/8+(1/4)〈v,(B−1/2)v〉−‖(B−1/2)v‖² > 1/10.

これは v, Tv の三相関だけで検査可能。さらに ‖S^ℓ v‖≥1/4−1/64。正規化された中心指標付き有限観測の稠密族と正の有理 β を列挙し、有限箱で誤差を小さくして厳密不等式を検査する存在論的経路がある。実装・実測は別である。正の核からの有限箱の混合は各固定 β で十分だが、検査費用や近似次数の一様上界は得ていない。β* の選び方で他のセクター、回転対称性を保つ連続極限、微分費用、Fisher 上界を同時に達成したことにはならない。a と β の結合が外部で指定されている場合は、この中間値選択で置き換えない。

## 3　多段スコアの構成

固定した有限箱で f を発散とする滑らかな中央場 V を取る。始点ごとに規格化した一歩密度を p_x、出力 ξ=(y,u) は空間配置と時間リンク。負のスコア s_i=−∂_{z_i}log p_{X_i}(ξ_i)、z₀=V。全出力の負の重み付き発散 D_i を使い D_i w_i=−s_i を解く。有限箱では出力空間が連結コンパクト、密度が滑らかで正、右辺は条件付き平均零。条件付き Poisson 方程式の平均零解の勾配を取れる。解は入力速度に線形、ゲージ共変性は作用の等長性と平均零解の一意性から得られる。z_{i+1} は w_i の空間成分。w_i は現在の出力までの関数である。終端には速度を置かない。

s_i は異なる時刻の間で直交する。全経路の内部発散で w_i を作用させると、次の密度の微分も入るので D_path w_i=−s_i+s_{i+1}。時間リンクは次の核に現れない。後続場の係数を別の項で微分する操作は不要で、発散は各座標で自成分だけを微分する。重み ω_i≥0、Σω_i=1、α_i=Σ_{j≥i}ω_j とする。内部の第 i 出力に α_{i+1}w_i を置くと

    s₀+D_path w = Σ_{i=0}^{n−1} ω_i s_i.

BMP_shift は一段の消去を扱う。上の構成では既に振幅を掛けた入力に α を二重に掛けない。全経路の始点と終点に条件付けると内部発散が消える。従って同じ端点スコアに対する直交な代表が得られる。

S_i=E s_i²、R=Σ 1/S_i とし、全 S_i>0 のとき ω_i=1/(R S_i)。BMP_orthogonal と BMP_harmonic により残差二乗平均は 1/R。これは Σ S_i ω_i² の平方完成でも最小。S_i=0 の時刻があればそこに全重みを置いて残差零。この場合、非零の長時間相関が別途判明していれば両立しない。不完全な持ち上げで D_i w_i+s_i=e_i なら追加項は Σα_{i+1}e_i。各 e_i が条件付き平均零ならその二乗平均は Σα_{i+1}² E e_i²。同じ時刻の交差項は BMP_defect の評価で残す。

### 固有観測で必要な時間と減衰の余裕（紙上）

上の調整で得た f=u、λ₁=1−a/2 に限る。Δ_i=f(X_{i+1})−λ₁f(X_i) と置く。過去に条件付けて平均零で ‖Δ_i‖²=1−λ₁²。s_i と s₀ の差は第 i 時刻までの内部発散の和なので X_{i+1} の試験では消える。さらに −divπ V=f から

    E[s_i Δ_i]=E[s₀ f(X_{i+1})]=−E[V(T^{i+1} f)]=−λ₁^{i+1}.

よって s_i=−λ₁^{i+1}Δ_i/(1−λ₁²)+r_i が直交分解となる。ρ_i=(1−λ₁²) E r_i² /λ₁^{2i+2} とすれば

    R=Σ (1−λ₁²) λ₁^{−2i−2}/(1+ρ_i) ≤ λ₁^{−2n}−1.

特に 60≤R を使うこの構成では liminf na≥log 61 が必要。逆に各段 ρ_i≤ρ なら R≥(λ₁^{−2n}−1)/(1+ρ)。従って 5k(log(1+60(1+ρ))+a)≤1 の下で n=floor(1/(5ka)) とすれば λ₁^{−2n}≥exp(na) を使って R≥60 となる。一様な ρ_i の制御は実核では未解決。ρ_i は端点情報を含まず、一段のスコアから予測可能な固有観測増分の成分を引いた残差で検査する。i=0 だけで aS₀≥aλ₁²/(1−λ₁²)→1 であり、次の粗い定数 K を任意に小さくする方法は使えない。

### 物理時間と料金

aS_i≤K が同じ実行分布で全段成立すれば BMP_linear で R≥na/K。BMP_time で 5k(60K+a)≤1 なら n=floor(1/(5ka)) が 60K<na≤1/(5k) を満たす。W=Σα_{i+1}² E|w_i|²、t≥60W かつ t>0 とすれば I_n≤1/60、P≤1/R+W/t≤1/30。aS_i≤K は十分条件であり、直接の R≥60 だけでもよい。これは I_n の小ささを入力しない。ただし S_i の上界を調整列で証明したわけではない。

実行分布上での検査は一歩の速度二次形式 J_x(z)=E_x s(z)² と出力速度の線形写像 L_{x,ξ} から行える。二次形式 Q の移送を (ℒQ)_x(z)=E_x Q_y(L_{x,ξ}z) とすれば S_i=Eπ (ℒ^i J)(V)。したがって上側比較形式 B_i≥ℒ B_{i−1}、B₀≥J の有限回比較で十分である。粗い全方向の増大定数を毎段掛けるだけでは指数的に大きくなり R が不足し得る。例えば S_i=2^i/a なら R<2a。BMO の一段共通部分の反復は使っていない。

## 4　ゲージ方向からの障害

BMO で未確定だった F=E‖∇V‖² と U=E|V|² の関係をゲージ共変場について評価する。各空間頂点 p と虚四元数単位軸 e_j の基本場を K_{p,j} とする。出辺では e_j x、入辺では −x e_j。共変性から [K,V]=0 なので捩れのない接続で ∇_K V=∇_V K。単位 S³ への接射影により、出辺上で V=v x のとき微分は (e_j×v)x。入辺でも左右の等長変換で同じ二乗和。BMP_cross より三軸和は 2|v|²、両端を足して

    Σ_{p,j} |∇_{K_{p,j}}V|²=4|V|².

一方、任意の接ベクトル X に対し頂点ごとの六辺 Cauchy と各辺の三軸直交性で Σ〈X,K_{p,j}〉²≤12|X|²。各辺を両端で一度ずつ数えた。∇V の出力成分ごとに適用すると 4U≤12F。BMP_gauge と BMO_obstacle を合成する BMP_floor で

    (7+54β)F ≥ 1+2(1−a)²/(2a−a²).

BMO の Bochner 等式を使う中央勾配場は、平均零のゲージ不変な f に対する中央 Poisson 解が一意なので共変である。従って aβ→0 の列では F 一様上界を前提とする経路が破綻する。これは全方向 Hilbert–Schmidt ノルムへの障害であり、中央の運動方向だけを使う費用の発散を意味しない。幾何学的同定は紙上、Lean は成分和と仮定からの不等式の合成を担う。

## 5　同じ中央場での絶対値費用

M=g/d、H=‖Hess M‖op,∞、L=‖dM‖∞、D=E|∇_V V|。BMP_direction により

    E|V(VM)|≤H U+L D,    ‖VM‖₂≤L√U.

ここで ∇_V V=grad(|V|²/2) は V が勾配場のとき成立し、ゲージ不変スカラーの微分ゆえ純ゲージ方向を消す。全方向の F で D を抑え直すと前節の障害が戻る。左右に同じ多段構成を条件付き独立に施して 15/16 倍する。内部速度は中央だけの M,VM に作用しない。共通の片側費用上限と BMJ, BMH の加速度分解を使えば、L√U≤C、HU+LD≤J の下で BMP_joint により

    I_n≤1/60,   P≤1/30,   T_abs≤16J+(45/4)C.

この検査には p と h の大きな差の別々の絶対値上界も、F の一様上界も入らない。微分条件については同じ g,V による実評価が必要である。

### 代替経路　観測値の分布への射影（紙上）

Y=M(X₀) が区間上に正の滑らかな密度 p を持ち、h(y)=E[f|Y=y] とする。−divπ V=f を一変数試験で積分すれば、境界流束零の下で

    q(y)=E[VM|Y=y]=H(y)/p(y),    H(y)=∫_{s>y}h(s)p(s)ds.

H≥0。実際 f=M+(I−T)M/a、M は平均零、可逆性で二項目の上側積分は E[(M₀−M₁)(1_{M₀>y}−1_{M₁>y})]/(2a)≥0。ここで添字は時刻を表す。Y の Poincaré 定数が Cₚ なら一変数試験に対する Cauchy と双対性で ‖q‖₂≤√Cₚ。試験関数の導関数は区間内部の滑らかなコンパクト支持関数を含む。

もし VM=q(M) を満たす滑らかな場を同じ発散条件で選べて、p が単峰で H²/p が両端で零なら、E|V(VM)|≤3√Cₚ が従う。実際 q'=−h−q p'/p、(H²/p)'=−2hH−q²p'。最頻点の左右で別々に積分すると最頻点の境界項は非正となり ∫q²|p'|≤2∫|h|H≤2‖q‖₂。よって ∫|q q'|p≤3‖q‖₂。密度が多峰型なら谷の境界項を落とせない。条件付き平均 q と VM の一致は自動ではない。特に非連結な等位集合では成分ごとの流束が必要。補正して別の中央場を用いるときはその場で全 S_i を再計算する。近似式 V(VM)=s+e の L² 誤差は BMP_flux で保持する。

## 6　四方向と極限

BMP_axes は共通の反射 Hilbert 空間で四方向の差観測を第0方向と比較する。対角下界 m、距離二乗上界 r の下で和のノルム二乗は 16m−24r 以上。さらに異なる中心指標が同じ反射状態を保存する群作用で実現されれば、符号反転で異指標の交差項は零となる。同じ指標に属するものや異なる空間にあるものには適用できない。BMO_common への接続には共通状態、正の余裕、一様強圧性、極限の存在が必要。

## 7　検査の境界と次の課題

有限相関の代数、帯域に到達するまでの評価、初期ノルムの保持、直交和と料金、ゲージ方向の集計、費用条件と四方向の合成を Lean 宣言に分けた。実 Wilson の有限箱での二つの帯域構成は紙上。結合定数の選択と一様な物理極限は区別する。有理数検算は小さいモデルでの独立検査であり、Wilson 本体のシミュレーションではない。

次は中心荷の固有観測またはその有限近似を固定し、ℒ の実到達方向での S_i と W、同一 V での E|V(VM)| を評価する。物理時間と同じ n に対する R≥60、共通反射状態と非自明な連続極限は未証明。

## Lean 宣言と証拠

- [p4Q2PZ37BMP_center](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L71)
- [p4Q2PZ37BMP_trace](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L79)
- [p4Q2PZ37BMP_pick](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L84)
- [p4Q2PZ37BMP_strip](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L90)
- [p4Q2PZ37BMP_seed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L105)
- [p4Q2PZ37BMP_moments](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L112)
- [p4Q2PZ37BMP_interval](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L118)
- [p4Q2PZ37BMP_step](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L128)
- [p4Q2PZ37BMP_survive](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L143)
- [p4Q2PZ37BMP_hit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L158)
- [p4Q2PZ37BMP_mass](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L177)
- [p4Q2PZ37BMP_smooth](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L193)
- [p4Q2PZ37BMP_drop](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L202)
- [p4Q2PZ37BMP_normalize](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L207)
- [p4Q2PZ37BMP_shift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L221)
- [p4Q2PZ37BMP_orthogonal](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L231)
- [p4Q2PZ37BMP_harmonic](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L249)
- [p4Q2PZ37BMP_linear](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L267)
- [p4Q2PZ37BMP_defect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L284)
- [p4Q2PZ37BMP_time](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L293)
- [p4Q2PZ37BMP_cross](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L301)
- [p4Q2PZ37BMP_gauge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L305)
- [p4Q2PZ37BMP_floor](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L309)
- [p4Q2PZ37BMP_direction](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L317)
- [p4Q2PZ37BMP_flux](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L324)
- [p4Q2PZ37BMP_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L330)
- [p4Q2PZ37BMP_axes](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/623e6bc8b5b3f8d5e5309ad84c64a6dc8c0a65db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP.lean#L344)

[二つの独立実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53125085786) ・ [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8929) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53126682645)
