# PZ37BLU　Haar 角分布と時間方向の作用評価

BLT R3 正本 e698270b16bce353cba893371ef35df43f67000f からの追記。Lean で扱う部分は末尾の各宣言（接頭辞 p4Q2PZ37BLU_）に対応する。実格子上の幾何と一様性の議論は紙上での適用条件を併記する。

## 1　SU(2) の測度同定

半トレースを χ、正規化 Haar を DH とする。ν を (0,π] に制限した Lebesgue 測度に (2/π)sin²θ を掛けた測度とする。density と mass は任意の実関数の積分の書換えと確率質量を扱う。angular は −sin³θ F(cos θ) を微分した積分が零となることを示す。これで Z=χ と Z=cos θ が異なる確率空間で共通の公式

    E[(1−Z²)F′(Z)−3ZF(Z)] = 0

を満たす。実群側は BLT_stein から直接取得。moments は F=1 と F(x)=x^(n+1) に適用し m₁=0, (n+4)m_{n+2}=(n+1)m_n を導く。初期値 m₀=1 と合わせ両分布の積分は多項式で一致する。int, approx, tests はコンパクト区間の可積分性と一様近似により任意の連続実関数への拡張を行う。Haar は arccos を合成し有限測度の外延性を用いて

    (arccos ∘ χ)₊ DH = ν

を証明する。端点零の有無は密度の積分に影響しない。weighted は exp(tχ) による傾斜にも連続試験で直接使える。六ステープルについては BLO_radial の右移動後 t=β RadK(v) として、f と 1 の同じ重み付き積分の比を取ればよい。移動後の中心変数の法則であり、元の任意の外部軸への射影を同じ角分布とみなさない。

## 2　有限空間箱での正の基底状態の反復構成

BLT の時間辺積分核 k は対称で、有限コンパクト積群上 0<m≤k≤M。空間 Haar 確率を dx、K を積分作用素とする。次の構成では物理ギャップや長時間相関の下界を使わない。

    u₀=1,  a_n=∫Ku_n dx,  u_{n+1}=Ku_n/a_n.

各 a_n∈[m,M]、u_n∈[m/M,M/m]。未規格化の v_n=Kⁿ1、w_n=v_{n+1}/v_n に対し、w_{n+1}(x) は w_n を密度 k(x,y)v_n(y)/Kv_n(x) で平均したもの。この密度は ε=m/M の割合で共通の v_n/∫v_n を含む。従って値域の閉区間は入れ子となり、ratio の差の評価で幅は (1−ε)^n(M−m) 以下。ε=1 なら定数核で直ちに終了。共通極限 r≥m に w_n は一様収束し a_n=∫w_n u_n も同じ極限に収束する。

    ‖u_{n+1}−u_n‖∞ ≤ (M/m²)(M−m)(1−ε)^n.

総和可能なので h=lim u_n が存在し、正の上下界を保つ。ground がこの収束・一様正下界・優収束の入力から Kh=rh と BLT_transfer による定常可逆密度を与える。実際の支配関数は M²/m。h の L² 規格化は Markov 密度を変えない。正固有関数で割った Markov 作用素は上限ノルム縮小なので有界固有関数の固有値は絶対値 r 以下。非零 L² 固有関数は連続代表を持つ。実核の組立と反復収束は紙上、極限の同定は Lean。m/M を格子間の一様定数に流用してはいけない。

## 3　同一の交換場とゲージ共変性

基準面の場 V(x) は左乗算 exp(sξ_e)x_e の規約を使う。π=h²dx を規格化し、−div_π V=f、‖f‖₂=1 を課す。候補から f を作る場合は −div_π V をそのノルムで割り、V も同時に割る。零発散の場合は使えない。先に f を決める場合の平均零 Poisson 解は固定箱の存在だけである。

始点から時間 j への時間辺積を T_j（負方向は逆積）とする。時刻 j の空間辺の左生成元は α_j Ad(T_j⁻¹)ξ_e、時間辺には零。α₀=1, α_j=0 (|j|≥n)。ゲージ変換で T_j は g₀ T_j g_j⁻¹、ξ_e は Ad(g₀)ξ_e へ移る。transport は指数化した共役の恒等式と外部での単位元を Lean で示す。時間積の変換則は中間のゲージ因子が消えることによる。V が共変であること、生成元への微分、全経路上の流の構成は紙上。U をこの延長とすると基準面関数への作用は V、外部は固定、積 Haar 発散は div V のみ。j≠0 で係数は動かす辺自身に依存しない。

## 4　加速度場による一次差の除去

有限時間ブロックで固定端を条件付け、内部の対数重みを ℓ とする。d=div V+Uℓ。各生成元 ξ_e の係数微分を ζ_e=Vξ_e とし、同じ α,T で延長した場を W、基準面成分を W₀ とする。H は各点で係数を凍結した積群の測地線に沿う ℓ の二階微分。時間辺を動かさないので

    U²ℓ = H + Wℓ,
    E[d²] = −E[V div V + H + Wℓ],
    E[Wℓ + div W₀] = 0.

よって acceleration の積分恒等式で

    E[d²] = R − E H,   R=E[div W₀−V div V].

時間プラケットの一次差 (α_j−α_{j+1})χ(ζ XY⁻¹) は空間側の係数微分も合わせた Wℓ に含まれる。時間項だけが独立に零になるとは主張しない。固定端の重みには U,W が作用しない。基準面の Haar 不変フレームを X_i と書けば R の被積分関数は
    Σ_{ij} (X_i ξ_j)(X_j ξ_i) + Σ_{ij} ξ_j [X_i,X_j] ξ_i
となる。非可換な交換子を落とすと誤る。

時間方向の凍結二階微分は −β(α_j−α_{j+1})² |ξ_e|² χ(XY⁻¹)。β≥0, B=β EΣ_e |ξ_e|² と置くと時間費用は B Σ(Δα)² 以下。tent は両側テントで 2/n を与える。空間部分は各面四因子を微分し、逆辺は右から逆符号で動かす。四元数積のノルム乗法性で絶対値は β α_j² (Σ_{e∈p}|ξ_e|)² 以下、重複は出現ごとに数える。三空間次元の通常の周期箱なら各辺の面入射は四回で

    S=−E H_space ≤ 16 B Σ_j α_j² = 16B(2n²+1)/(3n).

これは無条件の粗い空間上界。R,S が正である必要はない。鋭い評価では各面の挿入生成元を同一始点へ輸送し、積の微分を二度取る。符号付き生成元を b_l とすると、ホロノミー P に対して
    H_p/β = χ(((Σ b_l)² + Σ_{l<k}[b_l,b_k]) P)
（α を b に含める）。従って平坦近傍では共変な周回和の二乗と、虚部にだけ結合する交換子を個別に見積もれる。仮に P=1 でも周回和が非零なら費用は残る。

## 5　境界 Fisher と独立な作用条件

固定境界 z と基準面 x への射影で E[−d|x,z]=f+b, b=−V log q(z|x)。E[b|x]=0 だから L=E b² に対し

    1+L ≤ E[d²] = R+S−E H_time ≤ R+S+2B/n.

action と join では 15n(R+S−1)+30B≤n を入力とする。これで L≤1/15。実際には E[d²] 自体が 16/15 以下なので、元の延長をそのまま使っても c=15/16 で
    η(c)=2c−c² E[d²] ≥15/16.
ここで E[f(−d)]=1。join は条件付き射影後のスコア f+b に BLT_same を適用する。元の場のスコアに対しては −d−f を残差として同じ BLT_same が適用可能。Poisson 補正なしで時間平均と交換を両立する道がある。

反例検討。テントの空間上界は n に比例する。n が a⁻¹ 程度で B が定数でも、この上界をそのまま代入して一様な合格は示せない。また一段 Fisher の発散を時間費用 2B/n だけで吸収する場合は B が a⁻¹ 程度でもあり得る。必要なのは空間費用の符号付き評価と R の同時制御。固定箱で十分大きい n を取れることから、許容物理時間での合格は従わない。

## 6　同一の未補正場から A,C,K を見積もる（紙上）

以下では係数を掛ける前の U を用いる。D₀=div V、e=d+f とすると P=E[·|X₀] について Pd=−f なので ‖e‖₂²=E[d²]−1≤1/15。BLT_cancel を M=PF, F=(1−r)Σ rʲ f(X_j), r=1/(1+a) に適用する。加速度場の全発散を d_W とすると点別に

    Ue = V D₀ + H + d_W − div W₀ + Vf.

従って ‖f‖∞≤C, c=15/16 のとき
    A=E|(cU)²M| ≤ c² { E|U²F| + 2‖UF‖₂/√15
      + C [ E|V D₀−div W₀+Vf| + E|H| + √E[d_W²] + 1/15 ] }.

d_W の二乗平均には第4節の同じ式を W に一度適用すればよい。三階の係数微分は R の交換子表示で避けられる。E|H| では時間部分は 2B/n 以下。空間部分の絶対値には第4節の面ごとの式を使える。符号付き平均の小ささだけでは絶対値平均まで抑えられない。U は |j|≥n を固定するので F の経路微分は有限和。u の未知の微分を右辺に持ち込んでいない。

規格化前の観測 g で |g|≤H₀, Var(g)≥σ²>0 なら C=2H₀/σ。BLS の一段損失と BLR の費用不等式の下で p≥1/4, K≤16A+(45/4)(2C+A)。ここで p は平均絶対応答。確率への変換は別評価である。例えば v²=E|(cU)M|²≤(2C+A)² の下で Cauchy–Schwarz により
    Pr(|(cU)M|≥1/8) ≥ 1/[64(2C+A)²].
右辺に現れる各量の実調整列に沿う一様制御は残る。

## 7　長時間 Gram と共通反射状態

外部固定から E[−cd|外部]=0。残差 1/4 以下と塔則で ‖Tⁿf‖≤1/4。BLT の両側定常鎖では時間面反射について F と M は同一の反射状態を定める。BLS_common の一段条件、5kna≤1 と 0<L₀≤qa≤k/16 を満たせば同じ観測の Gram 差に kL₀/8 の下界が出る。ここで L₀ は境界情報 L とは別の量。物理時間幅と作用予算を同時に満たす実列は未構成。強圧性を単一方向から推論すると直和反例がある。全真空直交方向の一様評価、斜め反射を含む共通状態、極限形式の稠密性と収束、非自明性と正の物理質量の同時証明は残る。C60 や DO η からの定数保存移送は使用しない。

## 独立検算

check.py は決定的な乱数列を使い、SU(2) の共役と時間・空間各300面の凍結二階微分を中央差分で検算した。最大絶対差は 8.39×10⁻⁷ 未満。テント64幅と正対称行列24個の各34段階の比の収縮は有理数で検算。円周の重み付き例4条件で加速度項の積分相殺を確認した。これらは式の検査で、実調整列における一様性の証拠には使わない。

## 認証済み宣言

- [p4Q2PZ37BLU_density](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L299)
- [p4Q2PZ37BLU_mass](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L311)
- [p4Q2PZ37BLU_angular](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L326)
- [p4Q2PZ37BLU_int](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L350)
- [p4Q2PZ37BLU_moments](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L359)
- [p4Q2PZ37BLU_approx](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L384)
- [p4Q2PZ37BLU_tests](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L396)
- [p4Q2PZ37BLU_Haar](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L445)
- [p4Q2PZ37BLU_weighted](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L471)
- [p4Q2PZ37BLU_transport](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L478)
- [p4Q2PZ37BLU_tent](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L490)
- [p4Q2PZ37BLU_acceleration](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L497)
- [p4Q2PZ37BLU_action](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L509)
- [p4Q2PZ37BLU_join](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L517)
- [p4Q2PZ37BLU_ratio](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L529)
- [p4Q2PZ37BLU_ground](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3587826fd6d6763c71626bbd00fc4db3977363dd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU.lean#L535)
