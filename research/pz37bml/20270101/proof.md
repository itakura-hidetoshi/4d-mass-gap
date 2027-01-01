# BML　終端利得の積分、平行辺と方向別の再帰

[BMK R2](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/010fe4d9b772f99b23bf02df734f357a7e67334b/research/pz37bmk/20270101/proof.md) の定常可逆 Wilson 核 T、正の滑らかな基底状態、時間リンクを残した一歩の条件付き積分を用いる。空間は三次元周期箱で各周期≥2、各正方向辺を区別し、面内の辺の重複はない。SU(2) は単位四元数、計量は単位球。t は速度料金の逆数。実測度の同定、格子の彩色、微分と正則性は紙上の議論であり、各 Lean 宣言の入力と区別する。

## 1　平行辺の分類

x は現在の空間配置、y は次の空間配置、u は時間リンク。始点接ベクトル z に対し X=Σₑ⟨zₑ,uᵢ yₑ uⱼ⁻¹⟩、σ=−β(X−EₓX)。y と uᵢ 以外のリンクを固定すると X=定数+⟨bᵢ,uᵢ⟩。e:i→j の係数は zₑ uⱼ yₑ⁻¹。逆向き e′:j→i の係数は conjugate(zₑ′) uⱼ yₑ′。これは実四元数内積の左右等長性と共役から従う。

周期2でこの対が uⱼ の全値について相殺するには両速度ノルムが等しい。両者零なら自明。共通ノルムで割り a=zₑ/|zₑ|, c=−conjugate(zₑ′)/|zₑ′|, b=yₑ⁻¹, d=yₑ′ とすると a v b=c v d が全 v で成立する条件は

    c⁻¹a=d b⁻¹ かつ c⁻¹a が群の中心に属すること。

BML_parallel は任意の距離付き群についてこの同値を証明する。単位四元数では i と j の両方との可換性から虚部が零なので中心は ±1。従って一つの符号 ε=±1 について a=εc, yₑ′=ε yₑ⁻¹。例えば xₑ=xₑ′=yₑ=yₑ′=1, zₑ=zₑ′=i では相殺する。特定の一つの v で零という条件はこれより弱い。

## 2　接射影から終端利得へ

単位ベクトル x,y∈ℝ⁴ について BML_row, trace は

    tr((I−xxᵀ)(I−yyᵀ))=2+⟨x,y⟩²≥2

の行展開と下界を扱う。BMK §2 の一辺指数傾斜は κ≤6β。軸分散 v、横分散 z₀ の 1≤(4+κ)z₀, 3z₀≤(3+2κ)v を入力し、BML_axis は軸・横成分に対する勾配二乗平均≤(3+2κ)分散を導く。この評価は定数と線形項の和に限定する。

Z=|z|²、A=β² Σᵢ E|Proj_{uᵢ⊥} bᵢ|² とする。時間リンクの頂点を3彩色する。各周期を3彩色して色を足し mod 3 を取ればよく、2色のときも空色を補う。同色内では条件付き密度は積で X は加法的。Π_c を色の条件付き平均、d_c=Π_cσ−σ、J=Σ‖d_c‖² とすると A≤(3+12β)J。平均はまず x,y を固定する。BML_variance は条件付き中心化した直交成分を足す際のヒルベルト空間の評価である。

色ごとの勾配場を負の発散 d_c で解く。BMK §2 の一辺 Bochner と条件付き積の分解から、料金 L=Σ E|v_c|²/t は t≥1 で 2L≤J。実際に足す場は (2/7)Σ v_c。三つの速度は異なる成分を動かし、発散には交差項がある。BML_three, discount で ⟨σ,Σd_c⟩=−J を使うと、残差二乗と速度料金の和 P は

    P ≤ S−(2/7)J,    S=Eσ².

各空間周期≥3 なら i の隣接点を高々2組の独立集合に分けられる。組の外を固定して bᵢ を展開し、独立な uⱼ ごとの共分散を加える。横方向の共分散下界と上記の射影により一辺あたり 2|zₑ|²/(4+6β) 以上。2組を平均し両端を数えると 2β²Z≤(4+6β)A。BML_uniform, integrate はこの比較と上の A,J,P の関係を入力して β≥1 で

    (2/525) Z ≤ S−P

とその積分を証明する。これは費用差であり無補正の S に対する割合ではない。実測度で比較の入力を組み立てる全過程は未形式化。

### 周期2を含む空間箱への拡張（紙上）

y を固定し続けると §1 の相殺がある。ここでは x と z だけを固定し、y,u の平均後に A を下から押さえる。定常鎖を一段だけ余分に延長し、y の次の空間配置と次の時間リンクも条件に入れる。二つの規格化遷移核を掛けると中間時刻で基底状態の因子が消え、y の空間作用は一面分となる。従って y の各正方向辺の条件付き密度は四つの空間面と二つの時間面からなる指数傾斜で κ≤6β。過去の x に対する接方向 z は固定されている。

i に入射する6本の y 辺を方向ごとに3組に分ける。ある一方向で i から出る辺と i に入る辺は、周期2でも別の正方向辺である。両者は同じ作用面に属さない。空間面の同方向二辺は別の軸に沿ってずれ、時間面は y の辺を一つしか含まない。組の外の y、全 u、次の時間リンクと空間配置を固定すれば二辺の条件付き分布は積。bᵢ の各寄与は yₑ またはその共役に固定四元数を左右から掛けたもので、|zₑ| 倍の直交写像。uᵢ の接射影はこの条件下で固定されている。従って再び一辺あたり 2|zₑ|²/(4+6β) が使える。三つの下界を平均し、両端を数え、塔則で余分な層を積分して

    (4/3)β² Z ≤ (4+6β)A,   S−P ≥ (4/1575)Z    (β,t≥1).

ここで S,P,A は y も平均する。後者は BML_uniform を (2/3)Z に適用してもよい。未来の追加層は下界の積分にだけ用い、補正場は x,z,y,u の関数のままである。周期1では同一面内の辺の重複があり適用しない。周期2で y 固定の正下界を主張しない。

## 3　符号付き曲率と行列制御

始点の各空間辺で zₑ=aₑxₑ とし、a は虚四元数の列。出力の整列座標 Yₑ=uᵢyₑuⱼ⁻¹ に W_b(Y)ₑ=bₑYₑ を施し、時間リンクは前段では固定する。b は整列前の出力を参照せず現在の配置と速度から選ぶ。実際の空間速度は wₑ=uᵢ⁻¹ bₑuᵢ yₑ。BMK の単一係数に代えて b の全成分を自由にする。

C(a)=β EₓΣ|aₑ|²⟨xₑ,Yₑ⟩、h(a)=Hess log Zₓ(z,z) と書く。ここで Zₓ は分配関数。混合項は

    ⟨σ(a),D W_b⟩=−⟨B a,b⟩,    ⟨B a,b⟩=β EₓΣ⟨aₑxₑ,bₑYₑ⟩.

各辺の Eₓ[Yₑ xₑ⁻¹]=r+v （実部 r と虚部 v）で B a=β(r a+v×a)。従って ⟨B a,a⟩=C(a) だが B の歪対称部分を捨てられない。二次元の例 D₀=2I, a=(1,0), B a=(1,1) では b∥a の最良減少1/2 に対し全方向では1。これは行列例で実測値ではない。

終端の3色補正は入力速度に線形で、P₁ は二次形式。Q₁=P₁−h。BMK の符号付き Ward 等式を入力 b で使う。次段 Q を整列前の速度 w に適用し、正定値行列 D₀ を次で定める。

    ⟨b,D₀ b⟩=C(b)−Eₓ Hess Φᵧ(w,w)+Eₓ Qⱼ₋₁,y(w)+|b|²/t
              =‖D W_b‖²+Eₓ Pⱼ₋₁,y(w)+|b|²/t.

Φ は空間作用の対数。h の中間項は同じ w で相殺した。D₀≥I/t なので u=D₀⁻¹B a は一意、有限箱では滑らか。gauge 作用の下での共変性は BMK_equiv の一意性から従う。BML_matrix の平方完成により

    Qⱼ(a)=C(a)−⟨B a,u⟩,
    過剰費用=⟨b−u,D₀(b−u)⟩.

この再帰は上の許容クラスでの最小値を与える。BMJ の全出力場を用いる最小値には上界を与える。終端を同一にすれば BMK のスカラー方策以下である。BML_barrier により p(a)−2Qⱼ(a)≤K の判定は

    ∀ b,  K−p(a)+2C(a)+2⟨b,D₀ b⟩−4⟨B a,b⟩ ≥ 0

と同値。p(a)=Hess Φₓ(z,z)。特に K=k|a|² にして全 a に課すとブロック行列の半正定値性に帰着する。到達した方向だけを評価するならその a に制限できる。D₀ の下界を入れると保守的な十分条件になる。

## 4　逆算した観測の判定

ここだけ B=(I−T)/a、a は格子幅。滑らかな平均零の不変 g≠0、d=‖g+Bg‖、f=(g+Bg)/d とする。BML_same は同じ g の mᵢ=⟨g,Bⁱg⟩ に対する m₂+m₃≤m₀+m₁ から、BMK_moments, BMJ_response, BMJ_reverse を用いて d>0、⟨g/d,f⟩≥1/2、⟨f,Bf⟩≤1 に必要な規格化前の三不等式を与える。BMK_time の n 段と組み合わせる。V はこの f に対し −divπ V=f を満たす勾配場とする。

有限試行族の同時判定には基底 gᵢ ごとに Vᵢ を規格化前の (I+B)gᵢ から解き、線形結合の後に d で割る。P と Q の二次形式評価は同じ係数で行える。Hess g の作用素上界や dg の一様上界は二次形式とみなさず、三角不等式または直接計算を使う。係数選択だけでは仮定の同時成立は出ない。

## 5　終端から始点への移送と近似誤差

終端固定の旧方策を最終段直前まで実行したときの時刻 i の入力速度二乗平均を Uᵢ とする。旧費用 Pᵢ と解放後の費用 Qᵢ はこの節ではどちらも残る期待費用。新方策は旧方策を最後の一段まで再利用可能なので、旧方策の到達分布に沿い Pᵢ−Qᵢ≥Pᵢ₊₁−Qᵢ₊₁。最終段番号 N=n−1 における差は §2 の γU_N 以上。周期≥3 で γ=2/525。BML_pass, reach, window で Uᵢ−Uᵢ₊₁≤Lᵢ のとき

    P₀≤1/30+γ(U₀−Σ_{i<N}Lᵢ)  ⇒  30Q₀≤1.

周期2を含む場合は速度二乗と減少上界をともに 2/3 倍して使う。速度方向が実際に残ることを確かめるため、各段で b=D₀⁻¹B a に対して

    |b|² ≥ |B a|²/‖D₀‖² ≥ β² Σₑ rₑ²|aₑ|²/‖D₀‖²

を使える。さらに任意の b に対し |a|²−|b|²=2⟨a,a−b⟩−|a−b|² なので、差の近似に負の項を残せる。B a=0 なら最小点 b=0 で後段の利得は始点まで届かない。

近似解 b の残差 ρ=D₀b−B a に対し BML_error が過剰費用≤t‖ρ‖² を与える。係数が正確なとき、候補値からこの項を引けば最小値の下界、候補値自体が上界。次段の行列を上下から挟む場合、下側行列には別途正の強圧定数が要る。上側を逐次近似する場合は BMJ_residual の実行分布上の誤差を足す。同一誤差を二度足さない。積分誤差の保証がなければ数値評価を厳密上界とはしない。

### 行列の最小特異値に依存しない到達検査（紙上）

N=n−1≥1、旧方策の片側残差 e、R=‖Tᴺ f‖>0 とする。Y=(Tᴺ f)(X_N)/R−R f(X₀) の二乗平均は 1−R²。BMG の部分積分により ⟨e,Y⟩=−R+E⟨z_N,∇Y⟩。旧費用の独立な上界 M₀≥P₀ があれば

    √U_N ‖∇Y‖₂ ≥ R−√(M₀(1−R²)).

右辺には R の代わりに R₀=(1−a)ᴺ を使える。自己共役縮小と一歩損失に対する偶数冪の Jensen 下界による。空間時刻当たりの正方向辺数を E₀ とし、0<a<1 とする。一歩スコアの全成分の二乗平均の和は x ごとに β²E₀ 以下。実際、各辺で Yₑ の接射影の二乗が1以下であり、中心化で二乗平均は増えない。Tᴺ f の微分を一歩核に作用させ、出力側を Tᴺ⁻¹ f として Cauchy と定常性を使うと ‖∇Y‖₂²≤β²E₀/R₀²。従って

    P_new ≤ M₀−γ R₀² [max(0,R₀−√(M₀(1−R₀²)))]²/(β² E₀).

右辺が 1/30 以下なら旧費用から合格を判定できる。最終の残差や長時間 Gram 下界をこの式の入力にしていない。ただし体積が増えると改善は消え得るし、R₀ が小さければ零になる。したがってこの到達検査単独では一様な改善を結論できない。

## 6　同じ場の絶対値費用

初期の V に戻り、h,p,q はそれぞれ E Hess log Z(V,V), E Hess Φ(V,V), E Qₙ(V)。P=h+q は料金込み費用。U=E|V|², F=E|∇V|²。BMK で F=1−2U+p+2h。BML_cost は同じ値 q の上下界 lo≤q≤hi を用い

    30(h+hi)≤1,   p−2lo≤K

を同時に課す。BMK_cost の条件下で 30P≤1 と同じ補正場の絶対値費用

    [16(H R²+L R√(16/15+K))+(45/4)L R]/d

以下が得られる。H=‖Hess g‖∞, L=‖dg‖∞, U≤R²。これらの定数の一様性は実調整列で未確認。上界だけでは p−2q を制御できない。実行した行列方策の費用と別方策の曲率評価を混用しない。

## 7　四方向の合成

BMI_jensen と BMK_norm の仮定下で、方向ごとの差ベクトル xᵢ の二乗ノルム下界を g とする。同じ実 Hilbert 空間に移せて方向対の距離二乗が δ 以下なら ⟨xᵢ,xⱼ⟩≥g−δ/2。BML_axes は BMK_axes により δ<8g/3 で四方向の和が非零と示す。閾値は鋭い。正四面体 (1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1) は g=3,δ=8 で和が零。極限で使うには 16g−6δ に一様な正の余裕を要する。共通反射状態の構成、全方向の一様強圧性、非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

## 検算と次段階 BMM

check.py は四元数群の平行辺判定4096例、接射影576組、正定値行列の平方完成と近似誤差3125例、境界正四面体等を有理数で確認する。実調整列の測定値ではない。

1. 二段核の中間基底状態の相殺と条件付き積分の実測度上の形式化。
2. 平行辺を含む平均後の 4/1575 の下界と一辺の逆評価の統合。
3. 混合行列の歪対称部分と空間作用の符号付き相殺の実格子評価。
4. 同一観測による三次モーメントと微分費用の同時検証。
5. 到達速度の二乗平均下界と誤差込みの行列再帰で1/30を独立に達成する。
6. 到達方向でのブロック行列の半正定値性から絶対値費用を一様評価する。
7. 四方向の共通実現と距離二乗の一様な余裕、強圧性、非自明な連続極限。

## Lean と認証

- [p4Q2PZ37BML_parallel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L71)
- [p4Q2PZ37BML_row](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L94)
- [p4Q2PZ37BML_trace](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L112)
- [p4Q2PZ37BML_axis](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L123)
- [p4Q2PZ37BML_variance](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L131)
- [p4Q2PZ37BML_three](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L137)
- [p4Q2PZ37BML_discount](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L147)
- [p4Q2PZ37BML_uniform](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L155)
- [p4Q2PZ37BML_matrix](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L167)
- [p4Q2PZ37BML_barrier](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L175)
- [p4Q2PZ37BML_error](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L188)
- [p4Q2PZ37BML_pass](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L196)
- [p4Q2PZ37BML_reach](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L209)
- [p4Q2PZ37BML_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L218)
- [p4Q2PZ37BML_same](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L227)
- [p4Q2PZ37BML_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L238)
- [p4Q2PZ37BML_axes](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L249)
- [p4Q2PZ37BML_integrate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b9f7fd994d10bafb39add596e3302e716ced0988/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML.lean#L262)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8914) の[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53104975128) で Lean MCP と直接 Lean が成功。公理は Classical.choice, Quot.sound, propext の範囲。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8915) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53106056167) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53106673964) は同じ成果物を再利用し、再ビルドなし。
