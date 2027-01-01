# BMG　非線形残差の再評価と複数巡回の正味減少

[BMF](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a481343f75bbb4eeeda4b80d045590790068a034/research/pz37bmf/20270101/proof.md) の単位四元数、正規化 Haar、等方 Wilson 面重み exp(β Re Uₚ)、有限周期空間箱と正の滑らかな基底状態を引き継ぐ。時間は定常鎖から切り出した n 段の区間。両端空間配置を固定し、内部空間辺と全時間リンクを変数とする。各作用面で同じ辺の重複は除く。実測度・微分と極限の議論は紙上であり、Lean で検証した含意は §7 に示す。

## 1　初回の一辺とその限界

BMF の時間リンクを残す表示では、内部一辺 x の条件付き分布は ν_b∝exp(⟨b,x⟩) Haar、κ=|b|≤6β。単位球 S³ で軸座標 t と横方向単位座標 z₀ を用いる。z=E z₀², v=Var(t) とし、L=Δ+grad⟨b,x⟩·grad を用いる。E L(z₀²)=0 から 1≤(4+κ)z。−Lt=3t−κ(1−t²) の Lipschitz 定数と独立二標本の差を使い 3z≤(3+2κ)v。BMG_axis は両固有値の共通下界 3/((4+κ)(3+2κ)) を導く。κ=0 では Haar 対称性から各 1/4。

始点の不変観測 f に対し −divπ V=f、R=Σ E|Vₑ|²>0。時間リンクで整列した y' と始点 x の不一致で重み付けした D=Σ E |Vₑ|²(1−⟨xₑ,y'ₑ⟩) を用いる。BMF §3 の接射影の平均総和 A は R−2D≤A。全辺それぞれを初期スコアで単独評価した条件付き減少の和を J とすれば β² A²≤(3+6β)RJ。BMG_defect は 2D≤R で J≥β²(R−2D)²/((3+6β)R) を与える。n≥2 の最初の内部空間層では初期スコアが線形なので最大色はこの 1/9 以上（偶数周期なら 1/6）。D は V に依存し、無重み時間面平均への置き換えは不可。

一般の射影後は一辺への線形性が消える。例えば Haar 上で s=x₁²−1/4 はすべての線形試験と直交するが、分散は 1/16。さらに二辺で s=x₁y₁ なら一辺ずつの初期減少を足すと二重計上になる。以下は現在の s で同時更新する色を単位とする。

## 2　色ごとの非線形検査

四方向の辺を方向別に分け、各辺と直交する三つの格子座標を各々3色で彩色し、その和を mod 3 で取る。時間座標は区間、空間座標は周期。全空間周期が偶数なら mod 2 が使える。同一面の同方向二辺は横座標一つで隣接するため、色数 M は12以下（偶数なら8以下）。境界で凍結した辺は除く。補集合を固定すると各色の条件付き分布は一辺分布の積になる。M は体積・時間幅に依存しない。

現在の実スコア s に対し、P_c は色 c 全体を積分する直交射影、L_c はその色の条件付き拡散生成子の和。固定箱で s は滑らかでよい。b_c=−L_c s は P_c b_c=0。色ごとに

    A_c=⟨s,b_c⟩=E|∇_c s|²,   B_c=‖b_c‖²,
    J_c=‖s−P_c s‖² ≥ 2t A_c−t² B_c   (t∈ℝ).

最後の不等式は平方完成。t は一つの実数で足りる。B_c=0 なら A_c=0。非線形でも変化のある色の勾配は正の二乗平均を持つ。B_c の評価では同じ色内の異なる辺の混合 Hessian を捨てない。H_c=E‖Hess_cc s‖² とおくと積 Bochner 公式から

    B_c = H_c + 2 A_c + Σ_{e∈c} E[⟨b_e,x_e⟩ |∇_e s|²]
        ≤ H_c+(2+6β) A_c.

さらに H_c を自己方向 H と混合方向 X（順序付き）に分けると BMF の平方完成を各辺に適用して 2H+3X+6A_c≤3B_c。これは BMG_block の入力になる。上界と下界を取り違えない。

## 3　正味減少の下界

一巡の先頭に、実際の減少 J_c が最大の色を選ぶ。BMG_select によりこの一色 j はすべての t について同時に

    M J_j ≥ 2t A−t² B,    A=Σ A_c,   B=Σ B_c

を満たす。実装では J_c の最大化の代わりに共通の t を先に固定し、双対式最大の色を選んでもその t については十分。いずれも全体の期待値で順番を決める。実現した未来の配置によって射影を選ぶと端点への条件付き期待保存が失われ得る。残りの色は任意の固定順に一度ずつ処理する。

B>0 なら t=A/B として一巡の減少は少なくとも

    A²/(M B) ≥ A²/[M (Σ H_c + (2+6β) A)].

一巡の減少は初回の一辺減少を繰り返し足した量ではない。各巡回 r の先頭の sᵣ から Aᵣ, Bᵣ を再計算すると、全巡回後のスコア s_final について

    ‖s₀‖²−‖s_final‖² ≥ Σ_{Bᵣ>0} Aᵣ²/(M Bᵣ)
                       ≥ (Σ Aᵣ)²/(M Σ Bᵣ).

後者は Σ Bᵣ>0 で用いる。同じ t を全巡回に使っても後者が出る。分母零なら全色で勾配零、正密度の連結な内部積上で s は端点関数でありそれ以上の改善はない。逆に s が端点関数に達していない限り、有限箱で一巡の正味減少は厳密に正。正というだけでは一様な減少率は出ない。Aᵣ が任意に小さくなり得るためである。

BMG_joint への接続では、巡回全体を一つの冪等射影とはみなさない。実際の全更新を並べ、各巡回の先頭だけに Aᵣ,Bᵣ を割り当て、それ以外の更新は A=B=0 で評価する。全更新の実測減少を BMF_sweep で足す。色数を固定して空の色を恒等射影として補ってよい。

## 4　同じ観測での三条件

滑らかな平均零・分散1の同一 f に対し、初期片側スコア s₀=−∂_{V(X₀)}log p̃(X₀,X₁,u₀) を使う。端点スコア h=−∂_{V(X₀)}log pⁿ(X₀,Xₙ) は s₀ の端点射影。P_c は h を固定する。BME の同じ始点を保つ加重試行を用いる場合も同じ端点射影を確認してから規格化する。

1. 物理時間 k,a>0, 5ka≤1 で n=floor(1/(5ka))≥1 を取る。初回の内部空間層の評価を使うなら n≥2。時間予算は丸めだけで閉じる。
2. 長さ ℓ の向き付き閉路の指標 W の分散 σ²>0 とし f=(W−EπW)/σ。時間リンクを吸収しても W は不変。BMF_product, loop, loss の左右等長性と積分から ℓ Σ E(1−Re U_time,e)≤aσ² なら ‖f(X₀)−f(X₁)‖²≤2a。重複辺を多重度つきで数える。
3. 同じ f で始点 V を固定し §3 を計算する。U=‖s₀‖²−(ΣAᵣ)²/(MΣBᵣ) とおけば Iₙ≤U。U≤1/30 が十分条件。Lean の双対式に入れるときは s を30倍し、A,B を900倍して c=30 とする。30≤60−900U と U≤1/30 は同値。直接 Iₙ を測って順序を決めない。

**有限次元での実行可能な同時検査。** 固定した色順の各更新 j において、その時点のスコアに対し選んだ色だけで Aⱼ,Bⱼ を計算する場合、Jⱼ≥2tⱼAⱼ−tⱼ²Bⱼ。ここには M の損失がない。不変な正規直交観測族を固定し、始点の弱解を線形に取る。順序と係数 tⱼ を全候補に共通に固定するとスコアは観測係数に線形。したがって初期費用行列から Σ(2tⱼAⱼ−tⱼ²Bⱼ) の対応行列を引いた Q は全係数について最終 Gram の上界である。Aⱼ は勾配の Gram、Bⱼ は生成子像の Gram。定数 tⱼ は近似選択でも有効。分母を含む行列の形式的な割り算はしない。一歩損失行列 L として実測の対称形または閉路比較で得た二次形式上界を用い、

    X≥0, tr X=1, tr(LX)≤a のもとで tr(QX) を最小化する。

BMC §6 の実対称摂動による階数1還元で、非空なら最適解の一つを X=ccᵀ とできる。値≤1/30 なら同じ c で三条件を満たす。測定後に係数ごとに異なる順序を選び、その結果を行列として混合することはできない。最初の明示下界を別途足すなら同じ更新を二度数えず、後続の量はその更新後から再計算する。

**反証方向。** BMA_predict の必要条件 31‖Tⁿf‖²≤1 と一歩損失から 31(1−a)^{2n}≤1 が必要（0<a<1）。これに反すれば同一観測では不可能。これを満たしても十分ではない。一方 U>1/30 は選んだ下界が足りないだけである。上の判定に時間 n の予測減衰や一様ギャップは仮定しない。実調整列の σ²、時間面欠損、Aᵣ、Bᵣ の一様な同時評価はなお必要である。

## 5　実補正場の合成費用

各色射影の差 d=s−P_c s に対して、色内の条件付き積測度で −L_c φ=d を平均零で解く。BMF と同様に固定箱のコンパクト性と BME_weak を使用。w=∇_c φ は指定の負の発散を持つ。§2 の下界を φ に適用すると

    2 E|Hess_diag φ|² + 3 E|Hess_off φ|² + 6 E|w|² ≤ 3 E d².

色内の異なる辺間の微分も含めて全段の右辺の和が 3(‖s₀‖²−‖s_final‖²) になる。色外の微分を含むとは主張しない。外部の単位方向 δ に沿い、固定色の生成子を微分すると

    −L_c δφ = δd + Σ_{e∈c} ⟨grad ⟨δb_e,x_e⟩, w_e⟩.

同じ不等式から ‖δw‖₂≤(‖δd‖₂+|δb| ‖w‖₂)/√2 が外部値ごとの条件付きノルムで成立。δd には条件付き密度の微分が含まれる。Wilson 面の各辺は他の高々18個の辺出現と結ばれ、個々の三辺積の偏微分ノルムは高々1。行・列和から |δb|≤18β|δ|。体積に依存しないが β 依存は消えない。反復回数を無視して合成速度の二乗を各更新の二乗和と同一視しない。BMG_sum で最大反復数の因子を入れる。

**別の構成。** 色外混合項も見積もるため内部全変数の生成子 L と B=−L を使う。両端を固定して全内部変数を微分する。実速度に −t grad s を加えたスコアは s−t Bs。BMG_update は減少 2t⟨s,Bs⟩−t²‖Bs‖² を与える。ここで色別 B_c の和と ‖Bs‖² は一般に異なる。より安定な方法として r+tBr=s, t>0 を解く。固定箱で質量項付き弱解と楕円正則性を使い、補正は −t grad r。端点射影を保ち、

    Δ=‖s‖²−‖r‖²=2t E|grad r|²+t²‖Br‖².

全内部変数の対数密度の Hessian の作用素ノルムは24β以下。各面の四つの変数における二次微分は速度ノルムの和の二乗に β を掛けて抑え、各辺高々6面を数える。積球面の Ric=2g と積分 Bochner 公式から E|Hess r|²≤‖Br‖²+24β E|grad r|²。よって BMG_cost により

    t² E(|grad r|²+|Hess r|²) ≤ (1+t(24β+1)/2) Δ.

この構成では内部の全混合項を含む。t(24β+1) の有界性で一段の係数を制御できるが、大きい初期費用や多数段の合成の一様制御までは出ない。色更新とは別の場なので費用を取り替えない。

### 局所更新の到達時間に関する必要条件

補正が始点に近い領域にしか届かないときには、減少量を正確に積算しても目標を満たせない。時刻 ℓ≤n の空間配置と始点を一切動かさない更新だけを行い、§4 の一層初期スコアから始めるとする。時間リンクは動かしてよい。条件付き射影では始点と X_ℓ の試験関数が毎回固定され、発散補正でもその試験との積分が零。従って最終残差 s について

    E[s|X₀]=0,     E[s f(X_ℓ)]=−⟨f,T^ℓ f⟩=−ρ_ℓ.

第二式は初期の一層微分を T^{ℓ−1}f に作用させ、始点の発散で積分する。よって f(X_ℓ)−ρ_ℓ f(X₀) を試験に使うと ρ_ℓ²≤‖s‖²(1−ρ_ℓ²)。従って ‖s‖²≤1/30 には 31ρ_ℓ²≤1 が必要。さらに BMA_predict と同じく R=‖T^ℓ f‖>0 の場合 y=(T^ℓ f)(X_ℓ)/R を用いる。可逆性から E[s y]=−R, E[f(X₀)y]=R, E y²=1。従って y−R f(X₀) で 31‖T^ℓ f‖²≤1 が必要で、R=0 なら自明。0<a<1 かつ一歩損失≤a では λ↦λ^{2ℓ} の凸性から ‖T^ℓ f‖²≥(1−a)^{2ℓ}。奇数 ℓ でも T の正半定値性を追加する必要はない。従って

    ℓ ≥ log(31)/(−2 log(1−a)).

これは長時間混合を前提としない棄却検査。目標は最終残差の二乗上界による証明であり、Iₙ そのものの不可能性ではない。

Wilson の局所性により一層初期スコアは X₀,X₁,u₀ だけに依存する。現在の依存が空間時刻 r と時間リンク u_{r−1} までなら、独立な一色の更新で新しく依存するのは高々 X_{r+1},uᵣ まで。それより遠い辺は現在の関数に出現せず、同色の他の辺と作用面を共有しないので同時更新しても寄与しない。よって m 巡、各巡 M 色までなら有効な更新は高々空間時刻 mM まで。mM+1≤n なら ℓ=mM+1 が未更新の試験になる。このため a→0 の低損失列で、固定巡回数の局所更新だけで一様に残差を 1/30 以下にすることはできない。時間をまたぐ初期速度場、全内部の陰的解、あるいは a に応じて増える巡回数はこの制限の外にある。

### 長い時間区間に届く試行を一つの場として評価する方法

全内部の正作用素 B=−L に対し r=p(B)s₀, p(λ)=1+Σ_{j=1}^d cⱼλʲ とする。固定箱の滑らかな関数なら有限回の作用が定義できる。内部発散の像の和なので端点射影は不変。具体的には補正速度 Σ cⱼ grad B^{j−1}s₀ の負の発散が r−s₀。μⱼ=⟨s₀,Bʲs₀⟩ とすると最小二乗費用は

    μ₀−bᵀG⁺b,     bᵢ=μᵢ,   Gᵢⱼ=μᵢ₊ⱼ,     1≤i,j≤d.

G は Gram、核に沿う一次係数は零なので擬逆で足りる。ただし B も局所微分であり、一回で到達する時刻は高々一つ。低次多項式が上の制約を自動的に消すことはない。対照的に (I+tB)⁻¹ は全内部で解く。複数の t>0 に対し rⱼ=(I+tⱼB)⁻¹s₀ を作り、Σ cⱼ=1 のもとで ‖Σ cⱼrⱼ‖² を最小化する。合成補正場は −Σ cⱼtⱼ grad rⱼ。同じ係数のまま §5 の二乗費用の平方根を |cⱼ| 倍して足すことで、符号の相殺を過大評価せず合成場の微分上界も得る。これは具体的な有限試行であり、一様小費用の証明ではない。

## 6　長時間 Gram と極限の境界

同じ補正場で s²−wu というスカラー絶対値費用なら、30 E s²≤1、E w²+E u²≤2C の下で E|s²−wu|≤C+1/30（BMG_absolute）。多成分内積では点ごとの Young 不等式を用いる。両側を始点条件付きで独立に組み、各側の条件付き平均零を保つと BMB_boundary の 16/15 が得られる。実経路の微分に始点方向も入る場合、内部 Hessian からその項を推論しない。同一場の残る費用、正の Gram 下界、共通反射表示の構成が必要。比較が取れれば BME_overlap と BMC_transfer の誤差極限が使える。全方向の強圧性、非自明な連続極限、正の物理質量ギャップは未証明。

## 7　Lean・検算と範囲

axis と defect は一辺積分と接射影の不等式を入力した下界、local と select は再評価した局所試験と最大色の存在、nonlinear と collect は一巡・複数巡回の下界、joint は射影保持・局所検査・閉路比較・時間幅を入力とする三条件。update と implicit は線形更新の費用恒等式、cost と block は Bochner 比較からの上界、mixed は弱微分のスカラー評価、sum と absolute は合成・絶対値評価。実 Wilson 分布上での微分・積分、彩色、測度の構成と実調整列上での仮定の成立はこれらの Lean 宣言の結論ではない。

- [p4Q2PZ37BMG_axis](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L71)
- [p4Q2PZ37BMG_defect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L84)
- [p4Q2PZ37BMG_local](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L92)
- [p4Q2PZ37BMG_select](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L99)
- [p4Q2PZ37BMG_nonlinear](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L117)
- [p4Q2PZ37BMG_collect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L129)
- [p4Q2PZ37BMG_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L144)
- [p4Q2PZ37BMG_update](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L165)
- [p4Q2PZ37BMG_implicit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L174)
- [p4Q2PZ37BMG_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L182)
- [p4Q2PZ37BMG_block](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L188)
- [p4Q2PZ37BMG_mixed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L194)
- [p4Q2PZ37BMG_sum](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L203)
- [p4Q2PZ37BMG_absolute](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e5324ffcc449996fcec1f3ebd979b12d69d6a9cb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG.lean#L210)

[初回診断](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8897) の collect で総和を明示し、分母の H+0×A を簡約した。14命題を維持した。[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8898) の[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53078396843) で Lean MCP と直接 Lean が成功。14宣言の公理は Classical.choice, Quot.sound, propext の範囲。警告・エラー0。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8899) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53079313836) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53080082857) は同じ成果物を再利用し、再ビルドなし。

check.py は有限状態の二色の更新、非可換反例、球面の数値積分、Gaussian 鎖の厳密有理数による到達時刻の下界を検算する。有限状態の例は実格子のデータではなく、求積値は厳密区間ではない。

## 8　BMH の課題

1. 各色の積 Haar と非線形試験の弱積分公式を形式化する。
2. 固定順の各更新での試験と最大色法を同じ残差で比較する。
3. 各巡回の勾配・混合 Hessian の総和を一歩の作用と初期データから制御する。
4. 実不変観測族に対する時間面欠損と残差 Gram の同時判定を閉じる。
5. 全内部 resolvent と色別 Poisson 解で外部微分・反復回数の損失を抑える。
6. 同一場の絶対値費用と正の長時間 Gram 下界を実調整列上で検証する。
7. 共通反射状態、全方向の強圧性と非自明な連続極限を構成する。
