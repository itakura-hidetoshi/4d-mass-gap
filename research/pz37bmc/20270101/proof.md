# BMC　有限段の輸送と同一観測での時間予算

[BMB §1–8](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3faee59d81035b52b3076825ff201f6a4c651761/research/pz37bmb/20270101/proof.md) の正規化。以下の実核、群、微分、スペクトル計算は紙上。末尾に Lean で検証した範囲を分けた。各箱で正の滑らかな基底状態と有限積 Haar 測度、同一のゲージ不変な低損失観測 f（平均零、分散1、一歩損失 ≤a）、−divπ V=f を前提とする。箱に一様な定数は仮定しない。

## 1　時間リンクと条件付き射影

時間リンク u を固定し終点の空間辺を Y'ₑ=uₛYₑuₜ⁻¹ に変える。通常の一層 Wilson 重み、正規化指標 χ、周期空間箱を用いる。Haar 不変性と空間作用・基底状態のゲージ不変性により Y' は u と独立になり、条件付き核は
     
    qₓ(y) ∝ exp(β Σₑ ⟨xₑ,yₑ⟩) b(y),   b=exp(−H/2)ψ.

ここで SU(2) を単位四元数とし内積は実4次元。元の時間リンク積分後の核は終点のゲージ平均。q は始点と終点の同時変換に共変なので T_q はゲージ平均 P と可換、T_p=T_q P。このため pⁿ の始点微分は qⁿ の微分の終点ゲージ平均で得られる。有限箱のコンパクト性と正値性で微分を交換できる。速度は始点に固定する。ゲージ平均前のスコア s に対し h=E[s|X₀,Z] が平均後のスコア。E sh=E h² より損失は E(s−h)²。従って q での上界が p に移る。下界の移送には不変な試験を使う。非不変な試験や加速度の絶対値にこの等式を流用しない。

## 2　実一層核で作る二つの行列

接ベクトル v を実4次元の各辺の接空間に埋め、Bₓv=−β Σₑ ⟨vₑ,yₑ−EₓYₑ⟩ とする。Aₓ=−div_q grad を平均零空間で考える。BMB の符号では L v=−grad Aₓ⁻¹Bₓv。滑らかな正密度と連結性から固定箱で逆がある。定数核には平均射影を加えて可逆化し、固定 Sobolev 空間 H^{s+2}→H^s で逆写像を微分すると始点依存も滑らか。等長な同時ゲージ変換には解の一意性を用いる。BMC_solver は必要な線形性と可換性を BLZ_lift から構成する。楕円正則性を Lean に含めていない。

    Fₓ=Bₓ*Bₓ,    Gₓ=Bₓ*Aₓ⁻¹Bₓ=Eₓ[L*L].

Haar 解は −Δφ₀=q Bv に対して W₀=−grad φ₀/q。重み付き解との差は q 発散零で、勾配との積分が零。従って G(v)=E|W₀|²−E|W₀−Lv|²。さらに任意の同じ発散を持つ線形試行場 U から、行列順序で

    G ≤ E U*U,    F(v)² ≤ G(v) β² E Σₑ (|vₑ|²−⟨vₑ,Yₑ⟩²).

後式は Bv を試験に使った部分積分と球面接射影。辺間の独立性は不要。特に G≤Id を示せば F≤β Id が従う（β=0 も可）。よって Qₓ(v)=β|v|² は ℒQ≤Q。逆に F(v)>β|v|² の方向が一つあれば、この等方的経路は失敗する。全関数の Poincaré 定数を小さくする必要はなく、3×辺数本の右辺だけを検査すればよい。G≤Id の実調整列上での成立は未確認。

より局所的には、正定値な既知の候補 D(y) に対して A_D=−div_q D⁻¹ grad を使い L_D=−D⁻¹ grad A_D⁻¹ B を選ぶ。上の直交分解を D 内積で行うと E L_D* D L_D=B*A_D⁻¹ B で、同じ発散を持つ全線形試行場中の最小行列。F≤D と B*A_D⁻¹ B≤D(x) が必要な一層検査となる。D を固定してから場を構成する。異なる D の場の費用を混ぜない。ゲージ共変性は軌道上の各点を結ぶ。固定配置で分解に使えるのはその安定化群だけである。

## 3　固定場の有限段判定と、場も選べる場合の逆向き構成

固定した L に対し ℒD=E L*D(Y)L、Fⱼ=ℒʲF。Qₘ=Σ_{j<m} Fⱼ なら ℒQₘ−Qₘ=Fₘ−F。m≥1 かつ Fₘ≤F なら Qₘ は支配形式。例として決定論的二状態交代、倍率 2 と 1/2、F=1 では一歩で 4 に増す点があるが F₂=F。倍率を両方2にすると正の支配形式は存在しない。これは線形更新の反例で、Wilson 核を表す例ではない。

**新しい有限段構成（紙上）。** 端点スコアの上界だけが必要なら、固定 L の全期間支配は省ける。ε>0 を固定し D₀=ε Id から

    Dᵣ₊₁(x)=Fₓ + Bₓ* A_{Dᵣ,x}⁻¹ Bₓ.

と帰納する。β>0 で非零速度なら Bv は全支持上で非定数。従って F は正定値で、固定箱・有限段ごとに逆が取れる。β=0 はスコア零。残り r+1 段の速度更新を L_{Dᵣ} にする。帰納的に

    Eπ Dₙ(V) = Σ_{i<n} Jᵢ + ε E |vₙ|².

最終速度は未減衰速度で、実際の場では αₙ=0。各段の直交最小性から、同じ発散制約を満たす過去適合的な速度更新での右辺の最小値となる。現在の配置と速度を条件付けてから最小化するので履歴依存でも下回れない。対象は等配分での試行費用であり、端点 Fisher 自体の最小化と混同しない。上界には正則化を外す必要がない。この再帰は目標相関やギャップを使わずに定まり、固定場の Qₙ とは一般に異なる。必要な検査は

    30 Eπ Dₙ(V) ≤ n²,   5kna ≤ 1.

F と B と条件付き楕円作用素だけを用いた独立の検査式。実列上の数値不等式は未証明。特に、最小値が大きいときに Fisher 下界とは言えない。

## 4　予算と反証条件

一般の固定更新でも aJᵢ+Pᵢ₊₁≤M+Pᵢ なら aΣJᵢ≤nM+P₀−Pₙ。P₀−Pₙ≤nR、M>0、R≥0、5k(30(M+R)+a)≤1 のとき n=ceil(30(M+R)/a) で両予算が閉じる。BMC_joint はこの条件を使う。P を J の累積から逆算すれば負担が移るだけなので、独立な P または §3 の直接計算を要する。

BMA_predict より 31‖Tⁿ f‖²≤1 が必要。可逆収縮に対し λ↦λ^{2n} の凸性、一歩損失≤a、0<a<1 より

    31(1−a)^{2n} ≤ 1,   k ≤ −2 log(1−a)/(5a log 31).

従って a→0 で固定 k>2/(5 log 31) の枝は不可能。BLZ の例の k=1/160 は排除されない。k が自由かつ n で変わる場合はこの極限結論を適用しない。さらに同じ f で Eπ[V·grad(Tf)]=⟨f,Tf⟩。条件付き中心化試験 f(Y)−Tf(X) により (1−a)²≤J₀(2a−a²)。一様上界 aJ₀≤M を要求する経路では liminf M≥1/2。これは総和だけを使う経路の各段には課さない。

## 5　同一場の微分費用、共通状態

上の再帰で作った具体的速度について、経路方向微分は
     
    δvᵢ₊₁ = Lᵢ δvᵢ + (∇₁Lᵢ[αᵢvᵢ]+∇₂Lᵢ[αᵢ₊₁vᵢ₊₁])vᵢ.

左自明化した速度成分を使う。各段の D の配置依存も ∇L に含める。逆の微分は −A⁻¹(δA)A⁻¹（平均射影込み）。二項の L² ノルムを足し、第一項は δvᵢ が現在までで可測なので Gᵢ≤Id なら非増加。第二項は Hölder により各積の三因子の L⁶ ノルムの積で抑える。これらの段和の一様評価は別途必要。A=h²−W·V のとき絶対値費用は 1/30+(E|W|²+E|V|²)/2 以下（BMC_cost はスカラー積版）。射影後の h で未射影の微分項を評価しない。

比較されたエネルギーと Gram が mG≤H+D、固定 j で D→0 を満たせば BMC_transfer で二重極限に正下界が移る。例えば同一線形空間の反射形式で比較ベクトル u,v がともにノルム≤C、差≤δ なら二乗差≤2Cδ。各方向で共通の正定値極限形式を構成し、真空直交稠密部分の全ベクトルで同じ m を得る必要がある。一方向の正下界からは導けない。共通状態・全方向の強圧性・非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

## 6　同じ f を保つ始点の最適化と棄却検査（紙上）

§3 では始点の V も選べる。n を時間予算内の正整数に固定し、Dₙ も固定した後で
     
    Aπ,D = −divπ Dₙ⁻¹ grad,   V* = Dₙ⁻¹ grad Aπ,D⁻¹ f.

とする。−divπ V*=f。任意の同じ発散の V について
     
    Eπ Dₙ(V) = ⟨f,Aπ,D⁻¹ f⟩ + Eπ Dₙ(V−V*).

従って同じ観測 f のままで、§3 の正則化等配分証明が可能である必要十分条件は 30⟨f,Aπ,D⁻¹ f⟩≤n²。V* は一般に通常の勾配場でなく、BMB_gradient をそのまま適用しない。F 対称性から Dₙ は同時ゲージ共変で V* も共変。正則化 ε>0 は固定。これを元の端点条件との同値とはしない。

実装上は n≤floor(1/(5ka)) を列挙し、同じ不変部分空間で一歩の I−T と Aπ,D⁻¹ の二形式を保持する。具体的には平均零の滑らかな不変直交族 e₁,…,e_d で
     
    Uᵢⱼ=⟨eᵢ,(I−T)eⱼ⟩,   Zᵢⱼ=⟨eᵢ,Aπ,D⁻¹eⱼ⟩.

実単位ベクトル c で cᵀUc≤a, 30cᵀZc≤n² を同時に検査する。二つの最小固有値を別々に取るのは無効。有限次元では X≥0, tr X=1, tr UX≤a のもとで tr ZX を最小化しても緩和の損失はない。実対称行列の極点の階数 r≥2 と仮定すると、像上の対称摂動空間は r(r+1)/2≥3 次元。tr と tr U の二条件を消す非零摂動が取れ、小さい両符号で正半定値を保ち極点に反する。空でなければコンパクト性から最適極点があり、X=ccᵀ に戻る。観測の三次・四次や加速度制約を追加した緩和にはこの議論は使えない。得た c で同じ場の三次・四次を再評価する。有限族で失敗しても全空間の否定はできない。

逆に任意の滑らかな試験 g に対して
     
    ⟨f,g⟩² ≤ ⟨f,Aπ,D⁻¹f⟩ Eπ ⟨grad g,Dₙ⁻¹ grad g⟩.

この右辺の第一因子を n²/30 に置いた不等式の破れは、当該 n, ε, f の試行経路を棄却する。一方、上界の証明には正確な発散を持つ試行場が使える。射影した Galerkin 解の逆形式の値だけでは一般に下界なので上界に使わない。長時間の相関を仮定せず、局所核と一歩損失のみから始める手順である。

## 7　Lean で確認した範囲と認証

solver は抽象的な強圧性の下での線形逆と可換性。score と loss は二次モーメントとテスト等式の下での積分恒等式・上下界。form と block は関数上の線形作用素についての望遠和と支配関数の存在で、二次形式性は紙上で ℒ の定義から得る。amortize, trial, joint は蓄積量による総費用、直交増分の試行上界、整数時間の同時選択。cost は積型の加速度項の評価。transfer は比較誤差が固定 j で消えるときの条件付き極限移送。§2 の実群上の評価、§3 の可変更新、§4 のスペクトルによる棄却、§6 の最適化は紙上であり、この10定理に含めていない。

- [p4Q2PZ37BMC_solver](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L71)
- [p4Q2PZ37BMC_score](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L93)
- [p4Q2PZ37BMC_loss](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L106)
- [p4Q2PZ37BMC_form](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L114)
- [p4Q2PZ37BMC_block](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L121)
- [p4Q2PZ37BMC_amortize](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L134)
- [p4Q2PZ37BMC_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L143)
- [p4Q2PZ37BMC_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L166)
- [p4Q2PZ37BMC_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L182)
- [p4Q2PZ37BMC_transfer](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fb5001bf696e388b626f47a77006bfef73c42e7b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC.lean#L197)

[失敗したR1](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8887) の積分書換えと不要な3操作を命題を保って修正。[R2](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8888) の [二つのrunner](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53058762192) で Lean MCP・直接 Lean が成功。10宣言の公理は Classical.choice, Quot.sound, propext。警告・エラーは0件。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8889) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53060021453) と統合前照合12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53060736124) は同じ成果物を再利用。証明を再ビルドしていない。

check.py は有限次元重み付き最小化、球面接射影、有理数の予算を検算する。乱数の行列例は実 Wilson 列の証明ではない。次は有限箱で不変な試験族に対して §6 の同時条件を検査し、発散残差を補正した上界と双対下界で挟む。特に同じ f と V* のまま BMA の色固定モーメントと §5 の微分費用を確認する。
