# BMF　Wilson 内部一辺の条件付き射影と補正場

[BME](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/7e01944de90355d6a8ff02ca05f5aa964257ae16/research/pz37bme/20270101/proof.md) の規格化を使う。有限周期空間箱、単位四元数、正規化指標 Re、等方 Wilson 面重み exp(β Re Uₚ)、β≥0、各作用面が同一の辺を二度含まない箱を考える。時間は端点のある n ステップの定常経路とする。無限時間定常鎖の有限区間を想定し、時間端点を周期的に同一視しない。有限時間トーラスへは条件付き密度と端点分布の再確認が要る。実測度上の構成・微分と幾何は紙上。Lean の対象は末尾に記す。

## 1　時間リンクを残した経路

一層の基底状態変換後の核を時間リンクも含めて p̃ と書く。有限箱で正の滑らかな不変基底状態を仮定する。経路積では基底状態の比が望遠相殺し、内部時刻の空間作用は前後の半分ずつから一回だけ入る。両端の空間配置 X₀,Xₙ を固定したとき、内部の空間辺と全時間リンクは積 Haar に対し通常の Wilson 重みを持つ。特に一辺 x の条件付き分布は

    ν_b(dx)=exp(⟨b,x⟩)dHaar(x)/Z(b),   x∈S³,   κ=|b|≤6β.

これは各面の他の三辺が固定され、乗算と反転が実直交線形変換であるため。時間リンク積分後の空間辺の条件付き分布にこの式を無検証で使わない。X₀,Xₙ 自身には作用しない。

滑らかな不変 f は平均零、分散1、始点で −divπ V=f。各始点を固定し s₀=−∂ᵥ log p̃(X₀,X₁,u₀) とする。有限箱で核を微分して積分すれば E[s₀|X₀,Xₙ]=h=−∂ᵥ log pⁿ(X₀,Xₙ)。これは片側の成分で f を足さない。BME の凍結試験から作った任意の加重和も、同じ端点への射影が c h なら使用できる。p̃ 上で上式を直接使えば c=1 で、未構成の長時間速度を必要としない。

## 2　非可換な逐次更新

Pⱼ を選んだ内部一辺以外を固定する条件付き期待とする。更新順はあらかじめ決める。時刻を丸ごと更新する場合にも射影の議論は同じだが、§4 の一辺微分評価は一辺だけに使う。

    sⱼ₊₁=Pⱼ sⱼ,   dⱼ=sⱼ−sⱼ₊₁,   Jⱼ=E dⱼ².

Pⱼ は自己随伴な冪等作用素で h を保つので

    ⟨sₘ,h⟩=⟨s₀,h⟩,   ‖sₘ‖²+Σ_{j<m} Jⱼ=‖s₀‖².

各段で現時点の残差を使うことが重要。異なる d が相互直交とは主張しない。反例として R² の e₁ 軸と (1,1) 軸への射影を順に (0,1) に作用させると、逐次の減少は1と0だが、初期値から別々に計算した減少の和は3/2。局所の中心化対照 d を使えば Jⱼ≥2⟨sⱼ,d⟩−‖d‖²。近似計算で条件付き平均の二乗誤差をそのまま減少分とすると過大評価になる。

端点に c h として射影される初期値について

    0≤‖‖h‖²sₘ−h‖² = Iₙ − Iₙ² (2c−‖sₘ‖²).

従って 2c−‖sₘ‖²≥30 は十分。BME で使った直交増分 zᵢ に対して s₀=Σ aᵢzᵢ とすれば、割り算を使わず

    Σ (2aᵢ−aᵢ²‖zᵢ‖²) + Σ Jⱼ ≥ 30

でよい。更新後の増分の直交性を要求しない。第一項の aᵢ=1/‖zᵢ‖² は正の段の逆数和。単独の規格化済みスコアなら更新後に改めて全体を正定数倍し、‖sₘ‖²≤1/30 で足りる。規格化済みスコアを倍率1のまま 2−‖sₘ‖²≥30 で検査するのは不可能。

全内部辺を一回ずつ巡回する場合、固定箱・固定端点で完全一巡の更新核は各 ν_b の密度下界から積 Haar の正の定数倍を支配する。有限個の辺と有界な作用から条件付き全体測度の正の定数倍も支配する。残りの核も条件付き全体測度を不変にするので、中心化成分は一巡で L² 収縮する。従って sₘ は端点への条件付き期待に収束する。収縮率は格子体積に対し極めて悪くてよい。これから Iₙ≤1/30 は出ない。Iₙ<1/30 なら有限回で十分という逆方向だけを得る。

## 3　実到達方向での明示的な減少

n≥2 とし、初期スコアを §1 のまま取る。時刻1の空間辺 yₑ は時間面で uₛ yₑ uₜ⁻¹ として一回現れる。始点微分のうち yₑ に依存するのは −β⟨vₑ,uₛ yₑ uₜ⁻¹⟩ のみ。従って最初の更新での条件付き減少は β² Var_{ν_b}⟨a,yₑ⟩、|a|=|vₑ| と厳密に書ける。

**一辺共分散の下界。** κ>0 で t=⟨b/κ,x⟩。軸に直交する単位座標 z について L=Δ+grad⟨b,x⟩·grad とすると Lz²=2−(8+2κt)z²。従って E z²≥1/(4+κ)。軸方向は −Lt=3t−κ(1−t²) なので

    E(1−t²)=Cov(t,3t−κ(1−t²))≤(3+2κ)Var(t).

最後は独立な二標本の差の積と Lipschitz 定数で従う。左辺は三つの横方向の二乗和。軸対称性と κ=0 の Haar 等方性から

    Cov_{ν_b}(x) ≥ 3 Id / ((4+κ)(3+2κ)).

同じ作用面を共有しない時刻1の辺集合では、残りを固定すれば条件付き独立でスコアは各辺の線形和。異なる時刻1の空間辺を同じ面に含むのは空間面だけ。方向ごとに分けると、同じ方向の競合は二つの横方向の最近接だけである。各横方向の周期を隣接点で異なる3色に塗り、二つの色の和を3で割った余りで組み合わせる。従って三方向で9色、全周期が偶数なら二部性で6色で足りる。Eπ|vₑ|² の総和が最大の色を一つ選べば、同じ V のまま

    ‖s₀‖²−‖sₘ‖² ≥ 3 β² Eπ|V|² / (9 (4+6β)(3+12β)).

m はその色の全辺を一回更新した時点。後続更新でも下界は維持される。色は観測と分布から固定しておき、実現した未来の値で選ばない。β→∞ で係数は 1/216 に近づく（偶数周期なら 1/144）。V の大きさや初期費用が調整列で制御されたという結論は出ない。同じ定数を各巡回ごとに足すこともできない。最初の更新後には線形依存が変わるためである。

### 到達速度と時間面欠損に応じた改善

さらに g(y)=⟨a,y⟩, |a|=|vₑ| とする。単位球面で Hess g=−g metric。§4 の Bochner 公式を g に使うと E(Lg)²≤3 E g²+(2+κ)E|grad g|²≤(3+κ)|a|²。部分積分と Cauchy–Schwarz により

    (|a|²−E g²)² ≤ Var(g) (3+κ)|a|².

始点 xₑ で vₑ は接ベクトル。y を整列させた y' に対し g²=⟨vₑ,y'−xₑ⟩²≤2|vₑ|²(1−⟨xₑ,y'⟩)。配置と辺を同時に平均し、R=Σ E|vₑ|²>0、D=Σ E[|vₑ|²(1−Re U_{time,e})] と置く。Cauchy–Schwarz で全辺の条件付き分散の総和を下から評価し、分散総和の最大の色を選べば

    減少量 ≥ β² (max(0,R−2D))² / (9(3+6β) R).

先の共分散下界も全辺総和に対して使えるので、分散総和最大の同一色で二下界の大きい方が成立する。D/R≤δ<1/2 のときは大きな β で βR に比例する。D は速度と欠損の積の平均であり、無重み欠損が小さいだけでは置き換えられない。例えば D≤(Σ E|vₑ|⁴)^{1/2}(Σ E(1−Re U_{time,e})²)^{1/2}。この評価には同じ V の四次が必要で、無関係な観測の四次は使えない。

## 4　一辺の実発散への復元と一様な微分評価

各 dⱼ は該当辺の条件付き平均零なので ν_b で −Lφ=dⱼ を平均零で解く。固定した他の変数の下で正の滑らかな密度とコンパクト性から Poincaré 不等式、BME_weak による弱解、楕円正則性を順に使う。勾配 w=grad φ は −div_ν w=dⱼ。全経路の負の発散もこの辺方向では同じ。従って初期スコアから各 w の負の発散を引くように、実際の内部速度に −w を加える。sₘ+Σ dⱼ=s₀ が成り立ち、端点の速度は不変。時間リンクを含む空間で構成したので、この復元には時間リンク積分後からの持ち上げは不要。

J=E dⱼ², R=E|grad φ|², H=Hess φ, V=⟨b,x⟩, T=grad V⊗grad φ, B=E[V|grad φ|²] とし、テンソルの内積とノルムは条件付き L²。単位 S³ の Ric=2g、Hess V=−Vg から積分 Bochner 公式は

    J=‖H‖²+2R+B.

ΔV=−3V と div_ν(|grad φ|² grad V) の積分零から 3B=‖T‖²+2⟨H,T⟩。よって

    3J = 2‖H‖²+6R+‖H+T‖²,
    9J = ‖3H+T‖²+18R+2‖T‖².

曲率項 2+V が負になる点を切り捨てずに平方完成した。各辺について R≤J/2, ‖H‖²≤3J/2, ‖T‖²≤9J/2。これらは β、箱、外部配置に依存しない。さらに E d²=E grad d·w から Var_ν d≤E|grad d|²/2 も従う。全体を平均して更新回数について和を取ると

    2Σ E|Hⱼ|² + 6Σ E|wⱼ|² ≤ 3(‖s₀‖²−‖sₘ‖²).

同じ辺の反復がある場合、合成場の二乗に移すには最大反復回数の因子が必要になり得る。一色一巡の相異なる辺なら速度成分の二乗は直接足せる。これは自己方向の微分についての評価で、混合微分は含まない。

外部変数の方向微分を δ とする。球面座標を固定すれば −Lδφ=δd+grad(δV)·w。右辺は微分した方程式から自動的に条件付き平均零であり、‖grad δV‖∞≤|δb| から

    ‖δw‖₂ ≤ (‖δd‖₂+|δb|‖w‖₂)/√2.

外部値が変わる依存性を残している。δd には条件付き密度の微分が必要。最初の色なら各射影の対象は一辺線形関数で、その中心化を微分しても定数項は勾配解に寄与しない。一般反復で δb が O(β) に増大する影響と同じ場での絶対値費用は未解決。

## 5　閉路から端点まで同一観測を維持する検査

SU(2) の四元数のユークリッド距離は左右不変で、反転も等長。向きを合わせて並べた ℓ 本の積の差は各辺距離の和以下。実部は1-Lipschitz であり、時間リンクを吸収した終点の閉路積の実部は不変。W をこの実部、σ²=Varπ W>0、f=(W−EπW)/σ とすれば

    σ² E|f(X₀)−f(X₁)|² ≤ 2ℓ Σ_{e∈γ} E[1−Re U_{time,e}].

辺は重複度を含む。Lean では左右不変距離の積の比較、有限和二乗、積分への移送を別々に示した。SU(2) の積 Haar での変数変換は紙上。k,a>0, 5ka≤1 に対し n=floor(1/(5ka))。n≥2 で §3 の明示式が使える。σ² を含む同じ f で始点発散を解き、以下を検査する。

1. ℓ Σ E[1−Re U_{time,e}] ≤ aσ²。
2. s₀ を §1 で取り、‖s₀‖²−Σ Jⱼ≤1/30。最初の独立な色については §3 の下界を使える。残りの各段では現在の sⱼ に対する条件付き共分散の双対下界を使える。
3. または §2 の直交増分と加重和で費用をさらに下げる。同一の f と V を維持する。

この手順は n 歩の混合定数や Fisher 情報を前提としない。一色の下界だけでは一般に不足する。特に低損失なら BMD §4 で ‖s₀‖²≥(1−a)²/(2a−a²)（0<a<1）。最初の明示減少は E|V|² に比例するだけで、増大する初期費用を十分に打ち消す保証はない。

複数の f 候補では同じ順序の射影がスコアの線形結合と可換。候補ごとに列を並べた Sⱼ の行列に Hⱼ=E Sⱼ* Sⱼ と書けば Hⱼ−Hⱼ₊₁=E(Sⱼ−Sⱼ₊₁)*(Sⱼ−Sⱼ₊₁) が正半定値。BME §4 の実対称な二形式の階数1還元で、A と Hₘ を同じ係数で評価する。異なる成分に別々の色を選んだ場合、成分間の交差項について上の行列等式は自動的には成り立たない。

## 6　共通反射表示への条件付き接続

更新順序を反射対応で左右同じに選び、始点を共有する両側で条件付き平均零を保てば、両側残差は中央条件付き独立で直交。中央 f の分散1と両側 1/30 から BMB_boundary により 16/15 を得る。局所場ごとの速度・自己微分評価には §4 を用いる。一方、BME_overlap と BMC_transfer を適用するには正の Gram 下界と共通反射表現での比較誤差消失が別途必要。単一方向の正下界は全方向の一様強圧性にならない。実調整列での同時予算、合成した場の混合微分と絶対値費用、非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

## 7　Lean の範囲と認証

sweep は任意順の自己随伴冪等作用素による二乗減少、local と cross は局所対照の下界と交差項、dual と endpoint は端点の双対十分条件。bochner, uniform, lift は積分 Bochner 等式と部分積分等式を入力した平方完成・上界・総和。pair は局所の二次式比較、product, loop, loss は左右不変距離の積と有限和、実測度上の一歩損失。response は弱形式からの応答評価、restore は各段の発散式を入力とした和の復元。これらは実 Wilson 測度で各入力が成立することを直接 Lean 証明したものではない。単位球面の幾何・一辺の分布と共分散下界・彩色・楕円解の存在は紙上導出。

- [p4Q2PZ37BMF_sweep](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L71)
- [p4Q2PZ37BMF_local](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L85)
- [p4Q2PZ37BMF_cross](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L92)
- [p4Q2PZ37BMF_dual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L98)
- [p4Q2PZ37BMF_endpoint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L110)
- [p4Q2PZ37BMF_bochner](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L127)
- [p4Q2PZ37BMF_uniform](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L138)
- [p4Q2PZ37BMF_lift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L147)
- [p4Q2PZ37BMF_pair](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L156)
- [p4Q2PZ37BMF_product](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L162)
- [p4Q2PZ37BMF_loop](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L177)
- [p4Q2PZ37BMF_loss](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L186)
- [p4Q2PZ37BMF_response](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L197)
- [p4Q2PZ37BMF_restore](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d1fe2b05c0aeeeccbfa3fa50a013bfab24f955f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF.lean#L208)

[初回診断](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8894) の restore で実線形写像を指定する型の前提が不足した。R2 は線形性が不要なため一般の写像として記述。該当箇所以外のソースが同一であることを初回のアーカイブと照合した。[R2](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8895) のワークフロー参照名も R14 に修正した。[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53074327509) で Lean MCP と直接 Lean が成功。14宣言の公理は Classical.choice, Quot.sound, propext の範囲。警告・エラー0。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8896) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53075411286) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53076099676) は同じ成果物を再利用し、再ビルドなし。

check.py の一辺積分は数値求積で、厳密区間評価ではない。周期彩色は各軸の長さ2から7まで、射影は有限確率空間。実調整列での観測結果と区別する。

## 8　BMG の対象

1. 単位四元数の一辺条件付き密度と横方向の分散評価を形式化。
2. 軸共分散の下界と到達速度で重み付けた時間面欠損を同じ場で評価。
3. 初回射影後の非線形残差を局所試験で再評価し、多巡回の正味減少を証明。
4. 同一観測の閉路分散・一歩損失・端点予算・時間幅を同時に検証。
5. 一辺 Poisson 解の外部方向微分と合成場の混合項を制御。
6. 実調整列で絶対値費用と正の長時間 Gram 下界を独立に導出。
7. 共通反射状態、全方向の一様強圧性、非自明な連続極限へ接続。
