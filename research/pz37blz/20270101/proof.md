# BLZ　中央時刻を固定した交換場と端点の Fisher 情報

## 1　局所場を棄却する条件

[BLYH §4](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/94d18bbcbf20740758f59c4f8476fe87123be979/research/pz37blyh/20270101/proof.md) の記法で、π に関して −divπ V=f、平均零、E f²=1。可逆な二時刻の g=f(Y), ρ=E fg, R=1−ρ²>0, h=Tf−ρ f とする。両端で同じ関数 V を使う。負の発散スコア d,e と中心化試験 ψ=(f−g)²−2(1−ρ) に部分積分すると、E[f Vf]=E[f³]/2 と対称性から

    ⟨d+e,ψ⟩=4E[(f−Tf)Vf]=2(1−ρ)E f³−4E[h Vf],
    ⟨f+g,ψ⟩=2(1−ρ)E f³−2E[f²h].

W=(1+ρ)(d+e)−(f+g) とすると BLZ_cubic は上の二式から

    ⟨W,ψ⟩=2ρ(1−ρ)E f³+2E[f²h]−4(1+ρ)E[h Vf]

を導く。BLY_even, odd の積 R²Δ=(R+‖W‖²)(R+Vodd) と Vodd≥0 を使い、BLZ_test は 31R‖ψ‖²<225⟨W,ψ⟩² なら Δ>(16/15)² を証明する。‖ψ‖²=E(f−g)⁴−4(1−ρ)²。ゼロ分散ならこの厳密不等式は成立しない。固有観測以外で h の項を省けない。独立同分布の対を N 個集め、f,d,e を各々和の 1/√N 倍にすると、中心化と独立性から J,C,ρ,Δ は不変。三次モーメントの減少だけでは障害を回避できない。相関する辺への拡張には交差項が必要。

## 2　内部補正で達成できる下限（紙上）

滑らかな正の密度を持つ有限積コンパクト連結群上の定常可逆 Markov 鎖を考える。中央 X、両端 Z±、内部 Y。中央の場 V(X) を固定し、両端では零。中央のみを動かす負の発散を f+r とする。内部の負の発散は (X,Z±) 条件付き平均が零。よって内部補正で変わらない射影は

    E[r|X,Z±]=l+h,  l=−Vₓ log pₙ(Z−|X),  h=−Vₓ log pₙ(Z+|X).

pₙ は Haar 基準の n 歩核。密度を積分して微分すれば得られる。中央を条件に左右独立かつ各平均零なので、内積 ⟨l,h⟩=0。Iₙ=E h² とすれば全スコアの最小二乗ノルムは 1+2Iₙ。達成には次の構成を使う。内部の Haar 基準条件付き密度を p とし、w=r−l−h とする。各ファイバー上で −Δφ=pw を Haar 平均零の解で解く。右辺積分は零。コンパクト連結多様体上の Laplace 作用素の定数直交部分での逆と楕円正則性により滑らか。逆作用素はパラメータに依存せず、微分後も適用できる。∇φ/p の負の条件付き発散は w なのでこの場を引く。内部が空なら w=0。等長ゲージ作用で密度と右辺が整合すれば解の一意性で共変。p の一様正下界も補正場の一様微分評価もここからは得られない。

BLZ_lift は BLS_poisson の強圧性と作用素表示から全単射性を導く抽象部分。BLZ_bridge は像に w が入る場合の直交分解、BLZ_trial は BLS_best による有限次元試行空間での改善。楕円正則性や Wilson 条件付き密度そのものの形式化は含まない。

**逆向きの検査**　ρₙ=E[f(X)f(Z+)] とおく。端点のみの関数に対して全発散の積分は零だから、⟨h,f(Z+)−Tⁿf(X)⟩=−ρₙ。従って

    ρₙ² ≤ Iₙ (1−‖Tⁿf‖²) ≤ Iₙ (1−ρₙ²).

2Iₙ≤1/15 には 31ρₙ²≤1 が必要。標準 Gaussian AR(1) と f(x)=x, V=1 では等号。一般には一観測の相関の小ささから Fisher 上界は出ない。目標の長時間混合を先に仮定して上界を証明する循環を避ける。

## 3　SU(2) 回転模型での具体的な回避（紙上と Lean の境界）

BLYH と同じ単位三球の Haar 鎖、核 exp(β x·y)/Z、β≥4。f=2x₀、V=∇f/3、−div V=f、E|V|²=1/3。A=V(X)X⁻¹ とおく。中央から距離 j の点 y を exp(t(1−j/n)A)y に動かす。中央以外では A がその点に依存しないため Haar 発散零。全体の流れにする場合は A を中央の解に沿って更新する。一次微分にはこの初速だけで足りる。

BLZ_edge の群恒等式で相対積に入る回転は隣接係数の差 1/n のみ。各半鎖で外向きの増分 y新 y旧⁻¹ は中央を条件に独立で中心関数 exp(βχ)/Z に従う。符号を含めた一辺スコアを z/n と書く。虚四元数部の対称性と BLT_stein に F=exp(βχ) を使った βE(1−χ²)=3ρ（ρ=Eχ）により

    E[z|過去]=0,   E[z²|過去]=β²|A|² E(1−χ²)/3=βρ|A|².

したがって左右の和 l,h は直交し、E l²=E h²=nβρ/3。ここでは l,h は射影前の和である。BLZ_walk と taper は直交増分および分散条件から

    ‖(l+h)/n‖² ≤ 2β/(3n) ≤ 1/30,    n=⌈20β⌉

を与える。BLZ_window は BLYH_mass, mean を用い a=3/(2β), k=1/160 で 1−ρ≤a, 5kna≤1 を証明する。β→∞ で na→30。BLYH の Δ≥5/4 は各時刻で V(y) を使うクラスの制約であり、今回の中央依存場には適用できない。確率モデルからの直交増分の導出は紙上。

中央観測 u=(I+(I−T)/a)⁻¹f=c f は c=a/(a+1−ρ)∈[1/2,1]。Vu=c(4−f²)/3, V²u=−2fc(4−f²)/9。BLZ_response はこれらの式の点別上界 4/3, 16/9 を証明。E Vu=c、従って P(Vu≥1/8)≥(1/2−1/8)/(4/3−1/8)=9/29。中央関数なので内部補正による変化はない。これは未スケールの応答。全経路のスコア微分には別途評価を要する。

## 4　実 Wilson 有限箱の符号付き費用（紙上）

時間方向に開いた有限区間、端点因子を許し、時間リンクを固定したまま BLV_path で中央の左速度を輸送する。各空間辺 e の速度を Aₑ とし、時間ゲージの座標で αⱼ=1−|j|/n を掛ける。時間ゲージはこの区間上の変数変換にのみ用いる。閉時間方向のホロノミーを零とは置かない。水平な初期速度の選択は BLW_split による。ゲージ不変関数の微分は保存されるが、射影で所定の発散を保存するには別途証明が要る。ゲージ不変な π に対する不変ポテンシャルの勾配なら軌道に直交する。

全空間変数の場を D、負の対数密度を H、スコアを Z=−div D+DH とする。閉多様体の部分積分で E Z²=E[D Z]。積群の Levi-Civita 接続で div(∇_D D)=D(div D)+tr((∇D)²)+Ric(D,D) を使うと

    E Z² = E[tr((∇D)²)+Ric(D,D)+Hess H(D,D)].

∇_D D の発散と一次作用が期待値で消える。中央以外の速度は中央と時間リンクだけに依存し、自己ブロックは Killing 場。微分行列はブロック三角、各非中央ブロックの tr と Ric の和は両側不変計量で零。従って幾何項 R は中央の E[tr((∇V)²)+2|V|²]。この等式は絶対値を取る前に限る。混合ゲージ項は BLW_mixed と ward の加速度込みの等式で扱う。異なる場を混ぜる場合や加速度を落とした場合に同じ消去はできない。

時間面 Hessian は相対回転で βχ|Aₑ|²/n²、両側和は 2B/n 以下、B=βE∑|Aₑ|²。空間面の符号付き Hessian を S とすれば Q≤R+S+2B/n。例えば各面の辺に沿う積の二階微分を展開し、単位四元数の積のノルムから絶対値を β(∑面内 |Aₑ|)² で抑える。三空間次元で各辺の入射が4以下なので

    S ≤ 16 B ∑ αⱼ² = 16 B (2n²+1)/(3n).

これは真の一様 s を得るには粗すぎる。B が 1/a 程度なら右辺は n/a 程度。従って r,s,b への独立な十分入力は中央の微分二乗、aβE∑|Aₑ|²、BLW_space の共変周回和と曲率・四次モーメントの組。最後の量が層当たり O(a) になることは未証明。回転模型では R=1（Hess f=−f g から）、S=0、aB=1/2 と独立に計算できる。実格子での同値な主張をしない。

## 5　同一場の応答、長時間 Gram と反射

別の十分条件として全残差 b=d+e を実際の同じ測度で測り、30‖d‖²≤1、20‖e‖≤1 とする。BLZ_error は三角不等式から 1+‖b‖²≤16/15。比較測度で計算した d の分散を移すには密度比較などが必要。BLZ_joint は BLX_joint 経由で部分積分、尾部、2C+A≤M などの下で p≥1/4, 64PM²≥1, K≤28M。BLZ_gram は BLX_gram の射影・時間発展・尺度条件の下で予測ノルム≤1/4 と二次式の下界を与える。両定理を用いるときは同一の観測と場を選ぶ。BLY_reflection の共通状態と一様強圧性をこの一方向の結論から導けない。C60 や DO η から核・測度・微分を保存する写像は指定されておらず数値定数を移送しない。

次は実時間核の条件付きスコアの分散を、空間層の相関を保つ試行補正で評価する。実調整列での一様費用、共通反射状態、非自明な極限と正の物理質量ギャップは未解決。

## 6　空間項を一層の検査に戻す方法（紙上、追加）

時間面の輸送を残した定常可逆表示で、一歩の各辺の等長輸送を U、中央速度の二乗テンソルを F=V⊗V、左自明化した空間作用の Hessian を Hₛ とする。行列値の一歩作用素を

    (𝒯G)(x)=E[U*G(X₁)U | X₀=x]

と定める。時間リンクを含む遷移が Markov 合成し、逆遷移で U が逆になると仮定する。Hilbert–Schmidt 内積の L² で Jensen と定常性により縮小。左右同じ核で

    S = ∑_{j=0}^n wⱼ ⟨F,𝒯ʲHₛ⟩,  w₀=1,  wⱼ=2(1−j/n)²  (j≥1).

片側の時間リンクを積分したスカラー核を 𝒯 に代用すると一般に成立しない。ここで具体的な試行テンソル G を選び E₀=Hₛ−G+𝒯G と置く。部分和を取らず直接差を移すと

    ∑ wⱼ 𝒯ʲ(I−𝒯)G = G + ∑_{j=1}^n (wⱼ−wⱼ₋₁)𝒯ʲG.

右辺の係数の絶対値和は 1+|w₁−1|+w₁≤4。ゆえに

    S ≤ 4‖F‖₂‖G‖₂ + n‖F‖₂‖E₀‖₂.

特に ‖F‖₂‖G‖₂≤c、‖F‖₂‖E₀‖₂≤d a、na≥t₀>0 なら s=d+4c/t₀。G は一層の試行入力でよい。R≤E‖∇V‖²+2E|V|²、aB=aβE|V|² と組み合わせると、長時間の相関下界を前提にせず検査可能。‖F‖₂=(E|V|⁴)^(1/2)。これは条件の還元であり、良い G と V の一様構成を含まない。

**障害**　𝒯 は恒等行列場を固定する。固定成分 Hfix に対して E₀ の固定成分も Hfix。従って 𝒯 の形式逆を無条件に使えない。固定成分を分けて ⟨F,Hfix⟩∑wⱼ を正確に残し、残部にだけ上の差分を使うこともできる。固定成分が正で大きければ、絶対値評価では費用を閉じられない。これは輸送された場の制約であり、§2 の内部補正を禁じるものではない。

## 7　認証した宣言と参照先

[別 runner による検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53037603270)、[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8880)、[統合前の検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53038983388)。個々の仮定は下記定理文で確認できる。

- [p4Q2PZ37BLZ_cubic](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L82)
- [p4Q2PZ37BLZ_test](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L90)
- [p4Q2PZ37BLZ_lift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L105)
- [p4Q2PZ37BLZ_bridge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L120)
- [p4Q2PZ37BLZ_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L134)
- [p4Q2PZ37BLZ_edge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L141)
- [p4Q2PZ37BLZ_walk](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L147)
- [p4Q2PZ37BLZ_taper](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L157)
- [p4Q2PZ37BLZ_error](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L166)
- [p4Q2PZ37BLZ_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L174)
- [p4Q2PZ37BLZ_response](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L186)
- [p4Q2PZ37BLZ_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L195)
- [p4Q2PZ37BLZ_gram](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0321b54a06387d973a148662325233b08a3fe44c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ.lean#L206)

## 次段階 BMA

1. 実二時刻分布における三次モーメント・非固有成分・四次差の同時評価。
2. 中央と両端の条件付き発散の像、Poisson 補正とゲージ共変性の Lean 化。
3. 31ρₙ²≤1 の必要条件を一般の予測ノルムへ強化。
4. 時間輸送の二乗テンソル作用素、固定成分、符号付き空間和の Lean 化。
5. 同一の低損失観測に対する実 Wilson 列の V,G の構成と r,s,b の独立評価。
6. 補正後の同一交換場で応答、絶対値加速度費用、K を評価。
7. 長時間 Gram の全方向評価、共通反射状態、強圧性と連続極限への接続。

[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53039915489) は統合前の成果物を引き継ぎ、再ビルドせず import 確認に成功した。認証対象は上記13宣言。紙上の補題は別に区別した。
