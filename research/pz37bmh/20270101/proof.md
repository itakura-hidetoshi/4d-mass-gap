# BMH　全内部レゾルベントの到達範囲、同じ場の費用と長時間差

[BMG R2](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/cfbc1cbc87aae1200963f65c7f4ba5fa299fc527/research/pz37bmg/20270101/proof.md) の有限箱を使う。単位四元数の積、各面で辺の重複がない Wilson 重み exp(β Re Uₚ)、正の滑らかな基底状態による定常可逆遷移 T と定常分布 π を取る。時間リンクは積分前のまま残す。f は滑らかなゲージ不変観測で平均零、二乗平均1。中央場 V は −divπ V=f を満たす。固定箱では重み付き Poisson 解の勾配を使える。ゲージ作用は等長で測度を保つので平均零解の一意性から共変。以下の群と微分、スペクトル表示の議論は紙上。Lean が扱う入力を各節に記す。

## 1　積 Haar と非線形試験

BMG の彩色で同色の辺は面を共有しない。外部を固定し、色の密度を積 Haar に対し p とする。各辺の三つの単位左不変微分 D に対し、任意の滑らかな s,φ で D(pφ Ds) の積分は零。これは一辺の右移動による積分不変性を微分したもので、固定箱ではコンパクト性から微分交換できる。ゆえに F=−φ D(p Ds), G=p Dφ Ds の一辺積分は一致する。BMH_fiber は外部重みを含めた両辺の可積分性と一辺等式から積測度の弱公式を導く。全辺・三方向を加えれば −L_c の形式。φ を残差の非線形関数にしてよい。Haar の微分恒等式自体や実測度の同定はこの宣言の入力。

## 2　固定順と最大色

一巡開始を s、j 回後を y、次を z=P y とする。直交性より ‖y−z‖²=‖y‖²−‖z‖²。三角不等式と重み付き平方完成により

    ‖s−z‖² ≤ (j+1)(‖s‖²−‖z‖²).

初期値 j=0 から BMH_fixed を帰納適用する。P s は初期値の最近点で ‖s−P s‖²≤‖s−P y‖²。以降もノルムは増えないので BMH_compare から、M 色を一巡した最終値 z* に対し

    max_c ‖s−P_c s‖² ≤ M(‖s‖²−‖z*‖²).

BMG_select と合わせて固定順でも初期双対試験の総和を M² で割った下界が得られる。最大色先行なら M。最大色先行が最終的にも最適とは言えない。例えば s=(1,0)、二直線の角度を 30°,60° とすると一巡後の二乗は 30° 先行で9/16、60° 先行で3/16。三色で 0°,60°,−45° なら最大色60°を先に 0°,−45° と続けて 1/32、0°,60°,−45° の順では cos²(105°)/4 < 1/32 となる。

## 3　総費用

内部全体で B=−div grad、または各段で使う色の B_c を選び、一定 t>0 で sᵢ₊₁+tBᵢsᵢ₊₁=sᵢ。Sᵢ=‖sᵢ‖², Aᵢ=‖grad sᵢ₊₁‖², Bᵢ' = ‖Bᵢsᵢ₊₁‖²、Hᵢ はこの変数群の Hessian の二乗平均。BMG_implicit と積分 Bochner により BMH_steps が

    Σ t²(Hᵢ+Aᵢ) ≤ (1+t(K+1)/2)(S₀−Sₙ)

を与える。K=24β、色内なら 6β が使える。全内部では異色間の混合項も含む。これは各段費用の和であり、合成速度の二乗には交差項がある。以下では全内部を一度解く。

## 4　同一観測と試行誤差

s=−V log p̃(X₀,X₁,u₀) は一層スコア、h は両端への射影。D は内部の負の発散、G は勾配、B=DG。r+tBr=s とし、試行 w は内部にのみ置き e=s−Dw とする。符号に注意し、実際に加える場は −tGr。BMD_resolve の変分上界を余りまで求める。部分積分により ⟨e,r⟩+⟨w,Gr⟩=‖r‖²+t‖Gr‖² なので

    t‖e‖²+‖w‖²−t(‖r‖²+t‖Gr‖²)=t‖e−r‖²+‖w−tGr‖².

BMH_gap, trial から 30(t‖e‖²+‖w‖²)≤t なら ‖r‖²≤1/30 かつ ‖tGr‖²≤t/30。射影保存より Iₙ=‖h‖²≤‖r‖²。任意の独立に選んだ w で検査できる。固定箱では e=h となる Poisson 試行があり t→∞ で r→h。h の小ささを仮定してこの試行を用いても独立導出にはならない。

BMF の閉路半トレースの規格化 f なら一歩損失 L=1−⟨f,Tf⟩ は D_loop=ℓ Σ E(1−Re U_time,e)/Var(W) 以下。積の左右等長性を使い重複を数える。D_loop≤a と 5kna≤1 を同時に課す。BMH_joint はこの比較と残差検査を統合する。観測を選ぶ場合は規格化した同じ係数で時間面形式・残差形式・費用を再計算する。二形式 diag(0,1),diag(1,0) は各々の最小値が零でも単位ベクトル上で同時に 1/3 以下にはならない。

## 5　全内部での到達

**有限 Wilson 箱での非零性。** β>0, n≥2。空間時刻 j の勾配を Gⱼ と書く。s は時刻1までと u₀ にのみ依存し、B は一回で空間時刻を高々一つ伸ばす。したがって Gⱼ Bᵐs=0 (m<j−1)。次に V が非零の X₀ を一つ選び、全 Xᵢ=X₀、全時間リンクを単位に置く。時間面の重みの対数は時間リンクを固定すると β⟨x,y⟩。隣接する空間辺間の混合 Hessian はこの配置で β 倍の恒等。整列前は時間リンクによる左右等長写像の後の接射影である。基底状態や空間面はこの混合微分に寄与しない。

G₁s=−βV がこの配置で成り立つ。F=Bʲ⁻¹s は Xⱼ と uⱼ₋₁ までに依存し、Gⱼ₊₁ BF に寄与できるのは Xⱼ のドリフトを Xⱼ₊₁ で微分する項のみ。uⱼ はまだ F に含まれず、uⱼ₋₁ は Xⱼ₊₁ と同一面にない。ゆえにこの配置で Gⱼ₊₁ BF=−βGⱼ F。帰納的に

    Gⱼ Bʲ⁻¹s = (−β)ʲ V,    1≤j<n.

これは一点での等式だが、連続性と正密度から係数の L² ノルムは正。解の有限展開は

    r=Σ_{m<j}(−t)ᵐ Bᵐs + (−t)ʲ (I+tB)⁻¹ Bʲs.

固定箱の滑らかさから右端の勾配ノルムは tʲ‖G Bʲs‖ 以下。実際、各端点条件下で B のスペクトル表示により形式ノルムで縮小し、端点を積分できる。先頭係数 (−1)ʲ⁻¹Gⱼ Bʲ⁻¹s の単位方向へ射影し BMH_front を適用すれば、小さい正の t で全内部空間層の補正は非零。さらに t₀>0 で ‖B(I+t₀B)⁻¹‖≤1/t₀ より同じ方向への射影は実解析的。零点は孤立し、有限個の層を合わせても任意の開区間で全層非零の t がある。β=0 ではこの主張は壊れる。非零性に一様な大きさは含まれない。

**必要な大きさ。** R=‖Tʲf‖>0、Y=(Tʲf)(Xⱼ)/R−R f(X₀) と置く。BMG の可逆性による試験で ⟨s,Y⟩=−R, ‖Y‖²=1−R²。u=−tGr とすると ⟨r,Y⟩=−R+c, c=⟨uⱼ,GⱼY⟩。従って合格には

    ‖uⱼ‖ ‖GⱼY‖ ≥ c ≥ R−√((1−R²)/30)

が必要。31R²>1 なら BMH_reach が正値を保証する。正部分の二乗を ‖GⱼY‖² で割って内部層で足した量は、§4 の試行合格なら t/30 以下。分母零かつ分子正なら不可能。未補正の端点 j=n では c=0 より 31‖Tⁿ f‖²≤1。これは BMA_predict と同じ必要条件。

**量的比較模型。** 分散1、係数 ρ=1−a, a=1/m, m≥4 の可逆 AR(1) 鎖で f(x)=x, V=1, n=2m, k=1/10, t=100/a。内部変位 u の境界を u₀=1,uₙ=0 とすると残差二乗は独立な革新変数から Σ(ρuᵢ−uᵢ₊₁)²/(1−ρ²)。内部二乗和/t を加えた最小点は

    (1+ρ²+(1−ρ²)/t)uᵢ=ρ(uᵢ₋₁+uᵢ₊₁).

残差は線形なのでこの方程式は u=−tGr の方程式そのもの。離散最小値原理で全内部が正。比較変位 (ρⁱ−ρ²ⁿ⁻ⁱ)/(1−ρ²ⁿ) の残差は ρ²ⁿ/(1−ρ²ⁿ)≤1/(exp(4)−1)<1/50、内部二乗和は 1/(1−ρ²) 以下。従って試行の合計は 1/50+1/100 未満。ここでは低損失・時間・残差が同時成立する。f は非有界で、Wilson の費用検証には転用しない。

## 6　同じ場の絶対値費用と独立な長時間 Gram 下界

[BLR](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/research/pz37blr-r2-record-20261231/research/pz37blr/20261231/proof.md) の M=a((1+a)I−T)⁻¹ f を使う。中央に条件付けて独立な左右の内部補正の和を W、U=c(V+W), c=15/16 とする。W の係数は中央にも依存するが、M,VM は中央だけの関数。従って BMH_field により

    UM=c VM,   U²M=c² V²M.

この等式から内部の加速度を零とは推論できない。BLR の費用には中央観測に作用した二階微分が必要である。両側残差は中央条件付き平均零なので −div U=c(f+r₊+r₋) の二乗平均は c²(1+2/30) 以下。‖M‖∞≤C=‖f‖∞、A=E|U²M|、v=‖UM‖₂ とする。積の部分積分と Cauchy から

    v²≤C(A+5v/4),   K=16A+9E|(div U) UM|≤16A+45v/4.

**一段の交換子による上界。** F=E|V² f|, J≥‖[V²,T]M‖₁ とすれば、(1+a)M=af+TM と定常縮小から (1+a)A≤aF+A+J。BMH_commute, absolute により

    A≤F+J/a,   K≤28(2C+F+J/a).

J は未知の M の微分なしに評価できる。π に対する一歩密度を p とし V* = f−V（f は乗算）、H=Vₓ²p−(Vᵧ*)²p と置く。y で二回部分積分すれば交換子の核が H。行積分は零なので M(y)−M(x) を掛けてよい。M の一歩損失は f 以下（スペクトル乗数 a/(1+a−λ) は絶対値1以下）。従って

    J = √(2a ∫ H²/p dπdπ)

が使える。相殺後の二乗積分が O(a) ならよい。さらに M の近似 M_q=Σ_{j<q} a Tʲf/(1+a)ʲ⁺¹ を使えば J=‖∫ H M_q dπ(y)‖₁+C(1+a)⁻ᑫ∫|H|dπdπ も使え、H の全方向の評価を避けられる。どちらも格子ごとに定義でき、長時間 Gram の下界は入力しない。T f=λ f の場合は M が f の定数倍なので A≤F が直接出る。一般の実調整列で C,F,J/a の一様性は未確認である。

**費用から独立に差を下から押さえる。** 同じ f の正規化スペクトル測度 ν、Cⱼ=⟨f,Tʲ f⟩ を用いる。0<a≤1/4、x=λ²ⁿ, d=(1−λ)/(2a), b=(1−2a)²ⁿ と置く。d<1 なら λ>1−2a なので x≥b、d≥1 なら右辺非正。従って

    x(1−x) ≥ b(1−x−d).

一歩損失から ∫d≤1/2、§5 の端点試験から ∫x≤1/31。BMH_band, gram の積分で

    C₂ₙ−C₄ₙ ≥ (29/62)(1−2a)²ⁿ ≥ (29/62) exp(−8/(5k)) > 0.

最後は log(1−2a)≥−4a と 5kna≤1。k を固定し n=floor(1/(5ka)) とすれば物理時間も零に潰れない。T が自己共役縮小なら負固有値も許す。これは定常鎖の差、すなわち ‖(I−T²ⁿ)^(1/2) Tⁿ f‖²。周期トレースや別の反射表示への同定は含まない。下界自体に一様ギャップ、K、既知の長時間差は使わない。端点試験を得るために同じ長時間差を仮定すれば循環するため、§4 の試行は独立に検証する。恒等鎖では損失零でも差は零。逆に独立鎖では予測零でも差は零。両方の条件が要る。

**紙上での定数改善。** q=∫(1−x)dν≥30/31。確率測度 (1−x)dν/q の下で 1−λ の平均は a/q 以下。λ↦λ²ⁿ の凸性をこの測度に使うと

    C₂ₙ−C₄ₙ ≥ q(1−a/q)²ⁿ ≥ (30/31)(1−31a/30)²ⁿ.

a→0, n=floor(1/(5ka)) なら下極限は (30/31)exp(−31/(75k)) 以上。T の正値性も費用の一様性も使わない。この改善は BMH_gram の点ごとの評価とは別の紙上証明。重み q は端点予測から制御され、目標の差を分母に使っていない。

## 7　極限と残る課題

BMH_limit は同じ列の Gram とエネルギーの収束、一様強圧性を入力して下界を移す。誤差付き二重極限は BMC_transfer の極限操作を利用できる。実調整列を閉じるには、同じ f,V から低損失と非局所試行の合格を独立に示し、費用には上記交換子またはその観測方向を評価する必要がある。さらに共通反射状態での対応、全方向の一様強圧性、非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

check.py は厳密有理数で比較鎖6例、点ごとのスペクトル不等式58630例、非可換射影を含む2401例、重み付き Jensen の二点分布670例を検算する。表示のみ浮動小数を使う。

## 次段階 BMI

1. 各辺の左不変微分から積 Haar の弱公式までを Lean でつなぐ。
2. 固定順の一巡比較を複数巡回に適用し、局所観測から反復回数を評価する。
3. 全内部の混合 Hessian と中央微分を β の増大に対して制御する。
4. 同じ規格化観測で時間面欠損と試行二次形式を評価する。
5. 非零の伝播を定量的な層別応答に強め、時刻ごとの必要量と比較する。
6. 実調整列で交換子の観測方向を制御し、重み付き Jensen 下界を形式化する。
7. 定常鎖の差を共通反射状態で同定し、一様強圧性と非自明な極限を導く。

## Lean と認証

- [p4Q2PZ37BMH_fiber](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L71)
- [p4Q2PZ37BMH_fixed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L79)
- [p4Q2PZ37BMH_compare](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L99)
- [p4Q2PZ37BMH_gap](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L111)
- [p4Q2PZ37BMH_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L120)
- [p4Q2PZ37BMH_reach](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L135)
- [p4Q2PZ37BMH_front](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L143)
- [p4Q2PZ37BMH_steps](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L152)
- [p4Q2PZ37BMH_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L165)
- [p4Q2PZ37BMH_commute](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L176)
- [p4Q2PZ37BMH_field](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L181)
- [p4Q2PZ37BMH_absolute](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L186)
- [p4Q2PZ37BMH_band](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L196)
- [p4Q2PZ37BMH_gram](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L203)
- [p4Q2PZ37BMH_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/74f83c8c0636abb98ec3e6bb75c324e94231ccd4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH.lean#L220)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8901) の[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53084466484) で Lean MCP と直接 Lean が成功。公理は Classical.choice, Quot.sound, propext の範囲。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8902) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53085477393) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53086253480) は同じ成果物を再利用し、再ビルドなし。
