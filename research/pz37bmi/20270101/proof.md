# BMI　到達速度ごとの最適化と長時間差

[BMH R2](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5a9a837d1bd3b21bc54aab5a41e370cf51f2d550/research/pz37bmh/20270101/proof.md) の有限 Wilson 箱、滑らかな正の定常可逆遷移 T、定常測度 π を引き継ぐ。a>0、平均零で ‖f‖₂=1 の不変観測に対し −divπ V=f。M=a((1+a)I−T)⁻¹ f。小文字 t は全内部レゾルベントのパラメータ、n は時間ステップ数。新しい点は、一段ごとに伝える**方向**を選び、残差と同じ補正の速度費用を一つの二次形式で制御すること。以下で実群・条件付き分布・解析および極限の構成は紙上、各 Lean 宣言は明記した恒等式と不等式の範囲である。

## 1　積 Haar と条件付き速度

空間配置 x を固定し、次の空間配置と時間リンクを合わせて ξ=(y,u) と書く。pₓ(ξ) は時間リンク積分前の正規化された一歩密度。基底状態を含む。各辺に左不変な単位三方向 D を置き、I(x,s) をその一辺の右移動 exp(sD) 後の p φ Dh の Haar 積分とする。積 Haar の不変性から I は一定。コンパクト性で微分を交換すると I′=∫p Dφ Dh+∫φ D(p Dh)。BMI_haar は定数性と積分微分公式を受け取り、導関数の一意性と BMH_fiber により外部も含む弱公式を証明する。三方向と辺を足す。p が非積でも使える。実微分の交換そのものは未形式化。

x の速度 z に対し σₓ(z)=−∂z log pₓ、Dₓ は ξ の測度に関する負の発散。∫σₓ(z)pₓ=0。各有限箱で

    Dₓ Lₓ z = −σₓ(z),    Lₓ z = gradξ φₓ,z

を重み付き Poisson 方程式で解く。正密度と連結コンパクト性で定数を除いた解が一意。パラメータ依存は平均値を返す階数一作用素を楕円作用素に加え、可逆作用素の滑らかな依存を用いる。z に線形でゲージ等長作用に共変。空間成分を Bₓ z と書く。これにより ∂z Th=Eₓ[dh(Bₓ z)]。時間リンクの速度も L と発散と費用に入れる。有限箱の存在から一様な楕円定数は推論しない。

## 2　局所巡回の比較

一巡の初期値を sᵢ、Sᵢ=‖sᵢ‖²、Jᵢ=max_c ‖sᵢ−P_c sᵢ‖² とする。BMH_compare と BMI_sweeps で固定順 m 色なら Σ Jᵢ≤m(S₀−S_N)、最大色を先にすれば係数1。各巡回で現在の Jᵢ を再計算する。Sᵢ>1/30 の間だけ Jᵢ≥δ>0 を独立に測れれば m(S₀−1/30)/δ より多く巡回してなお未達ということはない。一方 BMG により mN+1≤n なら 31(1−a)^{2(mN+1)}≤1 が必要。固定された δ と S₀ だけで全 a を扱う主張にはこの制約がかかる。端点射影の二乗が閾値より大きければ到達しない。

## 3　残差と速度費用を同時に最小化する

時刻 i の速度 zᵢ はそこまでの履歴に可測、z₀=V。次に運ぶ入力 wᵢ を Xᵢ,zᵢ と残り段数から決める。実際の次の速度は L wᵢ、空間成分は zᵢ₊₁=B wᵢ。最後は wₙ₋₁=0 として端点を固定する。全経路で負の発散を展開すると各辺の寄与は

    σᵢ(zᵢ)+Dᵢ L wᵢ=σᵢ(zᵢ−wᵢ).

自分の出力変数を微分する際 wᵢ は固定される。後続遷移の微分は次の σ に入る。中央の f はここに含めない。従って残差は直交増分の和。例えば独立な符号 ε に対し ε を見てから 1_{ε>0} を掛けると平均は 1/2 になり、この論法は壊れる。

Sₓ(z)=Eₓ σₓ(z)²、残り一段なら P₁=S。残り j≥2 段では

    Cⱼ,ₓ(w) = Eₓ[Pⱼ₋₁,Y(Bₓw)+|Lₓw|²/t],
    Pⱼ,ₓ(z) = min_w {Sₓ(z−w)+Cⱼ,ₓ(w)}.

入力は一歩の積分とそれ以前に構成した形式だけ。多段 Fisher も Gram 下界も入らない。有限次元の対称半正定値行列で書くと (S+C)w=S z。核は両者の共通核なので解が存在し、値は zᵀ(S−S(S+C)⁺S)z。BMI_direction は行列の平方根を使った正規方程式から任意の摂動 h の追加費用が S(h)+C(h) であることを証明する。階数が変わる点で滑らかさが必要なら C に εI を加え、再帰も全段この上界で行う。ε を消してから微分しない。共変性は等長作用と正則化解の一意性から従う。

w=u z に制限すると BMI_split で最適 u=S(z)/(S(z)+C(z))、値 S(z)C(z)/(S(z)+C(z))。分母零なら全 u が可。S=diag(1,9), C=diag(9,1), z=(1,1) でスカラー最適値5、方向別 w=(1/10,9/10) の値9/5。この差は一般行列の例であり、実格子で同じ改善量は保証しない。

BMI_energy は BMB_energy と望遠和から試行残差 e と内部速度の組 W に対し

    ‖e‖²+‖W‖²/t ≤ Eπ Pₙ(V)

を得るための抽象不等式。P は各時刻で残る期待費用、最終は零。有限列は最後以後増分零で延長する。全内部で s=σ₀(V), D=負の内部発散、G=内部勾配とし、e=s+DW なので BMH の比較入力は −W。r+tDGr=s に BMI_resolve を使えば

    30 Eπ Pₙ(V)≤1  ⇒  ‖r‖²≤1/30,  ‖tGr‖²≤t/30.

実際の補正は −tGr。試行の費用と最終場の微分を混同しない。BMH_steps の全内部二階費用は (1+t(24β+1)/2)Δ 以下。加えて t² E|Hess r|²≤Δ+24β t² E|Gr|²≤Δ+(24β)t EπPₙ(V)。β が増えるときの一様化にはなお βt EπPₙ(V) と Δ の制御、または符号を保った評価が必要。

## 4　同一観測の判定

固定した滑らかな不変関数族を π で中心化・正規直交化する。試行を計算する前に V を f の線形関数として選ぶ（平均零 Poisson 解の勾配など）。すると時間面の損失 L と EπPₙ(V) は同一係数の二次形式。Pₙ の再帰は V の選び方に依存しない。単位係数で

    L≤a,    30 EπPₙ(V)≤1,    5kna≤1

を課す。L は BMF の閉路の時間面不一致上界でもよい。二形式をそれぞれ別のベクトルで最小化しない。反証には任意の θ∈[0,1] で θL/a+(1−θ)30 EπPₙ(V) の最小固有値が1を超えるかを使える。これはこの試行族の不合格に限られる。

別のパラメータ化として、滑らかな中心化 g を先に取り、B=(I−T)/a, d=‖(I+B)g‖>0 とすると f=(I+B)g/d で M=g/d が厳密に成立。低損失は ⟨g,(I+B)²(B−I)g⟩≤0 と同値。これにより中央微分を既知の g に施せる。例えば V もこの f の発散条件で作り直す。元の g での費用を別の f に使わない。高周波が増幅されるため低損失は自動ではない。

### 具体的な一段条件から合格まで

時間ゲージで y の辺を x 側に左右移動した単位四元数列を Y とする。基底状態と中央の空間作用は x だけの因子なので、正規化すると x 微分で中心化される。方向 z に対し正確に

    Sₓ(z)=β² Varₓ Σₑ ⟨zₑ,Yₑ⟩.

各辺の寄与には xₑ の接射影を入れられる。全方向の共分散作用素ノルムで置き換える必要はない。補正を減衰させず Z₀=V, Zᵢ₊₁=B Zᵢ とし、この到達列でのみ

    E|Z₀|²≤1,    E S(Zᵢ)≤E|Zᵢ|²/(2a),
    E|L Zᵢ|²≤(1+a/256) E|Zᵢ|²

と仮定する。これは実測定の主張ではなく、数値定数まで明示した十分条件。0<a≤1/4, n=ceil(24/a), k=1/128, t=256n とする。αᵢ=1−i/n, zᵢ=αᵢ Zᵢ, wᵢ=αᵢ₊₁ Zᵢ は許される方策である。zᵢ だけから既知の比で wᵢ を作れる。すると

    24≤na≤97/4,    5kna≤485/512<1,
    EπPₙ(V) ≤ (1+a/256)ⁿ (1/(2na)+n/t)
            ≤ (10/9)(1/48+1/256)<1/30.

上界では各段の残差が σᵢ(Zᵢ)/n となること、(1+a/256)ⁿ≤exp(97/1024)≤1/(1−97/1024)<10/9 を使った。無正則化の最小値を使うか、この滑らかな線形方策を直接使う。ε 正則化時はその料金を別に足す。低損失 L≤a を同じ f について示せば §7 に接続できる。この比較は最適行列を求める前にも使える。

## 5　層への応答量

R=‖Tʲf‖, Y=(Tʲf)(Xⱼ)/R−R f(X₀) とし 31R²>1。uⱼ を最終補正の時刻 j の空間成分、c=E⟨uⱼ,GⱼY⟩ とする。BMH の積分公式から 30(R−c)²≤1−R²。BMI_layer は

    E|uⱼ|² E|GⱼY|² ≥ (R−√((1−R²)/30))²,   c>0

を与える。同時に左辺の第一因子の内部層総和は t EπPₙ(V) 以下。従って各正の右辺を勾配二乗平均で割って足した値がこの量を超えれば試行合格は不可能。勾配零かつ右辺正ならその層で直ちに矛盾する。逆に §3 の試行が合格すれば全ての該当層にこの応答が強制される。j=n では端点速度零なので 31‖Tⁿf‖²≤1。この必要条件を再帰入力に使わない。

比較用に定常 Gaussian 鎖、ρ=1−a、単位分散、V=1 を取ると Lz=ρz、S=ρ²/(1−ρ²)。P₁=S, Cⱼ=ρ²(Pⱼ₋₁+1/t)。この再帰で計算した値は BMH の三重対角方程式と一致する。a=1/m, n=2m, t=100/a, k=1/10 の5例で速度費用込みで 1/30 以下。これは実 Wilson データではない。

## 6　同一補正場の絶対値費用

最終の左右補正を加えて 15/16 倍した U について BMH_field により U²M=(15/16)²V²M。以下は中央微分だけの評価。試行 W の費用を U の加速度には代用しない。

**交換子を直接検査する経路。** §4 の逆パラメータ化では

    J=‖[V²,T]M‖₁ = ‖V²(Tg−g)+(I−T)V²g‖₁/d.

右辺は一歩から計算可能。特に V²g=ψ(g)+e, ‖e‖₁≤aD、ψ の一階・二階導関数上界が H₁,H₂ なら Taylor 公式と定常性より

    d J ≤ ‖V²(Tg−g)‖₁ + H₁‖Tg−g‖₁ + H₂⟨g,(I−T)g⟩ + 2aD.

したがって d に正下界があり、右辺の最初の三量が O(a) なら J=O(a)。Tg=ρg で 1−ρ≤a の場合、第一項は (1−ρ)‖V²g‖₁。Vg=φ(g) なら ψ=φ′φ が使える。BLZ の SU(2) 単独歩行では φ(s)=(4−s²)/3 で閉じるが、一般 Wilson 格子でのこの閉性は仮定しない。

**交換子が粗い場合の輸送経路。** 中央 V の積分曲線を初期値とし、各段で §1 の条件付き速度 L を減衰なしで使う。流れに沿う条件付き分布は連続方程式とコンパクトな滑らかな流れの一意性で正しい。Zᵢ は空間速度、Aᵢ は共変加速度。Z₀=V, A₀=∇ᵥV。積接続で

    Zᵢ₊₁=B Zᵢ,   Aᵢ₊₁=B Aᵢ+(∇_{(Zᵢ,LZᵢ)} B)Zᵢ.

BMI_mixed は二項の交差内積を残す。実際に到達するこの対について Rᵢ=E|Zᵢ|⁴, Qᵢ=E|Aᵢ|² と置き、

    Rᵢ₊₁≤(1+c a)Rᵢ,   Qᵢ₊₁≤(1+b a)Qᵢ+D a Rᵢ,
    0≤c<b<1,  N>0,  D+Nc≤Nb

なら BMI_moment から Qᵢ+N Rᵢ≤(1+b a)ⁱ(Q₀+N R₀)。例えば B A の二乗条件付き平均を (1+b a)|A|²、残りの二乗と交差項の和を D a |Z|⁴ で評価すれば足りる。二次モーメントだけでは不十分。倍率0,2 が確率3/4,1/4 のとき二次平均1でも四次平均4となる。

有限回の微分交換と Cauchy により

    ‖V²Tⁱ f‖₁ ≤ ‖Hess f‖₂√Rᵢ + ‖df‖₂√Qᵢ ≤ B₀(1+b a)ⁱ,
    B₀=(‖Hess f‖₂/√N+‖df‖₂)√(Q₀+N R₀).

終点の周辺が π であることを使った。BMI_discount で a/(1+a)ⁱ⁺¹ を掛けて和を取ると B₀/(1−b) 以下。M の級数は一様収束し、二階微分級数は L¹ で絶対収束する。滑らかな試験に対し二回部分積分すれば分布微分と一致する。固定箱の M は方程式と核の平滑性から滑らか。従って BMI_cost と BMH の部分積分により

    K ≤ 28(2‖M‖∞+B₀/(1−b)).

両経路とも未知の長時間差を使用しない。実調整列での一様な上界は別途証明が必要である。

## 7　重み付き下界と共通反射表示

f のスペクトル確率測度 ν について 0<a≤1/4, n≥1、λ∈[−1,1], x=max(λ,0), w=1−λ²ⁿ, y=1−31a/30 と置く。一歩損失より ∫(1−x)≤a、端点試験より ∫w≥30/31。負の固有値も許す。m=2n とし、BMI_tangent で非負実数の冪の接線不等式を帰納証明。BMI_weight は

    w xᵐ ≥ w yᵐ + m yᵐ⁻¹((1−y)w−(1−x))

を与える。BMI_jensen がこれを積分し、w xᵐ≤w λ²ⁿ と合わせると

    C₂ₙ−C₄ₙ ≥ (30/31)(1−31a/30)²ⁿ.

従って a→0, n=floor(1/(5ka)), k>0 固定で下極限は (30/31)exp(−31/(75k)) 以上。BMI_reflect により u=Tⁿf, P=Tⁿ でこの差は ⟨u,(I−P²)u⟩。定常可逆な両側無限鎖の時刻0反射では、正時刻の観測の反射内積は時刻0に条件付けた二関数の L²(π) 内積になる（過去と未来の条件付き独立と可逆性）。従って時刻 n の f と、時刻 n と 3n の f の差を同じ反射で組にすれば上の量になる。この有限空間箱の時間反射表示を、別の空間方向・周期トレース・極限の同一視には使っていない。BMI_limit は共通列の収束と強圧性がある場合の移送である。

## 検算と未解決部分

check.py は有理数で行列の平方完成15625件、Gaussian 再帰5例、負固有値を含む重み付き不等式48608件を検査する。方向別に厳密改善した464件は行列・初期速度の組で数え、各摂動では数えない。小数表示だけ浮動小数を用いる。

次段階 BMJ では以下を優先する。

1. 実 Haar 積分の微分交換と条件付き Poisson 速度の可測な族の構成。
2. 局所巡回の実測減少と必要な時刻幅からの段数評価。
3. β 増大下での混合 Hessian と到達する速度・加速度の交差項の一様評価。
4. 逆算した同一観測の低損失と時間予算の実 Wilson 評価。
5. 実 Wilson 一歩形式 S,C の再帰で 30 EπPₙ(V)≤1 を独立に導く。
6. 中央二階微分の閉性または到達対のモーメントから同じ場の絶対値費用を一様に抑える。
7. 全方向に共通する反射状態、強圧性、非自明な連続極限と正の物理質量ギャップの同時実証。

## Lean と認証

- [p4Q2PZ37BMI_haar](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L71)
- [p4Q2PZ37BMI_sweeps](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L85)
- [p4Q2PZ37BMI_split](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L94)
- [p4Q2PZ37BMI_direction](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L99)
- [p4Q2PZ37BMI_energy](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L109)
- [p4Q2PZ37BMI_resolve](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L121)
- [p4Q2PZ37BMI_layer](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L136)
- [p4Q2PZ37BMI_mixed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L149)
- [p4Q2PZ37BMI_moment](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L156)
- [p4Q2PZ37BMI_discount](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L172)
- [p4Q2PZ37BMI_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L184)
- [p4Q2PZ37BMI_tangent](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L192)
- [p4Q2PZ37BMI_weight](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L205)
- [p4Q2PZ37BMI_jensen](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L213)
- [p4Q2PZ37BMI_reflect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L235)
- [p4Q2PZ37BMI_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/910a100c0e2e747c319b27f38c931283a791a158/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI.lean#L243)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8904) の[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53088410233) で Lean MCP と直接 Lean が成功。公理は Classical.choice, Quot.sound, propext の範囲。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8905) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53089504322) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53090215084) は同じ成果物を再利用し、再ビルドなし。
