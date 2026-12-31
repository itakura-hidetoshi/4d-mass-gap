# BMA　時間輸送の固定テンソルと空間作用の符号

[BLZ の定義と問題設定](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/812e59fe00f00a2225cc19725850a9ff7e9d7491/research/pz37blz/20270101/proof.md)。以下で BMA_ は今回の Lean 宣言の末尾。確率模型の同定、群表現の分類、微分幾何と漸近解析は紙上。Lean の仮定を模型に対して無条件に認証したとは解釈しない。

## 1　実時間リンクが作る固定部分

三空間方向の周期格子を考え、各辺長は3以上、正向きの辺を採る。空間配置 X の各辺への微分は exp(tA)X で与える。単位三球計量で su(2) は虚四元数。有限 β≥0、正の基底状態による定常可逆 Wilson 表示を使い、時間リンク u を残す。有限箱で連続な厳密正核なら、積分作用素はコンパクトで、最大固有値の正の固有関数は正核の積分表示から滑らかで正。各箱の最小値を列で一様に使わない。

輸送 U は各頂点 v から出る3辺に同じ Ad(uᵥ) を作用させる。向きにより u の逆を取っても以下は同じ。𝒯G(x)=E[U*G(Y)U|X=x]。Hilbert–Schmidt の L² で、定常性、等長性と条件付き期待から

    E‖G(X)−U*G(Y)U‖² = 2‖G‖²−2⟨G,𝒯G⟩.

BMA_fixed は等ノルムで内積が飽和する部分。𝒯G=G なら上の差はほとんど至る所零。有限箱の同時密度は積 Haar と同値なので Fubini によりほとんどすべての x,y で u に関しほとんど至る所一致。u について連続で Haar の台は全体。従って単位元でも一致し G は定数。さらに全ての独立な頂点回転と可換。逆も直ちに成立する。周辺核の正値だけではこの議論はできない。例えば輸送が恒等なら任意の定数行列が残る。

異なる始点のブロックは片側だけをπ回転して零。同じ始点では座標軸まわりのπ回転2種で非対角成分が零、軸の巡回で3対角成分が一致する（BMA_color）。従って対称テンソル上の固定部分は各頂点ごとの Sym₃(ℝ)⊗I₃ で次元は頂点数の6倍。射影は同始点ブロックを平均トレースの1/3倍の単位行列へ写す。異始点は消す。ここで平均は π による配置平均。辺別にスカラーを取るだけでは混合成分を失う。

## 2　Wilson Hessian の固定成分

H は空間作用 −β∑χ(P) の Hessian、χ は規格化した実トレース。各辺の対角には1面当たり βχ(P)I が入る。向き i,j の同始点2辺の混合は P(t,s)=exp(tA)P exp(−sB) から βχ(APB)。直交虚単位 e に対し χ(ePe)=−χ(P) なので色トレースの1/3は −βχ(P)。他の角の辺は始点が異なる。各辺に4面、異なる同始点2辺には1面。面平均が共通 p の場合、固定射影は頂点ごとに

    βp (5I₃−11ᵀ)⊗I₃,   1=(1,1,1)ᵀ.

固有値は方向対称成分で 2βp、直交部分で 5βp。BMA_corner が差の二乗による分解。V は中央の場、F=V⊗V、B=βE|V|²、P₀=⟨F,ΠH⟩。p≥1/2 なら P₀≥B。非等方の場合も各面平均≥1/2 なら各角の2辺の差の二乗と残り2辺の対角二乗を面ごとに集計して同じ下限を得る。p≥1/2 は数値入力。β の値だけで全境界条件に仮定しない。

## 3　実有限箱での V,G の構成と限界

低損失 E(f(X)−f(Y))²≤2a の滑らかなゲージ不変 f、π 平均零、分散1を与えた場合、−divπ∇φ=f を平均零で解き V=∇φ とする。有限積群の連結性、正の滑らかな π とコンパクト性から各箱で Poincaré と楕円正則性を使える。解の一意性で不変、V は水平。BMA_fiber は BLZ_lift の作用素表示のもとで可換性から解の不変性を示す。内部条件付き発散についても BLZ §2 の Haar Poisson 法の同じ議論を適用する。発散の像は各ファイバーで平均零の滑らかな関数全体。任意の場の一意性は主張しない。

Gₘ=∑_{j<m}𝒯ʲ(H−ΠH) を採れば Eₘ=H−ΠH−(I−𝒯)Gₘ=𝒯ᵐ(H−ΠH)（BMA_series）。基底状態や目標ギャップの一様評価を使わない。有限箱の正連続な同時密度は π×π×Haar の ε 倍を下から含む。独立成分の作用素は Π、残りは定常縮小なので固定直交部分でノルム≤1−ε。ゆえに各箱で G∞ が存在する。ε が体積とともに消える可能性を保持する。BMA_trace により固定方向の内積はどの差分補正でも変わらない。

wⱼ=(1−j/n)²、W=2∑_{j<n}wⱼ−1=(2n²+1)/(3n)、n≥1。gⱼ=⟨F,𝒯ʲG⟩、eⱼ=⟨F,𝒯ʲEₘ⟩。左右の定常可逆性と時間輸送の合成から

    S = WP₀+2∑_{j<n}wⱼ(gⱼ−gⱼ₊₁+eⱼ)−(g₀−g₁+e₀).

BMA_parts, half, weight, signed により |gⱼ|≤C、|eⱼ|≤D なら |S−WP₀|≤4C+(W+2)D。これは絶対値を最後に取る。BMA_rates は BLW_sharp の適用条件を明示する。この十分条件を満たせない場合を次に調べる。

## 4　低損失時の障害

BLWH_pair, diagonal の二時刻条件を用いる。空間面の二階微分は速度のノルム和の二乗の β 倍以下、各辺4面なので S₀≤16B。時間混合は同じ速度の等長輸送と単位四元数の積のノルムから −B 以上。正の対称基底状態 h に対し π∝h²。一時刻のスコア f の分散1は BLZ の積分公式から 1=R−2E Hess log h(V,V)。二時刻の片端のスコアの分散は R+S₀/2+T−E Hess log h(V,V)、T≤B。従って、R=E[tr((∇V)²)+2|V|²] として

    2≤a(1+R+S₀+4B)≤a(1+R+20B).

R≤r、a(1+r)≤1 なら 20aB≥1。P₀≥B と S≤sna を合わせると BMA_cancel は

    WP₀−S ≥ W/(20a)−sna

を与える。na が上下から正定数で挟まれ a→0 のとき右辺は a⁻² のオーダー。従って前節の C=O(1), D=O(a) の方法では不可能。大きな負の寄与が必要。固定成分の存在だけで相殺自体を否定してはいない。

**勾配場の追加障害（紙上）**　V=∇φ なら ∇V は対称、R≥2E|V|²、従って B≤βR/2。これを代入すると

    R ≥ (2/a−1)/(1+10β).

a→0 かつ aβ→0 なら一様な r は存在しない。この結論には p の仮定も s の仮定も不要。一般の非勾配場では tr((∇V)²)=‖sym∇V‖²−‖skew∇V‖² であり同じ下限は偽。左不変な非零 Killing 場は R=0 の反例（低損失条件を満たすという主張ではない）。一般場で R≤r にするには反対称部分の二乗平均が少なくとも 2E|V|²−r 必要となる。aβ→0 は対象列に照合すべき仮定。

## 5　異始点の負寄与を抑える独立な検査（紙上）

時間リンクを固定せず、全空間スライスを条件に取る。開時間または基底状態の Wilson 表示で時間リンクは層間で独立。層内で1頂点の時間リンク以外を固定すると、6本のステープルから密度は回転後 exp(λχ)、0≤λ≤6β となる。β≥1 とする。随伴表現の平均は直交行列のスカラー倍で倍率は

    c(λ)=(4Eχ²−1)/3=1−4Eχ/λ    (λ>0).

第1式は三次元回転のトレース、第2式は BLT_stein。c≥0 は Haar の Eχ²=1/4 と |χ| に関する cosh(λχ) の単調性による。λ≥3 なら BLYH_mean により Eχ≥1/2、従って 1−c≥1/(3β)。λ≤3 なら Haar の e⁻⁶ 倍の密度があり、随伴平均零から c≤1−e⁻⁶。よって q=1−e⁻⁶/β が共通の上界。

異始点の二辺なら片側の時間リンクだけを条件付き平均できる。もう一方を固定したまま行列の作用素ノルムで q 倍以下。層ごとの独立性で j 層なら qʲ 倍以下。空間面4辺の異始点混合寄与の絶対値は1層で 12B qʲ 以下（各辺が4面、各面で相手は高々3辺、2xy≤x²+y²）。同始点の2辺には共通回転がかかるので、この評価を誤用しない。

各面で同始点2辺の速度を X,Y、残りを Z,L とする。同始点分と全対角を合わせた Hessian は β 倍を除き

    χ(P)(|X|²+|Y|²+|Z|²+|L|²)+2χ(X P Y).

P=1 なら |X−Y|²+|Z|²+|L|²。単位四元数のノルムから誤差は 2|P−1|∑面内 |Aₑ|² 以下。各辺は残りの辺として2回現れる。従って各時刻で

    E∑面 |Pⱼ−1| ∑面内 |Vₑ(X₀)|² ≤ (1/2)E|V|²

なら、同始点分と全対角の和は B 以上。この入力は一様な面欠陥の二乗平均平方根 δ と、各辺で (E|Vₑ|⁴)^(1/2)≤K E|Vₑ|²、8δK≤1 から Cauchy–Schwarz で十分。独立性を要しない。よって

    S ≥ B(W−24/(1−q)) = B(W−24e⁶β).

na≥t₀>0、aβ→0 の場合、十分小さい a では S≥BW/2。§4 と合わせ、R≤r と S≤sna を両立できない。これは勾配場に限らないが、上の重み付き欠陥条件と中央速度をそのまま時間輸送する仮定が不可欠。一般の内部補正の存在を否定しない。単に V に発散零場を足すだけではこの障害を除けない場合がある。

周期・等方的な四次元有限箱の無挿入 Wilson 測度での欠陥の例。D=∑(1−χ)、Z=∫exp(−βD) とする。全リンクを半径 β⁻¹ᐟ² の単位元近傍に制限すれば面ごとの欠陥は 8/β 以下、各リンクの Haar 体積は cβ⁻³ᐟ² 以上。−log Z≥βE D は相対エントロピーの非負性。辺面数比は有界なので面平均欠陥は O((1+log β)/β)。定常の無限時間表示へ移すには境界と極限をそろえる必要がある。これだけでは速度の尖度 K を抑えられない。

## 6　残る各接続

- 三次モーメントは BLZ_cubic の t=2ρ(1−ρ)E f³ を使う。非固有誤差 h=Tf−ρf によるずれは d=2‖h‖₂‖f²‖₂+4|1+ρ|‖h‖₂‖Vf‖₂ 以下。BMA_skew は d≤|t| の下で 225(|t|−d)² と 31(1−ρ²)Var((f−g)²) を比較する。実列の四次モーメントは別途必要。
- BLZ の片側端点スコア h と r=‖Tⁿf‖₂ を使う。r>0 なら端点関数 y=(Tⁿf)(Z)/r、z=E[y|X]。可逆性より ⟨f,z⟩=r、r²≤‖z‖²。端点での零速度から ⟨h,y−z⟩=−r。BMA_predict は 30‖h‖²≤1 なら 31‖Tⁿf‖²≤1 を与える。r=0 は自明。単一相関の条件を強化した。逆向きの含意は用いない。
- 中央関数の一階・二階微分は中央成分が X のみの関数なら内部補正に依存しない。経路スコアの微分は別である。BMA_cost は BLZ_joint の平均応答を入力し BLY_cost と BLV_probability を合成する。2Cobs+A≤M 等の下で K≤28M、64PM²≥1、p²/(2K)≥1/(896M)。K>0 が必要。ここで P は応答事象の確率。
- この最後の量を共通の Gram 下界に移せる場合、BMA_limit は BLY_reflection から極限値≥m/(896M)>0 を得る。反射状態の存在、全方向の一様強圧性と二重極限は仮定。C60、DO η の組合せから Haar 密度・作用・輸送が保たれる比較写像は得ていない。非自明な極限と正の物理質量ギャップは未解決。

## 7　符号を保った次の判定と境界への切替え

G∞ が各箱で存在することを使う。gⱼ=⟨F,𝒯ʲG∞⟩ とし、dⱼ=wⱼ−wⱼ₊₁=(2(n−j)−1)/n² と置く。dⱼ≥0 で和が1。BMA_parts に戻れば

    S=WP₀+g₀+g₁−2∑_{j<n} dⱼ gⱼ₊₁.

従って S≤sna は ∑ dⱼ gⱼ₊₁−(g₀+g₁)/2 ≥ (WP₀−sna)/2 と同値。gⱼ が単調非増加なら左辺≤0。例えば自己共役な 0≤𝒯≤I で F の固定直交成分が G∞ の非負定数倍ならそうなる。一般に F と G∞ は異なるため自己共役性だけから単調性を推論しない。例として 𝒯=diag(1,λ), 0<λ<1 で F=(1,−1), H=(1,1) なら P₀=1 だが j 層の寄与は 1−λʲ、S≤W n(1−λ)。λ=1−1/n² とすれば S≤1、G∞ の第2成分は n²、gⱼ=−n²λʲ。固定成分が正でも負の相殺があり得ることを示す作用素例で、実格子の構成ではない。

§4,5 が排除するのは幾何・空間・時間費用を別々に小さくする特定の方法。内部補正の大きさを一様に抑えられない場合にも、端点だけの判定を直接検査できる。正の n 歩遷移密度 pₙ について、任意の端点関数 y に対して

    Iₙ(x)=sup_y |Vₓ Tⁿ y(x)|² / Var(y(Z)|X=x)

が成り立つ。分母正の y のみを取り、分散零のみなら上限を零とする。x を固定した後で y を選び、微分時は y を固定。条件付きスコアを y に取れば Cauchy–Schwarz の等号。この上限を積分前に取るため、一つの y に対する相関の検査だけでは代用できない。端点の部分空間で試行すると下界、明示した内部発散で試行すると上界になる。これらを取り違えない。

## 次段階 BMB

1. 色ブロックの固定射影を実 Wilson 同時密度の上で構成し、三次・四次モーメントで低損失候補を選別する。
2. 積群の重み付き Poisson 問題と水平勾配の幾何項下限を形式化する。
3. 端点 Fisher の条件付き変分公式を Lean 化し、予測下界と試行上界を突き合わせる。
4. 時間リンクの随伴平均の減衰と同始点項を分け、符号付き相殺の可否を調べる。
5. 調整則 aβ、重み付き欠陥、速度の尖度を実列で照合し、単純輸送を超える内部補正を構成する。
6. 同一補正における絶対値加速度費用と応答確率を独立評価する。
7. 共通の反射状態と全方向強圧性を長時間 Gram から構成する条件を調べる。

## 認証と再現

[BMA R2 別runner独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53044265291)、[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8883)、[正式検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53045600370)。R1 の BMA_fiber で一意性の述語を明示する修正を行い、16宣言の定理文を保存。検算は check.py と check.txt。反例検算では内積の第2成分の符号を修正した。24個の符号付き回転による射影と四元数計算200例、空間和等160例、二モード80例、固定成分の相殺100例。有限検算を調整列の一様評価の証明には使っていない。

- [p4Q2PZ37BMA_fixed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L71)
- [p4Q2PZ37BMA_color](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L76)
- [p4Q2PZ37BMA_corner](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L85)
- [p4Q2PZ37BMA_trace](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L92)
- [p4Q2PZ37BMA_series](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L98)
- [p4Q2PZ37BMA_parts](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L111)
- [p4Q2PZ37BMA_half](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L120)
- [p4Q2PZ37BMA_weight](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L141)
- [p4Q2PZ37BMA_signed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L151)
- [p4Q2PZ37BMA_cancel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L181)
- [p4Q2PZ37BMA_rates](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L191)
- [p4Q2PZ37BMA_predict](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L201)
- [p4Q2PZ37BMA_fiber](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L211)
- [p4Q2PZ37BMA_skew](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L219)
- [p4Q2PZ37BMA_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L234)
- [p4Q2PZ37BMA_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/03ead33f5aeeaed7b1256e88687234ad5ca74b73/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA.lean#L242)

[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53046411642) は正式PRの検証成果物を継承し、再ビルドなしで import に成功した。
