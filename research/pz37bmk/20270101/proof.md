# BMK　終端時間リンクの解放と符号を保った曲率の再帰

[BMJ R2](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/1f3d1d473d70a7b3c75b78e368d596deb803e559/research/pz37bmj/20270101/proof.md) の有限空間箱、正の滑らかな基底状態、定常可逆 Wilson 核 T、対称な作用の振り分け、単位球 SU(2) を引き継ぐ。β≥0。時間ステップ n と速度料金のパラメータ t>0 を区別する。各節で実群、測度、解析と格子構造に関する導出は紙上。Lean の射程は対応する宣言に示す。

## 1　終端で残る情報

x を現在の空間配置、(y,u) を次の空間配置と時間リンク、pₓ を積 Haar に対する条件付き密度とする。σ=−∂z log pₓ は始点速度 z によるスコア。H=E[σ|x,y] は u を積分した遷移核のスコアで、S=Eₓσ², J=Eₓ(σ−H)² とする。最終段で y を固定して u の負の発散 d=Dᵤv を足せば

    Eₓ(σ+d)²=EₓH²+Eₓ(σ+d−H)²,   S=EₓH²+J.

BMK_project はこの二つの直交分解。各 u の積群は連結コンパクトで条件付き密度が正。Dᵤgrad φ=H−σ は平均零で一意に解ける。基準測度を積 Haar に固定し、平均値を返す作用素を加えると各 Sobolev 次数で同型。係数と逆作用素の滑らかな依存から x,y,z とともに滑らかで同時可測。弱積分は右移動不変性、滑らかな密度と試験の差商の一様支配から BMI_haar に帰着する。ゲージ変換は積 Haar と計量を保ち、作用素を変換後の作用素に移す。平均零条件も保存するので解は共変。BMK_equiv はこの一意性による移送を形式化する。楕円正則性や Haar 差商の交換はこの宣言の入力。

v=grad φ、L=Eₓ|v|²/t とすると係数 α の料金込み費用は S−2αJ+α²(J+L)。J+L>0 のとき α=J/(J+L) が最小で

    P₁ ≤ S−J²/(J+L) ≤ EₓH²+L.

BMK_terminal, drop による。J=0 では v=0 で改善がない。厳密最小化には BMJ の r+tDᵤgrad r=σ を y ごとに使い、v*=−t grad r とする。従って t→∞ で P₁→EₓH²。ここで P₁ は最終時間リンクだけを自由にした費用である。端点情報自体が補正で変わることはない。

## 2　実 Wilson 終端での厳密な利得

この節では三つの空間周期が各3以上の通常の立方格子。β>0。Yₑ=uᵢ yₑ uⱼ⁻¹ で整列した空間辺とし、X=Σ⟨zₑ,Yₑ⟩。x,y を固定した u の密度は exp(βΣ⟨xₑ,Yₑ⟩) に比例。σ=−β(X−EₓX)。頂点 i の時間リンク uᵢ の条件付き分布は単位球上の指数傾斜で κ≤6β。BMG_axis で全方向の共分散下界 λ=3/((4+6β)(3+12β))、傾斜に垂直な三方向はそれぞれ 1/(4+6β) 以上。特に共分散の跡は 3/(4+6β) 以上。

他の時間リンクを固定すれば X は uᵢ に関して定数と ⟨bᵢ,uᵢ⟩ の和。隣接辺 e=(i,j) を一つ固定すると bᵢ は uⱼ に関して定数と |zₑ| 倍の直交写像の和である。単位四元数の両側乗算と共役は等長で、同じ隣接点への辺が重ならないからである。従って uⱼ 以外を固定して分散を取ると

    E|bᵢ|² ≥ 3|zₑ|²/(4+6β).

この評価を各辺について得て6本の平均を使う。各頂点の条件付き分散を足すと、各辺は両端で数えられるため、Σᵢ E Varᵢ σ ≥ β²λ |z|²/(4+6β)。ここでは全て x,y 条件付き。周期2で平行辺があると係数の相殺があり、この証明をそのまま使えない。

各空間周期を3彩色し座標色の和を mod 3 で取る。全偶数なら2彩色。色数 m、各色の条件付き平均を Π_c とする。色内に隣接頂点がなく、条件付き積測度で X はその色の一辺関数の和。従って J_c=‖σ−Π_cσ‖² は該当頂点分散の和に正確に等しい。各 J_c≤Var(σ|x,y) だから J≥β²λ |z|²/[m(4+6β)]。一斉更新で二重計上しないため平均を使う。

各色で負の発散が Π_cσ−σ の勾配場 v_c を解く。BMG_block の一辺評価を各成分に使えば ‖v_c‖²≤J_c/2。実際 b は一辺の線形傾斜関数、B=E[b|∇φ|²] とすると、Δb=−3b の重み付き部分積分で 3B=E[|∇b|²|∇φ|²+2 Hess φ(∇b,∇φ)]≥−E|Hess φ|²。積分 Bochner の Ric=2 と合わせる。色内で右辺が加法的なので一辺解を足せる。

補正 v=(α/m)Σ v_c を一度だけ施す。各色の速度は別の成分にある。発散の二乗には凸性を使う。J̄=Σ J_c/m とすれば料金込みの減少は [2α−α²(1+1/(2mt))] J̄ 以上。よって α=2mt/(1+2mt) で

    S−P₁ ≥ [2mt/(1+2mt)] β² λ |z|² / [m(4+6β)].

体積に依存せず非零の z で正。β→∞ で係数は O(1/β) なので調整列での正の定数を意味しない。各色を順番に適用すると後の残差が変わるので、初期 J_c をそのまま足せない。BMK_charge は実際の各更新の費用と欠損の和を扱う。

### 改善　横方向の二次元を残すと β 一様になる（紙上）

上の粗い係数を改善する。鍵は隣接点の三つの横方向のうち、別の点の接射影後にも少なくとも二次元が残ることである。

一辺の指数傾斜の軸を t₀、横分散を z₀、軸分散を v₀ とする。BMG_axis の入力である 3z₀≤(3+2κ)v₀ と 1≤(4+κ)z₀ を使う。単位軸座標の球面勾配二乗の平均は 3z₀、横座標なら 1−z₀≤(3+κ)z₀。混合項は軸周りの対称性で消える。従って定数と線形項の和 f に限り

    E|∇f|² ≤ (3+2κ) Var(f).

軸不定の κ=0 では一様 Haar。任意の非線形関数には使えない。これを各 uᵢ の条件付き X に用いると

    Σᵢ E Varᵢ σ ≥ β²/(3+12β) Σᵢ E |Proj_{uᵢ⊥} bᵢ|².

i の隣接点を独立集合に分ける。周期≥3の立方格子で隣接点同士の辺は周期3の同軸の対にしかなく、2組で十分。全周期≥4なら1組。組数を r とする。ある組の外を固定すると uᵢ と射影は固定され、組の各 uⱼ は条件付き独立。bᵢ は定数と Σ |zₑ| Oₑ uⱼ の和で、Oₑ は固定した四次元直交写像。uⱼ の共分散はその軸の直交補への射影を 1/(4+6β) 倍したもの以上。Oₑ による像の三次元部分空間と uᵢ⊥ の交わりは少なくとも二次元。その共通正規直交二方向で分散を足せる。異なる j 間の中心化交差項は独立性で零。各組について下界を作り r 組の平均を取り、両端を数えると

    Σᵢ E |Proj_{uᵢ⊥} bᵢ|² ≥ 4 |z|²/[r(4+6β)].

よって前の色平均と同じ一つの場が

    S−P₁ ≥ [2t/(1+2mt)] · 4β² |z|²/[r(4+6β)(3+12β)]

を達成する。β≥1, t≥1 で m≤3, r≤2 だから係数は 2/525 以上。全周期が偶数かつ4以上なら m=2,r=1 で 4/375 以上。これは終端に入る速度の二乗に対する**加法的な節約**で、S に対する一定割合でも、始点での一様な節約でもない。端点の y は固定し、時間リンクの速度料金も含む。空間周期2にはこの導出を適用しない。実際の到達方向が零なら右辺は零である。この改善の接平面・独立集合の議論は今回の16宣言の外にある。

## 3　符号付き曲率の相殺

Φ は空間作用の対数一面分、Z(x) は x のみに依存する因子を外した一歩の分配関数。pₓ は exp(βΣ⟨x,Y⟩+Φ(y)+log Z(y)) を正規化したもの。BMJ の基底状態の式から log π=Φ+2 log Z+定数。zₑ=aₑxₑ、aₑ は純虚四元数。W は整列座標で Yₑ を aₑYₑ に動かし時間リンクを固定する Killing 場。W の y 成分を w と書く。固定入力ごとに

    c=β EₓΣ|zₑ|²⟨xₑ,Yₑ⟩,   h=Hess log Zₓ(z,z),
    k=Eₓ Hess log Zᵧ(w,w),    p=Eₓ Hess Φᵧ(w,w).

BMJ の S=c+h, ⟨σ,DW⟩=−c に加え

    ‖DW‖²=c−p−k.

実際 W は Haar 発散零で各軌道は測地線。Eₓ(DW)²=Eₓ W(DW)=−Eₓ W² log pₓ。時間面二階微分は −c の期待、他の二項は p+k。従って BMK_cancel により

    ‖aσ+b DW‖²+b²k = a²h+c(a−b)²−b²p.

a,b は現在の入力で決める実係数。固定係数列で w を次の z として反復してから初期分布でも平均すれば BMK_telescope で中間の h が全て消える。異なる速度で計算した k と h は相殺できない。

## 4　低損失と時間

B=(I−T)/a, a>0、g は平均零の滑らかな非零不変観測。d=‖g+Bg‖、f=(g+Bg)/d、M=g/d。mᵢ=⟨g,Bⁱg⟩。BMJ_reverse で一歩損失≤a は m₂+m₃≤m₀+m₁ に帰着する。BMK_moments では B の正半定値性を g−Bg に適用し m₁−2m₂+m₃≥0。さらに ‖g−Bg‖²≥0 と合わせ m₂≤m₀、BMJ_response から ⟨M,f⟩≥1/2。分母を含む Cauchy 比較は不要。BMK_time は 0<5ka≤1 の下 n=floor(1/(5ka))≥1, 5kna≤1<5k(n+1)a を与える。この f で −divπ V=f を解く。

## 5　終端利得の再帰

§2 の終端場または最終リンクのみの厳密最適場を使い、料金込みの実際の値を P₁ とする。前段では BMJ の許容場を bW に制限する。最小化した値 Pⱼ(x,z) は z のスカラー倍に対し二次同次。方向全体の二次形式とは限らない。

    Qⱼ=Pⱼ−h,  Q₁=c−(S−P₁),  q=Eₓ Qⱼ₋₁(y,w),  f₀=|z|²/t,
    dⱼ=c−p+q+f₀ = ‖DW‖²+Eₓ Pⱼ₋₁(y,w)+f₀.

z≠0 なら dⱼ>0。z=0 では速度と費用を零に取る。BMK_bellman の平方完成で

    b*=c/dⱼ,    Qⱼ=c−c²/dⱼ,    過剰費用=dⱼ(b−b*)².

この制限内の正確な再帰であり、BMJ の終端解放版の全許容場最小値には上界を与える。分母を下から制御できても一様な誤差減衰は自動でない。BMK_stable で二つの正の分母 d,e に対する値の差は c²(e−d)/(de)。c=2,d=1,e=3/2 では入力差1/2が出力差4/3に増幅される。終端利得は単調に伝わるが、途中で c=0 ならその方向で止まる。

零方向や非滑らかな係数の処理には b=c/(dⱼ+ε) とし、各段で滑らかな方策の実費用を再積分する。終端も滑らかな色平均場を使える。次段が二次同次でなくなれば b²P(y,w) の代わりに P(y,bw) を直接評価する。別法として正の ε で費用関数の滑らかな上界を作り、局所最小値を試算する。近似の誤差は BMJ_residual, trial により実際の到達分布で加算する。未検証の極限交換を使わない。

滑らかな実行方策の初期平均費用を P、q₀=P−Eπ h(V) と置く。30P≤1 なら片側残差と端点情報が各1/30以下で、BMJ_trial により全内部レゾルベントを経ても合格する。実際の増分は各時点の条件付き平均が零で、終端リンクの発散も同じである。費用は速度料金込み、一様強圧性や長時間下界は入力しない。

### 始点への伝播についての補足

元の終端固定方策をそのまま最終段の直前まで走らせる。そこでの実速度を Zₙ₋₁ とすれば、最終リンクだけを上の色平均で補正した新方策の始点での期待費用は、旧費用から少なくとも (2/525) E|Zₙ₋₁|² を引いた値以下である（§2 の一様条件下）。過去の増分と追加項の直交性による。旧方策の費用が 1/30 を超えていても超過がこの改善量以下なら合格する。旧方策が最小であれば新しい最小値にも同じ比較が通る。解放後に最適化した別方策の速度を右辺に入れない。到達速度が小さくなり得るのでこの比較から一定の正の改善は出ない。

## 6　中央場と同じ試行の同時検査

V は平均零ポテンシャルの勾配。U=E|V|², F=E|∇V|², p₀=E Hess Φ(V,V)。BMJ の Bochner 等式から厳密に

    F+2U=1+p₀+2E h(V)=1+2P+p₀−2q₀.

従って BMK_curvature で 30P≤1 かつ p₀−2q₀≤K なら F+2U≤16/15+K。これが一様なら速度二乗と中央微分二乗を同時に抑える。Q の**下界**が必要なことに注意する。BMK_barrier は正の分母で Qⱼ≥−b と c²≤(c+b)dⱼ の同値。例えば c≥0, p≤0, q≥0 なら Qⱼ≥0。空間作用の Hessian が一般に負とは限らない。終端利得が大きければ Q₁ が負になることもある。P を小さくした効果だけで F が下がるとは結論しない。

特に計算した同じ方策で q₋≤q₀≤q₊ なら、E h(V)+q₊≤1/30 と p₀−2q₋≤K が十分。近似方策を変えたときは両辺を更新する。h は S−c で一歩の積分から計算でき、F 自体の仮定を必要としない。

中央の g の微分上界を H=‖Hess g‖∞, L=‖dg‖∞、R≥√U とする。BMH_field, BMJ_accel, BMK_cost により、左右を中央条件付き独立に合わせ15/16倍した同じ場で BLR の絶対値費用は

    [16(H R²+L R√(16/15+K))+(45/4)L R]/d

以下。K の β 一様上界および実調整列の観測の微分上界は未導出である。

## 7　反射差の合成

BMI_jensen と BMJ の端点試験から 0<a≤1/4 で G=C₂ₙ−C₄ₙ≥g₀=(30/31)(1−31a/30)²ⁿ。u=Tⁿf, P=Tⁿ として BMK_norm が g₀²≤‖u−P²u‖²≤G を証明。各方向の差 xᵢ を同一実 Hilbert 空間に等長に移せて、異なる方向の内積が −ε 以上なら、BMK_axes より

    ‖Σ xᵢ‖² ≥ m g₀²−m(m−1)ε.

四方向なら ε<g₀²/3 が十分。共通状態と交差項の入力がなければ x と −x の反例がある。個々の正下界だけで全方向への移送はできない。実調整列での同時達成、共通反射状態、一様強圧性、非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

## 検算と次段階 BML

check.py は符号付き再帰27000件、モーメント条件の合格1331件、単位四元数256組、色平均の係数を有理数で検算。実格子の測定値は含まない。

1. 終端リンクの条件付き積分と実 SU(2) の係数写像を形式化する。
2. 二次元の共通接方向による β 一様な終端利得を形式化し、平行辺の相殺を分類する。
3. 符号付き空間曲率と Q の下界を実到達方向で同時評価する。
4. 同じ g の三次モーメント判定と微分費用を調整列で制御する。
5. 終端解放の再帰を方向別の行列制御に拡張し、誤差込みで1/30を評価する。
6. p₀−2q₀ の一様評価から同じ場の絶対値費用を閉じる。
7. 反射差の方向間の内積を共通状態で評価し強圧性と極限へ移す。

## Lean と認証

- [p4Q2PZ37BMK_equiv](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L71)
- [p4Q2PZ37BMK_project](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L83)
- [p4Q2PZ37BMK_terminal](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L89)
- [p4Q2PZ37BMK_drop](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L106)
- [p4Q2PZ37BMK_cancel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L118)
- [p4Q2PZ37BMK_telescope](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L127)
- [p4Q2PZ37BMK_bellman](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L138)
- [p4Q2PZ37BMK_barrier](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L144)
- [p4Q2PZ37BMK_stable](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L149)
- [p4Q2PZ37BMK_curvature](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L154)
- [p4Q2PZ37BMK_moments](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L160)
- [p4Q2PZ37BMK_time](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L173)
- [p4Q2PZ37BMK_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L186)
- [p4Q2PZ37BMK_charge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L198)
- [p4Q2PZ37BMK_norm](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L206)
- [p4Q2PZ37BMK_axes](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3876ec18eccd9cca3b94ca39d151146aa6dd54b8/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK.lean#L216)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8910) の[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53100615749) で Lean MCP と直接 Lean が成功。公理は Classical.choice, Quot.sound, propext の範囲。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8911) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53101697330) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53102289787) は同じ成果物を再利用し、再ビルドなし。
