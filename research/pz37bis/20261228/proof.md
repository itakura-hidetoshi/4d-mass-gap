# PZ37BIS R1　実交換の最小輸送費用と閉路の射影残差

BIR R2 #8559 を継承。以下の接尾辞は MGAP4D.MathlibAnalytic.p4Q2PZ37BIS_ に続く。12定理を追加した。固定した n の反復では一つの Gibbs 測度を使う。既存の OS 完備化、二格子転送作用素、複素 Hamiltonian、スペクトル測度族を変更しない。調整 Wilson 列の一様性、連続極限、非自明性、正の物理質量ギャップは未解決。

## 1. value と diagonal

BIR_cost の最小許容費用を d とする。観測差 g₀(U,V)=|f(U)−f(V)| に始め、段 n に i=(Nat.unpair n).1 を選ぶ。r は交換 i の実密度比、T はその交換。a=r(U), b=r(V) として次を用いる。

Bᵢg(U,V) = [(b−a)₊g(U,TV)+(a−b)₊g(TU,V)+(min(a,b)+ab)g(TU,TV)] / [max(a,b)+ab]

gₙ₊₁=max(gₙ,Bᵢgₙ)。各 i は任意に遅い段でも選ばれる。係数の非負性により、各有限段は単調に増加し d 以下。各 U を固定して V の連続性と対角零を保つ。任意の i と n に対して j=Nat.pair i n ≥ n を使えば Bᵢgₙ≤gⱼ₊₁。点ごとの極限はすべての輸送不等式を満たし、最小性から d と一致する。

V↦d(U,V) の U での連続性は、任意の ε>0 についてある N と U の近傍があり、その近傍の全 V と全 n について gₙ(U,V)≤g_N(U,V)+ε が成り立つことと同値。十分性には有限段の連続性、必要性には N=0 が使える。単調な点ごと収束だけではこの近傍条件を与えない。

## 2. cone と policy

自己共役冪等な実線形射影族を考える。有限次元不変部分空間 E に非零共通固定元がなければ、その単位方向集合は E の単位球面の連続像としてコンパクト。射影後に非零なら再正規化してこの集合に戻る。零像は別扱いにする。

BII_detect の有限検出と BIF_loss の直交分解から d>0 と選択写像 π、F(x)=P_{π(x)}x が存在し、d‖x‖²≤‖x−F(x)‖²、‖Fᴺx‖²≤exp(−Nd)‖x‖²。ここで N は実際の一射影更新数。選択写像の連続性や計算可能性は結論に含まない。無限次元全体や格子に一様な d を主張しない。

## 3. kernel

各局所観測について上の近傍条件を仮定する。diagonal と BIR_cost から最小費用の局所評価を得て BIQ_transport に渡す。六面交換の作用、並進被覆、DLR、HideE の規定の下で、共通固定かつ条件付き期待値零なら零。共通固定空間との直交性を追加していない。実交換族で近傍条件を無条件で検証する段階が残る。

## 4. right、same、normal

右から diag(z,conj z) を掛け、列ごとに逆の位相を与える。第一行二成分の指数が (a+n,b) と (a,b+n) の混合単項式に対し n>0 なら z^(2n)=−1 と取れる。片方を共役にした積の連続性を仮定すると、右 Haar 不変性でその積分は零。BIR_modes の異次数の場合を同一総次数の異なる重みに補う。normal は BIO_normalize と BIO_update を合成し、正の二乗積分をもつ連続実関数の規格化と実内積評価を与える。全複素係数のノルム公式、完全性、実更新の次数遷移は残る。

## 5. actual と decay

BIE_family から同一 μ の L² 上の射影族を構成し、上の E の仮定を実交換のほとんど至る所での等式に移した。actual は E 内で一様正の相対変位下界と反復を与える。各支持は選んだ交換に応じて変わる。調整列に適合する E の構成は別の課題。

decay は一般の指定語について、各段の実測量 rⱼ=‖xⱼ−xⱼ₊₁‖²/‖xⱼ‖² を用い ‖x_N‖²≤exp(−Σrⱼ)‖x₀‖² を導く。零元は以後も零。Lean の零除算規約でその段の rⱼ は零。固定相関が残るときに無制限の予算を仮定しない。

## 6. loop

閉路の順逆の Wilson 比の積は BIP_loop により各々1。係数が c+‖x_N‖² と −c−‖x_{N+1}‖² である寄与の和は ‖x_N−x_{N+1}‖² に一致する。初期二乗ノルムが1以下で、最初の N 更新の相対減少量の和が k log 6 + δ 以上なら、和は非負かつ exp(−k log 6−δ) 以下。N+1 番目は残差を測る射影。符号長 k と区別する。正の Wilson 重みから負符号が自然発生するとは主張しない。実展開にこの係数表示を与え、累積下界を満たす経路を作る必要がある。

## 7. spatial

BII_cycle と BIQ_pair で対平均へ移し、非正対はそのまま扱う。残余対には loop、六方向符号数には BIN_decode を使う。遠方は BIO_residual、BIP_balance、BIQ_lower を BIL_spatial へ合成した。定理文の節点予算、近方ブロック近似、並進不変性、遠方の可動支持条件などの下で最終的に RowX≤a C(A+4/m)³、かつ RowX→0。全入力を調整 Wilson 列に対して導出したものではない。

## 補助検査

bis.py は4状態で費用更新を120回、2種類の射影の長さ9の全512語を検査する。前半は有理数の単調性・対称性・対角零・上界、後半は直交分解と指数評価。実 Wilson 格子の代用にはしない。

- [両runnerと比較](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52144365311)
- [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8561)
- [正式検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52146202469)
- [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52147306560)
- [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6888aa73e7c5909e92a2c3f5f6d94cfa9ffb4839/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTransportLimitsProjectedLoopsV1_PZ37BIS.lean)
