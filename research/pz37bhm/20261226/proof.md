# PZ37BHM R2 | 一リンク分配関数・外部整列不足・最良境界費用

2026年12月26日 JST　[正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ef8973c959b5ce56556490b78ac3db6c6fd198ff/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralStaplePartitionDefectSharpBoundaryV5_PZ37BHM.lean) ｜ [正式PR #8427](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8427) ｜ [認証記録](record.json)

## 正本の8定理

1. **BHM_axis, BHM_ratio**。BHA_axis の存在軸で右移動し、$q(t)=\int e^{-t(1-\chi(y))}\,dH(y)$ とおけば
$$Z_v(b)=e^{br}q(br),\quad K_b=e^{b(6-r)/2}q(br/2)/q(br).$$
軸の選択を結論に残さず $r=0$ でも割らない。表示そのものは全実数 $b$ で成立。

2. **BHM_compare**。$b>0,\ t=b/2,\ \delta=6-r,\ G(y)=6-\mathrm{Pot}_v(y)$。分母は BGI_normalizer により1以上。$K_b^{-1}$ は $t$ の条件付き測度での $e^{-tG}$ の平均。BHA_min の $G\ge\delta$ が下側を与える。BHA_sphere から既に導いた BHA_rate は $t E_t G\le t\delta+C_A$ を与える。$c=t\delta+C_A$ とし $e^{c-tG}\ge1+c-tG$ を重み付き積分すると
$$e^{t\delta}\le K_b\le e^{C_A}e^{t\delta},\qquad C_A=2+24e.$$
これは一次平均を指数平均の上界へ変える操作ではない。半結合での負指数平均の下界を逆数に用いた。

3. **BHM_int, BHM_moment, BHM_uniform, BHM_second**。BBZ_integrate と BHL_haar で可積分性を確保し、外部欠陥側は連続性を利用する。$S$ は同じリンクの六面作用和。BHL_dlr を用い、各 $b>0$ と各確率 DLR 測度に対し
$$D_b=E e^{b\delta/2}\le M_b=E e^{b S/2}\le e^{C_A}D_b.$$
従って列上の一様有界性は同値。BHL_second より $E(W_i-W_j)^2\le16e^{C_A}D_b/b^2$。BHL_tail にも同じ上界を代入できる。一様な $D_b$ の存在そのものはこの同値に含まれない。

4. **BHM_boundary**。BHK_flux の同じポテンシャルに BHL_best を適用し $ (2-\sqrt3)(2+\sqrt3)=1$ から各支持で $\|\nabla f_q\|^2\le(2+\sqrt3)\sum_u b_{qu}^2$。同じ流出入差について BHL_opt の基点最適化と射影減少量 $J$ を含む PriceK の見積りを同時に得る。勾配コストと最適基点の二つの上界の同時成立であり、$J$ との新たな共同極値や物理質量ギャップではない。$b\ge1$、DLR、全プラケットの平均一致が必要。

## 認証範囲と修復

[R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51868408871) は両系で局所インスタンス名の衝突、不要な change、無名セクションの閉じ忘れを報告。R2 で名前を bhmProbability に変更、不要な行を削除し end を追加。全8定理の文と記法を維持。両系の修復受領書と旧診断のハッシュは record.json に収録。

[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51869466992) ｜ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51870838985) ｜ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51871685051)

候補 26339a0099ad736564a34d80d6063f01f54f55b0、正式検証 337910236a28acc70ce33d1449396da3692e4b7b、検証用マージ cb3f5b65f9d62415b445ceaa61688cdfc88498f5、正式統合 ef8973c959b5ce56556490b78ac3db6c6fd198ff。8定理の公理集合は Classical.choice、Quot.sound、propext に一致。認証済み差分を再利用し正本を読戻した。

---

以下は次段階のための手計算で、上記の形式認証の対象外である。

## 周期境界からの指数モーメント評価（手計算、Lean未検査）

以下では各固定 $\beta\ge1$ について、辺長 $L=2^k\ge4$ の四次元周期格子の Wilson 測度の局所弱極限を仮定する。$V=L^4$。各幾何学的面は一度だけ数え、作用は $W=1-\chi$、$\chi$ は SU(2) の規格化実トレース、辺測度は確率 Haar とする。一般の DLR 解をこの極限と同一視しない。

### 1. サイト反射による局所費用の分散

面集合 $D$ 上だけ結合を $\beta/2$ に下げた分配関数を $Z_D$、一様結合のものを $Z(\beta)$ とおく。

$$F(D)=\log(Z_D/Z(\beta)),\qquad P=\log(Z(\beta/2)/Z(\beta))\ge0.$$

座標の対向する二つのサイト超平面で二分し、それぞれの半分を鏡映複製した模様を $D_+,D_-$ とする。切断面上の接辺は共有し、その接辺だけからなる面は両模様に残す。その他の面はどちらか一方に属する。反射による辺の向きの反転では逆元を使う。Haar と $W$ はこれで不変。共有辺を固定すると両側の積分が独立に分かれ、共有面の Boltzmann 因子を平方根ずつ割り当てると、境界辺上の Cauchy–Schwarz から

$$2F(D)\le F(D_+)+F(D_-),\qquad 2|D|=|D_+|+|D_-|.$$

ここで $F(D)-4P|D|/V$ の最大値を考える。正なら非空な最大化模様があり、その両方の複製も最大化模様となる。欠陥面を一つ選び、それを含む単位四次元セルを出発点にする。各軸で順に、現在の直方体の端を鏡とし、直方体を含む側を残して幅を $1,2,4,\ldots,L$ と倍増する。幅が $L/2$ 以下なのでこの側が存在する。既に得た全セルの像が欠陥面を含み、最終的に全 $V$ セルが少なくとも一つの欠陥面を含む。一つの面は四つのセルに属するから最終模様の欠陥数は $V/4$ 以上。$F\le P$ より矛盾。従って六面星 $D$ に対し

$$\log \mathbb E e^{\beta S/2}=F(D)\le24P/V.$$

各半分への複製で局所結合は常に $\beta/2$ 以上である。個々の面に Hölder を使って指数を6倍にする操作は要らない。

### 2. 自由エネルギー差の体積一様評価

第一方向の周期を閉じる辺を除く全ての第一方向辺をゲージ固定する。各直線で始点の変換を単位とし、辺の順序積で変換を決める。固定対象の辺を条件付けると残る各辺の変換は左右移動なので、独立 Haar のままである。残る辺は $N=3V+L^3$ 本。

下界では各残存辺の単位元からの四元数弦長を $\beta^{-1/2}$ 以下に制限する。すると積の弦長は $4\beta^{-1/2}$ 以下、各作用は $8/\beta$ 以下。$z=1-\chi$ の密度は単位三球面の断面から $(2/\pi)\sqrt{z(2-z)}$。$0\le z\le1/(2\beta)$ の質量は $c\beta^{-3/2}$ 以上、$c=4/(3\pi\,2^{3/2})$。従って

$$Z(\beta)\ge e^{-48V}(c\beta^{-3/2})^N.$$

上界では第一方向と他の一方向からなる面のうち、第一方向を巻かない $M=3(V-L^3)$ 枚だけ残す。各横辺列は開いた鎖で、末端からの逐次積分は各段 $q(\beta/2)$。上の密度を $(2\sqrt2/\pi)\sqrt z$ で抑えて半直線上で積分すれば

$$Z(\beta/2)\le q(\beta/2)^M\le ((4/\sqrt\pi)\beta^{-3/2})^M.$$

従って $P/V\le48+3\log(4/\sqrt\pi)-(3+1/L)\log c+6\log(\beta)/L$。固定 $\beta$ で先に局所弱極限を取ると、対象は有界連続な局所関数ゆえ

$$M_\beta\le \exp(24[48+3\log(4/\sqrt\pi)-3\log c]).$$

この部分クラスでは外部欠陥の指数モーメントも有界になり BHL_second で二次抑制が出る。有限体積で同時に $\beta$ を動かすなら $\log\beta/L$ の制御が別途必要。既存の指定 Gibbs 測度が周期極限であることは未確認。これだけでは調整列での一様混合は出ない。

### 3. 周期極限を指定測度に仮定しない移送

上の体積評価は、平行移動不変な無限体積 DLR 測度へも次の方法で移せる。必要なのは同一方向の星の指数モーメントが平行移動で一定という条件だけである。面エネルギーの一次平均の一致だけではこの条件を保証しない。

$Y_x=\exp(\beta S_x/2)$ とし、箱の内部で各座標が偶数の始点を持つ同方向のリンクを選び、集合を $I_L$ とする。境界から二層を除けば $|I_L|/V\to1/16$、異なる星は面を共有しない。従って任意の $J\subset I_L$ について積 $\prod_{x\in J}Y_x$ はちょうど $6|J|$ 面の半結合に対応する。第1節をその全体に適用して $C_L=e^{24P/V}$ と書けば
$$\mathbb E_{\rm per}\prod_{x\in J}Y_x\le C_L^{|J|},\qquad
\mathbb E_{\rm per}\prod_{x\in I_L}(1+tY_x)\le(1+tC_L)^{|I_L|}\quad(t>0).$$
独立性は使わず、積を部分集合に展開した。

箱の頂点から正方向に出る全リンクを DLR 更新する。トーラスのリンクと始点・方向だけで一対一に対応し、内部作用は共通。違うのは境界をまたぐ面だけである。各方向対につき周期側の巻く面は $2L^3$ 以下、外側始点から箱の辺を含む追加面は $2L^3$ 以下。従って両側合わせ高々 $36L^3$、各 $W\in[0,2]$ より作用和差は $72L^3$ 以下。正規化も含めて条件付き測度の対周期測度の密度比は $e^{144\beta L^3}$ 以下。内部観測は対応で変わらず、外部配置について一様なので DLR で平均できる。対数の凹性により
$$\frac1{|I_L|}\sum_{x\in I_L}\mathbb E_\mu\log(1+tY_x)
\le \frac{144\beta L^3}{|I_L|}+\log(1+t C_L).$$
$Y_x\le e^{6\beta}$ より左辺は $t\mathbb E_\mu Y_0/(1+t e^{6\beta})$ 以上。固定 $\beta,t$ で先に $L\to\infty$、右辺に $\log(1+tC)\le tC$ を用い、最後に $t\downarrow0$ とすると $\mathbb E_\mu Y_0\le C$。ここで $C$ は第2節の定数。指定測度を周期測度に置換せず、境界費用を星の個数で割って消した。非定常の一般 DLR ではこの議論は空間平均しか与えない。

### 4. 交換差への帰結

各面 $W_i\ge0$、$S=\sum W_i$ に対し $S^2\le16e^{\beta S/2}/\beta^2$。外部整列不足 $\delta\le S$ と BHA_defect より
$$|\Delta_{ij}|\le \sum_i\mathrm{AnchorZ}(v,i)=\delta(6+r)\le12S.$$
従って上記の仮定で $\mathbb E\Delta_{ij}^2\le2304C/\beta^2$。全方向で平行移動不変なら各面にも同じ六面星評価を適用でき、Cauchy–Schwarz で $|\mathbb E W_p\Delta_{ij}|\le192C/\beta^2$。これが $O(a)$ を与えるには結合定数の成長や追加の相殺に関する見積りが必要となる。

## 二側表示と交換散逸（手計算、Lean未検査）

$A_u=\sum_{\ell\ne i,j}(1-\chi(v_u^{-1}v_\ell))$ とすれば、$\Delta=A_j-A_i$。有限な行の各項が $a\,W_p A_j-d\,W_p A_i$ という形なら、点ごとに
$$aW_p A_j-dW_p A_i=\tfrac{a+d}{2}W_p\Delta+\tfrac{a-d}{2}W_p(A_j+A_i).$$
第二項を積分して足したものが ErrK。第一項は BHI の発散表示で扱える。任意の数列 $F$ に対してこの構造は与えられていない。特に点ごとの表示なら全リンク単位配置で右辺が消えるので非零定数関数は表示できない。これは平均後の表示不可能性を意味しない。

局所 Haar 保存対合 $T$ の密度比を $r=IW(TU)/IW(U)$ とする。DLR で条件付けて変数変換すれば $\int r\,g\circ T\,d\mu=\int g\,d\mu$、$r\circ T=1/r$。二点軌道の熱浴更新を
$$P_T f=(f+r f\circ T)/(1+r)$$
とすると像は不変、任意の不変 $g$ に対して $\int gP_Tf=\int gf$ なので直交射影。これは PriceK の CE と式が異なる。$f$ は実二乗可積分とする。

$$\|f\|_2^2-\|P_T f\|_2^2=\|f-P_T f\|_2^2
=\tfrac12\int \tfrac{r}{1+r}(f-f\circ T)^2\,d\mu.$$

最後の等式は $r^2/(1+r)^2$ と変数変換後の $r/(1+r)^2$ を平均したもの。$f=\Delta$ なら $\Delta\circ T=-\Delta$ より右辺は $2\int r\Delta^2/(1+r)$。例えば $|\log r|\le B$ なら散逸率は $2/(1+e^B)$ 以上。これを同じ $T$ で反復しても二回目は散逸ゼロ。一定の非零成分がある限り BHL_contract の正の率は続かない。

複数の更新 $P=\sum_T w_T P_T$ では二乗ノルムの凸性により上記散逸の加重和が下界。従って軌道 $f_d=P^d f_0$ の各段でその和が $12ma\|f_d\|^2$ 以上なら、$x_d=\|f_d\|$ が BHL_contract の条件を満たす。これを実空間の行へ使うには、対象となる観測の不変成分除去、異なる対合の共通不変空間に対する定量評価、空間距離と更新回数を結ぶ比較が要る。六面の係数グラフのギャップはこれらを供給しない。熱浴更新の回数をユークリッド時間や実時間と同定しない。

## 実近傍行についての判定と残る障害

平行移動不変 DLR で上記手計算を使う場合、$A_i,A_j\le12S$ から二つの WingK が各々 $192C/\beta^2$ 以下になる。重みを入れて絶対値を取る前に同じ $(p,i,j)$ の係数を合算する。従って集約行 $X_l=\sum_{k:b(k)=l}F_k$ と二側和の差を $R_l$、集約後の両側係数の絶対値総和を $B_l$ とすれば
$$|X_l|\le |R_l|+192C B_l/\beta^2.$$
これと BHM_boundary の上界に $|R_l|$ を加えたものの小さい方を選べる。$B_l$ は射影減少量とは異なる。$|R_l|+192C B_l/\beta^2\le aC_0\mathrm{DecayX}_l$ なら近傍の点別予算を満たす。実際の行についての係数・残差の構成や遠方散逸をこの不等式から逆算して仮定してはならない。

BHL_uniform の $F$ は任意の実数値入力である。実観測との関係を外したまま一様評価することはできない。例えば $a_n=1/(n+1)$、一辺 $n+1$ の三次元格子箱、$b$ は恒等、$F=1$、$m>0$ では各指数重みが1以上で RowX は少なくとも1。これは実 Wilson 行への反例ではなく、抽象入力に対する主張の限界を示す。

BGJ の非整列例、低次奇数項の非消失、BGU_tuned と BHD_obstruction は引き続き有効。固定強結合の BBZ_unique は $|\beta|\le1/6912$。新しい条件付き評価でこの範囲を広げていない。各格子の Gibbs 測度と既存の OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族は変更していない。調整列の無条件の $O(a)$、連続極限の構成と非自明性・正の物理質量ギャップの同時実証は未完了。
