# PZ37BKG R3　Wilson直線平均と斜め反射

2026年12月30日 JST。親 [BKF R4](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/63548b71850063dc6c6736d997f7dba5cb2f1091)。新規17定理、系列累計1,581件（親記録1,564件に加算）。[Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a23b83bdbd65059b96df4c2b424bf7c759292cfd/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxisReflectionV1_PZ37BKG.lean)。宣言の共通接頭辞は p4Q2PZ37BKG_。本文中の紙上の構成は認証件数に含めない。連続極限での非自明性と正の物理質量の同時実証は未完了。

## 1　軸交換と直線上の分散

観測は面 $(1,2)$、時間は0、空間直線は3。swap は辺の始点と方向を同時に $0\leftrightarrow3$ で移す。面の境界を構成する四因子の順はそのまま保たれる。axis はこの写像による測度保存と、中心化・係数付き観測の偶数時刻行列要素の同定 mat の下で、空間距離 $2n$ の積分を $\|A^ny\|^2$ と同定する。自己共役性から BKD_kernel を使う。測度の一意性や異方的境界での軸対称性は仮定していない。適用時に rot と mat の証明が要る。

定常な実 Hilbert 列 $r_i$ で $\langle r_i,r_j\rangle=b_{j-i}$（$i\le j$）、$S_N=\sum_{i<N} b_i$ とする。row は最終列との内積を $\sum_{i<n} b_{i+1}$ とする。したがって $G_n=\|\sum_{i<n}r_i\|^2$ の増分は $2S_{n+1}-b_0$。bounds は単調非増加性と非負性から $NS_N\le G_N\le 2NS_N$ を帰納する。中心化した平均の分散は $G_N/N^2$。従って相関総和下界を平均分散に置き換えるだけでは独立な証明にならない。

## 2　斜め反射

$u=(1,1),v=(1,-1)$ と書く。$K(z,t)$ を定常二点関数とし $b_j=K(2ju)$ とする。各接線変位 $l$ に対し $P_j=K(2ju+lv)$。反射と平行移動の対称性の下で $H_j=O(ju)\pm O(ju+lv)$ の差 $H_j-H_{j+2}$ の反射二次形式は $2\Delta^2(b\pm P)_j$ になる。RG はこの二符号の不等式および上界を記述する。convex は正の増分があれば以後線形成長して上界と矛盾することを示す。diag で $|P_j-P_{j+1}|\le b_j-b_{j+1}$。もう一つの対角線で $u,v$ を入れ替えた列を Q とし、$k\ge1$ で $l=2k$ と $l'=2k+2$ を使う。二列は $(4k+2,2)$ で合流する。corner で
$$|K(4k,0)-K(4k,4)|\le b_{k-1}-b_{k+1}.$$
line では差分内積の表示と対角上界を入力し BKF_line で間隔4の一列の残差和の二乗を $12Nb_0$ 以下にする。有限長区間での凸性だけでは単調性は出ない。例えば $q_j=j$ は有限区間上で有界かつ凸である。

## 3　有限自由境界箱の構成と形式化の範囲

鏡 $z+t=0$ に対し対称な有限箱に自由境界を課す。正向きリンクに独立Haar変数を置き、逆向きは逆元をとる。鏡上の辺変数を固定する。法線座標 $z+t$ の変化は一辺あたり高々1。両開半空間に頂点を持つ面は $(z,t)$ 面に限り、四頂点の高さは巡回順に $0,1,0,-1$。従って鏡上の二頂点を結ぶ長さ2の半経路の積を $p_i(x),p_i(y)$ と書ける。反射による辺の向きの反転はHaar反転不変性で吸収される。実トレースは巡回と逆元で不変。片側の面の密度は観測に掛けて f に含め、鏡上の面は非負な外側の重みに入れる。

power は有限グラム核の冪を一因子ずつ f に吸収し、零乗で積積分を平方にする。exp は絶対優級数 $|f|\exp(|\beta K|)$ を用いて積分と級数を交換する。cross は BGZ_orbit の四元数4座標を全横断面について使い、任意の連続実 f、コンパクトな半配置空間、$\beta\ge0$ で
$$\int f(x)f(y)\exp\left(\beta\sum_i\chi(p_i(x)^{-1}p_i(y))\right)d\mu(x)d\mu(y)\ge0$$
を示す。これがLeanで証明する積分部分である。上の辺の分割、全格子積分の変数変換、鏡変数の積分と正の分配関数による除算は紙上の構成。もう一つの鏡では $t$ の符号を反転する。無限体積には、同一の極限測度が必要である。局所連続関数の弱収束なら各固定試験の非負性は閉じている。任意の境界条件や任意のDLR解へは拡張しない。

## 4　二事象、エネルギーとエントロピー

extreme で、位置 $2ie_3$ の面 $(1,2)$ すべてに対し $x_2=0$ 上の方向1の辺を同じ中心元 $\pm I$ にし、残りを単位元とする。よって正規化実トレースの直線平均 $F_N$ は $\pm1$ を取る。events は $\min(1,\max(0,\pm F_N-1/2))$ の有限支持を示し BCU_positive により有限ブロック更新不変測度で正の積分を得る。variance は BKF_events で二積分の小さい方の1/4を全中心 m に共通の下界にする。量化は各 $\beta,\mu$ と各正整数 Nごとの存在である。

entropy は各枝について有限Haar保存変換の対合、下側密度比 $e^{-k_i}$、出発質量 $e^{k_i-c_i}$、像の被覆上界 $JF$ を使う。BKF_transport と BKF_channels から $\int F\ge e^{-L}/J$（$J>0$）。ここで $L\ge\sum w_i(c_i+\log w_i)$。像の多重度 J を省くと同じ枝の複製だけで偽の利得が出る。実調整列で一様な L,J の具体的構成は残る。

### 対辺の条件付けで得る定量下界（紙上での合成）

各面の方向1の二本の対辺だけを自由にして他を固定する。異なる組は方向3に少なくとも2離れるので、同一基本面に二組が現れない。全組の条件付き密度は積に分かれる。各組で元の二辺を $a,c$、固定した他の二辺を $B,D$ とし $x=aB,\ y=c^{-1}D^{-1}$ と置く。Haar積は不変で対象面は $\chi(xy)$。残る各五面は巡回と逆元不変性から $\chi(xu_j),\chi(yv_j)$ にできる。このため BJY_local の $q=1,f=-m,g=0$ が任意の条件付き中心 m に使える。正の分配関数で割り、独立な条件付き分散を加えると
$\operatorname{Var}(F_N)\ge\frac{1}{18N(1+864|\beta|)^2}.$
この評価には空間混合を要しない。規格化した一面の標準偏差の逆数は高々 $\sqrt{18}(1+864|\beta|)$ である。$N$ による損失を回避するには組間の条件付き平均の分散が必要になる。

具体的に $q_0=\mathrm{Haar}\{\chi>3/4\}>0$ とする。中心元 $-I$ による左移動が反対側の集合へ運ぶので両側の Haar 質量は等しい。各組の11面の対数密度の振幅は高々 $22|\beta|$。各符号のキャップの条件付き確率は $p_0=q_0e^{-22|\beta|}$ 以上。正側の事象としてちょうど $r=\lceil7N/8\rceil$ 組が正キャップに入り、他は負キャップに入る配置を使う。正確に r 組を指定した各事象は互いに素で、平均は $7r/(4N)-1\ge17/32$。負側も同様である。従って各カット積分には
$\frac{1}{32}\binom Nr p_0^N$
の独立下界がある。組合せエントロピーを実現しても $q_0<1/2$ なのでこの下界は消える。これは一様性の反証にはならない。次の低温上界が別に必要となる。

### 固定幅の二事象を妨げる低温評価（紙上）

標準の非負エネルギー $E_p=1-\chi(U_p)\in[0,2]$ と密度 $\exp(-\beta\sum E_p)$ を使う。$\beta>0$、並進不変な無限格子DLR測度を考える。辺集合 D を一辺長 R の立方箱の内部辺全体とする。D に接する面のうち全辺が D にあるものの個数を I、一部だけ入るものを B とおく。任意の $\epsilon>0$ について連続性から、四辺が単位元近傍 V に入れば $E_p\le\epsilon$。$q=\mathrm{Haar}(V)>0$。外側固定の条件付き分配関数は
$$Z_D\ge q^{|D|}e^{-\beta(\epsilon I+2B)}.$$
条件付き密度 $\rho$ と積Haarとの相対エントロピーは $-\beta\mathbb E_\rho H_D-\log Z_D\ge0$。従って DLR で平均した後も
$$\mathbb E H_D\le\epsilon I+2B+|D|\log(1/q)/\beta.$$
内部の $(1,2)$ 面の数は $R^4+O(R^3)$、$I\sim6R^4,\ |D|\sim4R^4,\ B=O(R^3)$。他方向のエネルギーを捨て、並進不変性で割れば $R\to\infty$ で $\mathbb E E_{12}\le6\epsilon+4\log(1/q)/\beta$。先に $\beta\to\infty$、次に $\epsilon\downarrow0$ とする。特に N の選び方によらず
$$\operatorname{Var}(F_N)\le\mathbb E(1-F_N)^2\le2\mathbb E E_{12}\longrightarrow0.$$
これは生の平均の一様下界をこの条件下で排除する。負側カットの積分も消えるため、上記の両側で一様な L,J を保つことはできない。結合列がこの極限にあるかは別途指定が必要。単位分散に繰り込む観測や拡大するループに対する結論は出ない。

## 5　有限帯と物理質量

prefix は単位ベクトル y、収縮 A と空間グラム同定で $G_N\ge vN^2$ なら $S_N\ge vN/2$、$j\le vN/4$ で $\|A^jy\|^2\ge v/4$ を BKD_prefix から得る。joint は $j=2k$ とし、スペクトル分解等から別途与える上界 $\|A^{2k}y\|^2\le W+\mathrm{err}$、$\mathrm{err}\le v/8$ を使う。さらに $0<\delta\le4ak$ と $ca\le1-\|A^2\|$ を置き BJU_ceiling を使うと
$$ W\ge v/8,\qquad c/2\le-\log\|A^2\|/(2a)\le\log(4/v)/\delta.$$
W を実際の有限帯重みとするためにはスペクトル測度との同定が必要である。質量の解釈は A を真空直交空間上の物理転送とする場合に限る。$A=\operatorname{diag}(1,e^{-a})$、$y=e_2$ では正の時間で相関は生き残り、第一方向で強圧性が破れる。観測一本から直交空間全体の強圧性は導けない。

規格化した局所観測に対する Yoshida 型遠方評価が $|b_j|\le C e^{-m j}$ で C,m が格子単位で一様なら、$S_N$ は有界で上の v は消える。$e^{-ma j}$ なら $N\asymp a^{-1}$ と両立するが上界だけでは正の下界を生まない。BKE の予測残差の混合評価と、観測そのものの混合評価を区別する。次に必要な独立入力は、標準偏差単位での二事象の分離幅と被覆費用、または粗視化した面の分散下界である。C60 や DO η の共同忠実性には測度保存・ノルム下界への移送が与えられていないので、この定量入力に代入しない。

## 6　認証と公開

[診断 R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52612616824) の絶対値と乗算の字句を分離し、[R2](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52614033151) で検出した指数関数の連続性と反射律の適用を修復。全宣言文を維持。[R3](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52615613411) の Sandbox と独立runnerで Lean MCP・直接Leanが成功。両者の公理は Classical.choice、Quot.sound、propext のみ。[正式PR #8718](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8718) の [Lean検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52617404095) と今回の統合前12項目が成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52618412462) は exact_no_build_imports_success。認証の識別子とハッシュは同階層の record.json に記載。
