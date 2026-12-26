# 4d-mass-gap　BHQ R6　周期Wilson圧力と交換散逸　2026-12-26 JST

[Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/44a7a6b86222e809adbf740dc3d5f84f0f7fd00e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPressureReflectionDualMixingV5_PZ37BHQ.lean) ｜ [正式PR #8449](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8449) ｜ [認証記録](record.json)

BHP R5 bb8ee035d01a17fa19a9d60cdb95a9d599c6cfec から1ファイル追加。正本 44a7a6b86222e809adbf740dc3d5f84f0f7fd00e、検証マージ c9f1a08ffe8950d994e9d720336aac679d13abf2。独立認証 51902307948、正式検査 51903595775、公開 51904373230。各定理の公理は Classical.choice, Quot.sound, propext。認証済み差分と import を検証し、統合後の再ビルドなし。

- R1 #8442 は部分型構文、積の外延性、周期境界算術、Bochner 積分で失敗。FillQ のコンストラクタを Subtype.mk に展開し式を修正。
- R2 #8443 は共役の引数順と面の和の移送、積分の正規化に失敗。BCO_character の引数順と書換手順を修正。
- R3 #8444 は sum_image の関数推論で失敗。像の側から書き換えた。
- R4 #8445 は両ランナーと照合が成功。正式PR #8446 の静的事前検査が mix の34行の宣言を検出。証明開始が30行以内になるように同じ定理文の改行だけを変更した。
- R5 #8447 は過去の独立レーンの代わりに照合受領書を指定して診断ダイジェストが null になり、履歴検査で停止した。アーカイブ17894146892とその実測ダイジェストを指定。
- R6 #8448 はR5と同じソースで全ゲートに成功。過去5回の受領書を別々に保存。

[有限検査](verify_bhq.py) ｜ [結果](results.json) 。第4節の群作用による固定格子散逸率は手証明である。Lean の17定理は次の通り。

- p4Q2PZ37BHQ_residual
- p4Q2PZ37BHQ_rows
- p4Q2PZ37BHQ_step
- p4Q2PZ37BHQ_drop
- p4Q2PZ37BHQ_cont
- p4Q2PZ37BHQ_reduce
- p4Q2PZ37BHQ_bounds
- p4Q2PZ37BHQ_pressure
- p4Q2PZ37BHQ_side
- p4Q2PZ37BHQ_seam
- p4Q2PZ37BHQ_fiber
- p4Q2PZ37BHQ_rim
- p4Q2PZ37BHQ_rank
- p4Q2PZ37BHQ_box
- p4Q2PZ37BHQ_dual
- p4Q2PZ37BHQ_diss
- p4Q2PZ37BHQ_mix

## 1　実周期作用の評価（Lean）

$V=(\mathbb Z/L)^4,\ E=V\times\mathrm{Fin}\,4,\ P=V\times\mathrm{Fin}\,6$。$A(U)=\sum_{p\in P}(1-\chi(H_p(U)))$、$Z_L(t)=\int e^{-tA(U)}dH^E$、$\ell(t)=\log\int e^{-t(1-\chi)}dH$。全ての $L\ge1,\ t>0$ に対して

$$(3L^4+L^3)\ell(32t)\le\log Z_L(t)\le3(L^4-L^3)\ell(t).$$

* residual は $R=E\setminus T$ の全単射を構成する。横辺は全頂点と三方向から選び、巻く軸辺は横座標を指定し高さを $L-1$ とする。rows は $s=\{(x,j)\in R:j\ne0,\ x_0>0\}$ に対し高さを $k+1$ として $\mathrm{Fin}(L-1)\times(\mathrm{Fin}\,3\to\mathbb Z/L)\times\mathrm{Fin}\,3$ から全単射を与える。いずれも BHP_count に接続した。
* step, drop は $s$ の各辺に一段下の対応面を割り当てる。面から上側の横辺が復元できるから単射。軸辺二本が木の上で単位元となり、横辺の値 $u,v$ について $\chi(vu^{-1})=\chi(u^{-1}v)$ を BCO_character で得る。他の面は AWJ_char_abs により非負。従って独立増分の作用和が実周期作用を超えない。
* cont, reduce は連続性と、木の辺を単位元で補った作用の積分が $Z_L$ に一致することを証明する。BHO_axis, BHO_gauge, BHP_gauge を順に用いる。独立性は基準積 Haar に対するものであり、Gibbs 測度のリンク独立性を要求しない。
* bounds は下界に BHP_lower、上界に BHP_chains と BHO_upper を用いる。積分の正値性も証明内で導出した。pressure は BHN_pressure によって
$$\frac{\log Z_L(b/2)-\log Z_L(b)}{L^4}\le18 C_A+\frac4L|\ell(32b)|$$
を得る。BHP_box の lower, upper を実分配関数について閉じた。$L=1$ で増分集合は空。反射を用いる後段の箱の条件とは区別する。

## 2　面の分類と境界積分

**Lean**　side, seam, fiber。切断方向を $k$ とし、座標代表を $0,\ldots,L-1$ とする。始点 $x$ の軸辺は $x_k<n$ で正、$n\le x_k$ で負。接辺は $x_k\le n$ で正、$n\le x_k$ または $x_k=0$ で負。共有辺は両端の接辺に一致する。巻く面も含めて全四辺が一方の閉側に属する。任意の実面係数 $c_z$ について、両側所属の面は $c_z/2$ ずつ、一側のみの面はその側に全額を置く。共有辺を $u$、二側の専有辺を $v,w$ とし、反対側の未指定の辺に単位元を補う。面の局所性で二作用の和が元の作用になる。BHP_fiber により
$$Z_c=\int dH(u)\,\left[\int e^{-bA(u,v)}dH(v)\right]\left[\int e^{-bB(u,w)}dH(w)\right].$$
分類は一般の切断位置に適用できる。両側を鏡像として対応させるときは $L=2n$ を使う。

**Lean**　rank は BHP_arc を呼び出し、周期区間と任意の非空断面の積が充填されていれば、元の充填集合とその鏡像の和集合で倍幅の直方体が充填され、体積が厳密に増すことを証明する。これは元の充填と鏡像を共に保持できる範囲での議論である。

**手計算と残る形式化**　$L=2^k\ge4$ で $D\subset P$ の係数を $1/2$、他を1とする。$F(D)=\log Z_D-\log Z_L(b),\ w(D)=|D|$。面の反射は BHO_face。正負の開側の辺は置換と逆元化で対応し、鏡内接辺は固定。従って負側を正側に移して各側積分を $\sqrt{Z_L(b)}$ で割ると、二つの関数の積の積分は $e^{F(D)}$、それぞれの自乗積分は両側の反射複製 $D_\pm$ に対する $e^{F(D_\pm)}$ である。共有辺は $6L^3$ 本なので、各切断の添字を並べ直すと共通の確率空間を取れる。共有面は複製時にそのまま保持するから $w(D_+)+w(D_-)=2w(D)$。

一つ以上の指定面を閉包に含む単位四次元セルを充填とする。一面は余次元二方向の選択で四セルに接する。$F>0$ なら指定面は非空、$4w<L^4$ なら未充填セルが存在する。各辺が二の冪の全充填直方体のうち体積最大のものを選ぶ。ある幅 $s<L$ は $s\le L/2$ を満たす。その端で切ると箱は一閉側に含まれ、各証拠面も保持される。保持側の充填部分を鏡に写しても証拠面がある。この部分に rank を適用すれば、複製先の最大体積は元より大きい。捨てた側の元の指定を保持する必要はない。ここで必要な閉側の全リンクの測度同値、セルと面の実入射からの複製保存、最大候補の抽出を一つの cut に組む部分は未認証。

## 3　DLR と境界

**Lean**　rim は方向対の二座標で、周期側の巻く二帯と $\mathrm{Fin}\,L\sqcup\mathrm{Fin}(L-1)$、無限側で外側二層を加えた集合と上記に $\mathrm{Fin}\,L\sqcup\mathrm{Fin}\,L$ を加えたものの全単射を与える。box では共通内部和と二つの境界和の表示から BHP_surface, BHP_box に直接接続。実周期圧力の上下界と作用差上限を別途仮定しない。

**手計算と残る形式化**　箱 $\Lambda=[0,L)^4$ の全始点の辺を更新する。方向対 $i<j$ の入射面始点は $\Lambda\cup(\Lambda-e_i)\cup(\Lambda-e_j)$。二方向とも負の角は入射しない。内部共通部を除くと rim の二次元表示になり、残り二座標と六方向対を掛けるとそれぞれ $12L^3-6L^2$、$24L^3-6L^2$。面エネルギーは $[0,2]$ にある。正規化後の費用は $\exp(96bL^3-24bL^2)$ 以下となる。十分大きい二の冪 $L$ で各座標が $1,5,\ldots,L-3$ の星を選ぶと $L^4/256$ 本あり、面の重なりはない。部分集合の積で指定面係数が半減する。実際の Inc, Patch, Fan と上記の添字との輸送、正規化した局所比較比の同定はなお入力である。DLR のみで平行移動不変性を推論しない。$b\ge1$ に対し $L$ を選べる無限格子の議論と、体積の指定された調整列とを区別する。

## 4　実交換族の固定格子での散逸率（手証明、Lean 未認証）

BHE_exchange の存在命題から任意の証人を取ると群構造までは指定されない。以下はその証明中の BGV_chain による具体的な交換を選ぶ。中心リンクと周囲六本の三辺経路の形は Fan, Arm のものに固定する。30通りの相異なる順序対を等重みで用いる。

**作用群**　腕の18辺は $(i,\epsilon,k)$（横方向 $i=1,2,3$、側 $\epsilon=\pm$、経路中の番号 $k=0,1,2$）で添字付ける。二つの面 $(i,\epsilon),(j,\eta)$ の交換は横座標で転置 $(ij)$（$i=j$ は恒等）、側で $\epsilon\ne\eta$ なら全反転。辺番号を保ち、全反転時に $k=0,2$ の値を逆元化する。これは BGU_signed, BGV_chain の式および BHE_out から従う。他の辺は変えない。逆元化は二度で消え転置と可換なので作用群は $G_0=S_3\times C_2$。各転置と二種類の側符号の組はそれぞれ4回、純粋な側反転は6回現れる。生成元の作用が非自由でも次の評価に支障はない。

**一様軌道**　$R_s$ を引戻し、$P_s^0=(I+R_s)/2$ とする。正則表現の平均射影を $A_0$、$B=60A_0$、全成分が1の12次行列を $J_{12}$ とすれば、整数演算で
$$(B-12I)(B-24I)(B-36I)=3456 J_{12}.$$
実際に $B=30I+4\sum_{\tau\ {\rm transposition},\,c=0,1}R_{(\tau,c)}+6R_{(1,1)}$ であり、添付スクリプトは各成分を計算する。定数直交補での最大固有値は36。上限の等号は $\mathbf1_{\pi(1)=1}-\mathbf1_{\pi(1)=2}$ により実現。従って一様軌道のギャップは $2/5$。任意の不変確率測度 $\nu$ で各 $U$ に対し $g\mapsto f(gU)$ に正則表現の不等式を適用し積分する。各群元による変数変換から
$$\frac1{30}\sum_s\operatorname{dist}_\nu(f,K_s)^2\ge\frac25\operatorname{dist}_\nu(f,K)^2,$$
ここで $K_s=\operatorname{Fix}R_s$, $K=\bigcap_sK_s$。群平均は $K$ への直交射影である。添字は重複を含む。

**同じ Gibbs 測度への帰還**　固定した有限の $\beta$ で $\mu$ は任意の対象 Wilson DLR 測度。18辺集合を $D$ とし、$S$ はその入射面作用和。条件付き密度は $e^{-\beta S}$ の正規化である。全ての交換は $D$ 内で積 Haar を保ち、六中心面の作用の総和 $S_0$ を保存する。中心辺は固定、横方向の置換と一斉反転が六面を置換し、向きの逆転や共役で実指標は変わらない。従って比較用の確率測度
$$d\nu=Z_*^{-1}e^{\beta(S-S_0)}d\mu$$
は各交換で不変。実際に外側を固定すると $D$ 内の条件付き密度が $e^{-\beta S_0}$ に比例する。ここでは $\nu$ を別の物理系の Gibbs 測度として使わない。

入射面数は72。各辺から六つの面を列挙して始点と方向対で重複を除く整数検算を添えた。軸と横方向の組では中心面二枚、横へ延びる外隣二枚、横辺から軸の両外側へ延びる四枚、他の二横方向の正負位置で軸辺から延びる八枚で計16枚。横方向同士の組では高さ0,1に各四枚で計8枚。従って $3\times16+3\times8=72$。中心六面を除くと $0\le S-S_0\le132$。$\mu,\nu$ は有界密度比で同値であり、$m\le d\mu/d\nu\le M$ を $m/M\ge e^{-132|\beta|}$ で選べる。固定空間の集合は等しいが、直交補を同一視しない。BHE_invariant の射影最小性により $P_s$ は $\mu$ に関する PE であり
$$\begin{aligned}
\frac1{30}\sum_s\|(I-P_s)f\|_\mu^2
&\ge m\frac1{30}\sum_s\operatorname{dist}_\nu(f,K_s)^2\\
&\ge \frac{2m}{5M}\operatorname{dist}_\mu(f,K)^2.
\end{aligned}$$
特に $f\in K^{\perp_\mu}$ で散逸率は $\frac25 e^{-132|\beta|}$ 以上。固定 $\beta$ のこの族では近似不変単位ベクトルを排除できる。固定強結合範囲では同じ比較が一様になる。具体的な30交換と一様重みの仮定を外していない。軌道上の密度振幅を直接使えば改善の余地がある。$|\beta_n|$ が大きい場合にこの下限だけで $12ma_n$ を上回るとはいえない。

## 5　双対分解から混合へ（Lean）

dual は $r_i$ を密度比とし $g_i(T_i U)r_i(U)=-g_i(U)$ を使う。BHE_change と PE の不変性で $\int 2g_i P_i f=0$。平方の非負性から
$$2\langle g_i,f\rangle\le\|g_i\|^2+\|(I-P_i)f\|^2.$$
diss は非負確率重みの下で $\sum_i w_i g_i=cf$ ほとんど至る所、$\sum_iw_i\|g_i\|^2\le c\|f\|^2$ とすれば BHN_loss から
$$c\|f\|^2\le\|f\|^2-\sum_i w_i\|P_i f\|^2.$$
mix は $c=12ma_n$ に対するこの入力を使う。BHL_uniform が扱う近傍費用 CostL には CE の二乗射影減少量 $J$ が残る。PE の残差と $J$ を取り違えない。同じ測度で整列不足の指数モーメント上限 $M$ を仮定すれば BHM_second によって
$$\mathbb E(W_i-W_j)^2\le16e^{C_A}M/\beta_n^2.$$
所定の近傍予算、遠方の分解、初期値・距離、対称性とスケール条件で
$$\mathrm{Row}_n\le a_n C(A+4/m)^3\to0.$$
二乗平均評価だけでは近傍の符号付き和に必要な予算を含意しない。実調整列での双対分解費用と近傍予算の一様性は未証明。BGJ の反例、低次奇数項、BGU_tuned, BHD_obstruction の制限を保持する。元の Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian、スペクトル測度族を変更していない。熱浴更新・ユークリッド時間・物理実時間は区別する。$2/5$ はこの平均射影の一様軌道、$2-\sqrt3$ は六面グラフのギャップであり、物理質量ギャップではない。連続極限・非自明性・正の物理質量ギャップの同時実証は未完了。
