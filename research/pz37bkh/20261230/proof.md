# PZ37BKH R4　規格化Wilson二事象と相関総和

2026年12月30日 JST。親 [BKG R3](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/a23b83bdbd65059b96df4c2b424bf7c759292cfd)。新規18定理、系列累計1,599件（親記録1,581件に加算）。[Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/11f20db701819445fa702db9857d09d971284c07/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedEventsV1_PZ37BKH.lean)。宣言の共通接頭辞は p4Q2PZ37BKH_。紙上での適用と障害証明は認証件数に含めない。実調整列での一様性、連続極限での非自明性と正の物理質量の同時実証は未完了。

## 1　正規化と二事象

方向3に間隔2で並べた $(1,2)$ 面の規格化実トレースを $X_i$ とし、$F_N=(N^{-1}\sum X_i-m)/\sigma$ とする。相関総和の問題では $m=\mathbb E X_0,\ \sigma^2=\operatorname{Var} X_0>0$ を用いる。直線平均自身の標準偏差で割ると求める下界を規格化に含めてしまう。

center は $|X|\le1$ と正の分散から $|m|<1$ を得る。一面の正の分散は BKG_variance の $N=1$。任意の $0<d<(1-|m|)/\sigma$ と $\varepsilon=\pm1$ に対し
$$G_\varepsilon(t)=\min(1,\max(0,(\varepsilon t-d)/d))$$
とする。gate は BKG_extreme の中心元配置で正となるこの連続関数が有限辺だけに依存することから、BCU_positive によってブロック更新不変測度で $\mathbb E G_\varepsilon(F_N)>0$ を示す。各 d が調整列で共通に選べるか、積分が一様正かは別の問題である。

## 2　時間相関を使わない下界の導出

以下は Lean の mix、seed、push、two、sum、survival をこの順に適用する。各符号で証人は異なってよい。

1. 有限ブロックで積Haarを保つ連続対合 $T_i$、連続実残差 $R_i$ を与え、$3d\le\varepsilon F_N(T_iU)+dR_i(U)$ を確かめる。例えば平均応答 $\varepsilon\mathbb E F_N(T_iU)\ge3d$ が一面ずつ計算できれば、$R_i=\varepsilon(\mathbb E F_N(T_iU)-F_N(T_iU))/d$ と置ける。別の上側残差でもよい。
2. 各残差の二乗平均を $\|\sum q_z r_z\|^2$ で上から評価する。近傍数 M、局所二乗上界 D、遠方内積の絶対値上界 $C e^{-ma\,\mathrm{dist}}$（ここで m は減衰定数）、$0<a\le A$ のもとで BKE_near と BKE_mix が与える条件は
$$[MD+C a^{-3}(A+2/m)^3]\sum q_z^2\le1/2.$$
これを満たせば $h_i=(1-R_i^2)_+$ の積分は $1/2$ 以上。物理距離での指数減衰では $a^{-3}$ の損失がある。一次元の直線平均に三次元の上界を無条件に流用して小さくなるとは言えない。
3. $R_i^2<1$ 上で作用による密度比を $e^{-k_i}$ 以上とする。$g_i=h_i\circ T_i$ を構成すると $g_i>0$ の点では $\varepsilon F_N\ge2d$。従って $\sum g_i\le J$ なら $\sum g_i\le JG_\varepsilon(F_N)$。BKG_entropy をコスト $k_i+\log2$ で使う。正の確率重み $w_i$ について
$$\sum_i w_i(k_i+\log2+\log w_i)\le L
\quad\Longrightarrow\quad
\mathbb E G_\varepsilon(F_N)\ge e^{-L}/J.$$
4. BKF_events により $\mathbb E F_N^2\ge d^2e^{-L}/J$。sum は L² への写像と有限和の可換性を証明する。軸交換・定常性・偶数時刻の OS 同定によるグラム表示を入力し、BKG_prefix から
$$\frac1N\sum_{j<N}\|A^j y\|^2\ge\frac{d^2e^{-L}}{2J}.$$
直接の相関総和仮定はない。d の一様正下界、L と J の一様上界を実調整列で与える変換と残差の構成は未解決。とくに元の観測の大きな分散を仮定して残差の小ささを作ることは許されない。

### 反例と適用範囲

$\beta=0$ の積Haarでは異なる対象面は独立で、一面トレースは中心反転で平均0、分散は正。規格化後 $b_0=1,b_j=0$（$j>0$）である。二事象は各有限長で生きるが $S_N/N=1/N$。obstruction は絶対相関和上界 D があれば $vN\le2D$ を示す。混合は変換後の残差に適用する。元の観測に格子距離で一様な可和混合を要求すると、求める結論を排除する。

## 3　中心反転族の限界（新しい紙上証明、Lean未認証）

無限格子、標準 Wilson 重み、並進不変 DLR 解、$\beta\to+\infty$ と $N\to\infty$ を仮定する。全6方向の一面エネルギー期待値の最大を $\eta_\beta$ とする。後述の箱評価により $\eta_\beta\to0$。各変換は対象面のうち固定部分集合 I を選び、それぞれの基点から出る方向1の辺に $-I_2$ を掛けるとする。選択は配置に依存しない。これは積Haar保存対合である。以下で $n=|I|$。

**必要な支持の大きさ。** push の到達条件を積分すると、中心化と Cauchy–Schwarz によって
$$2n/(N\sigma)\ge|\mathbb E(F_N\circ T_I-F_N)|\ge (3-1/\sqrt2)d.$$
BJY_local の一面下界より $\sigma\ge1/(\sqrt{18}(1+864\beta))$。従って $\beta\ge1$ なら
$$n\ge\alpha N/\beta,\quad
\alpha=(3-1/\sqrt2)d/(2\sqrt{18}\cdot865)>0.$$

**作用費用。** 選択辺は間隔2なので一枚の基本面が選択辺を二本含むことはない。影響される $6n$ 面の和を $H_I=\sum(1-\chi_p)$ とすれば、$\mathbb E H_I\le6n\eta_\beta$。Markov より $H_I>3n$ の確率は $2\eta_\beta$ 以下。一方 $R_i^2<1$ は少なくとも確率 $1/2$。$\eta_\beta<1/4$ なら両条件 $H_I\le3n,\ R_i^2<1$ を満たす配置が存在する。その点の密度比は
$$\exp[-2\beta(6n-H_I)]\le e^{-6\beta n}.$$
ゆえに push で使える $k_i$ は $6\beta n$ 以上である。

**重複を含めた利得上界。** 同一変換の枝数を $m_I$ とする。重複度の点別上界を $T_I U$ で評価して μ で積分すれば $m_I/2\le J$。BKA_entropy と組合せ上界から
$$e^{-L}/J\le \sum_i e^{-k_i}/(2J)
\le\sum_{n\ge\alpha N/\beta}^{N}\binom Nn e^{-6\beta n}.$$
$\binom Nn\le(eN/n)^n$ と $\log(e\beta/\alpha)\le3\beta$ により右辺は $e^{-3\alpha N}/(1-e^{-3\beta})$ 以下。固定 d ではこの族による保証値は消える。d を正の下限以上で動かす場合も、支持の必要条件に実際の d を用いれば $d^2 e^{-c d N}$ 型の上界になる。

これは中心反転と上記の証明方法に限定した障害である。相関そのものの消失、配置依存変換、一般の SU(2) 小回転については結論しない。C60 や DO η の共同忠実性だけではこの作用費用や重複度は評価できない。

## 4　有限反射、条件付き分散、低温評価

- face は法線高さ $z+t$ に関して正方向の二増分が0か1のとき、両開半空間に達する面が高さ $-1,0,1,0$ を持つことを示す。split は BJY_cyc と群の逆元で横断面を二経路の積にする。box は鏡変数 b を固定した半空間の作用を f に吸収し BKG_cross を適用してから、非負重みで b を積分し正の Z で割る。実際の箱では連続性、可積分性、鏡変数を含む積測度への変換が必要。全辺の再添字付けと元の Wilson 積分の同一性は紙上の段階にある。
- limit は固定した連続反射と連続観測の二次形式について弱収束で非負性を移す。各固定試験で十分大きい箱の正値性があればよい。極限測度の存在や一意性はこの定理の結論に含まれない。
- pair は BJY_local で $q=1,f=-m,g=0$ とした対辺の条件付き分散評価。scatter は直交和を扱う。対辺二本を a,c、固定辺を B,D として $x=aB,y=c^{-1}D^{-1}$ と変換し、残る各五面を巡回・逆元でそろえる。対象面は間隔2なので各組の条件付き分布が積に分かれる。正の条件付き分配関数で割り、条件付き中心を引けば組間の交差項は零。従って生の平均の分散は $1/[18N(1+864|\beta|)^2]$ 以上。格子全体でのこの変数変換と条件付き独立性の適用は紙上。
- gibbs は $Z\ge e^{-\beta M}$ のとき $\beta\mathbb E_\beta H\le\beta M+1$ を指数関数の接線不等式から得る。箱内部辺集合 D を単位元近傍（Haar 質量 q）に制限すれば内部 I 面は各 $\epsilon$ 以下、境界 B 面は各2以下。従って $M=\epsilon I+2B+|D|\log(1/q)/\beta$ でよい。辺長 R で割る体積は $R^4$。平行移動不変性で一方向の面に絞り、$R\to\infty$ で $\eta_\beta\le6\epsilon+4\log(1/q)/\beta$。次に $\beta\to\infty$、最後に $\epsilon\downarrow0$。この数え上げと極限の合成は紙上。cold は生の平均が上端1に期待値で近づくとき二乗平均でも近づくことを証明する。$\sigma$ で割った後の結論は出ない。

## 5　有限帯と強圧性

joint は $v=d^2e^{-L}/J$ 等で直線分散下界を得た後、稠密部分空間の単位ベクトルで $ca\le1-\|A^2x\|^2$、$ca\le1$ なら BJZ_dense で作用素ノルムの差を $ca/2$ 以上にする。BKG_joint の時間窓、尾部誤差 $\le v/8$、$\delta\le4ak$、$2k\le vN/4$ 等の下で
$$W\ge v/8,\qquad c/4\le-\log\|A^2\|/(2a)\le\log(4/v)/\delta.$$
真空直交空間への適用では A の同定、実スペクトル尾部評価、稠密試験での一様強圧性が必要。単一観測の生存から全方向の強圧性を推論しない。

## 6　認証と公開

[診断 R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52627294673) の積分の型と式の照合、[R2](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52628743604) の平均の除算、[R3](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52630176129) の補題名を修復。全宣言文を維持。[R4](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52631698354) の Sandbox と独立runnerで Lean MCP・直接Leanが成功。両者の公理は Classical.choice、Quot.sound、propext のみ。[正式PR #8723](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8723) の [Lean検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52633176308) と今回の統合前12項目が成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52634361123) は exact_no_build_imports_success。識別子とハッシュは同階層の record.json に記載。
