# PZ37BKD　偶数時刻のWilson観測と有限窓の相関総和

親は [BKC R2 #8703](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8703)、正本 1f8a2a7053e7a6f34c8470abf2f422331714f994。Lean 宣言は p4Q2PZ37BKD_ で始まる。下記の紙上の合成と実調整列への適用条件を区別する。

## 1　観測代表と正の範囲

represent は、反射正値構成の行列要素公式、試験族による分離性、種 f の偶数時間移動が D に属することを入力する。時刻零の行列要素で各移動の像を比較し、分離性から全 i で j(pᵢ)=A^(2i) j(f) を導く。BKC_wilson で非負係数の有限族の二ステップ核に対し負部総和 R=0。D の閉性と分離性の実証は別に要る。選んだ代表の像の一意性を代表の一意性へ強めない。

extend は、既存の単一種の非負錐と二ステップで交差項が非負となる追加点すべてを、各生成元との試験で特徴付ける。自己項は二乗ノルム。追加点どうしは再試験が必要。例えば A=I、種 (1,0)、候補 (1,2) と (1,−2) は個々に許容されるが相互の積は −3。全候補を含む最大族は一般には存在しない。

collect は時刻ラベル t のファイバーで係数を合算し元の有限和を保存する。逆向きの道は SU(2) の逆元で実トレースが保存され、中心化にも同じ定数を使えると確認してから同じラベルへ送る。別の種や時刻の線形従属まで解消する標準形は未証明。符号付き冗長分解 2v−v の負部はそのまま残す。C60 の対称操作を格子の閉路作用と同定する写像、DO η の平行な修正と本件の Hilbert 試験を結ぶ忠実な関手は未構成。ここでは実際の分離仮定を明示した。

## 2　分子と分母の分離

自己共役 A、単位ベクトル y に対し $b_i=\|A^iy\|^2$ とおく。kernel は BJW_move で等時刻グラムを $b_{i+j}$ に移す。expand は BFO_average、kernel、BKC_even から $v=\sum q_i A^{2i}y$ の分母と二ステップ分子をそれぞれ $b_{i+j}$ と $b_{i+j+1}$ の加重和に展開する。非零時は差を分母で割れば継承資料の比の恒等式になる。

等係数 $0\le i<N$ に限定すると window は $S_N=\sum_{i<N} b_i$ に対し
$$S_N=\langle y,v\rangle\le\|v\|,\qquad
\|v\|^2-\langle v,A^2v\rangle=S_N-\sum_{i<N} b_{i+N}\le S_N.$$
分子の和は片方の添字で望遠和になる。したがって $S_N>0$ なら損失は $1/S_N$ 以下。rate は $aN\ge1,\ S_N\ge hN,\ h>0$ から
$$Z=\langle v,A^2v\rangle/\|v\|^2\ge1-a/h.$$
これは正規化した二ステップ核。A の一ステップへ符号を戻せない。収縮なら $\|v\|\le N$ なので規格化後も元の y との重なりは h 以上。

## 3　独立入力と循環の判別

entropy は BKA_entropy の試験確率 w、経路費用 cost と予算 L を再利用する。事前に選んだ経路について $N\sum e^{-cost}\le S_N+bad,\ bad\le Ne^{-L}/2$ なら $h=e^{-L}/2$ を使える。未知の総和を使って確率や費用を正規化する方法は独立入力を与えない。固定 q の $A=qI$ なら $(1-q^2)S_N\le1$。fixed は $a<h(1-q^2)$ で $S_N<h/a$ を証明する。

prefix は単調な $0\le b_i\le1$ の最初の k 項を 1、残りを $b_k$ で抑え、$k\le hN/2$ で $b_k\ge h/2$ を与える。band は収縮性で単調性を導き、$b_k\le W+err,\ err\le h/4$ から元の y に $W\ge h/4$ を与える。従って総和下界自体は正時間の相関生存に匹敵する。これを生存の結論から逆算して入力しない。

紙上の尺度選択は $0<h\le1,\ N=\lceil1/a\rceil,\ k=2\lfloor hN/4\rfloor$。$a\le h/8$ で $2ak\ge h/2$。$U=A^2=e^{-2aH}$ のスペクトル表示が使えれば BJV_band の指数尾を $M=(2/h)\log(4/h)$ で抑えられる。核は無限エネルギーへ分離する。正の下限 $ca\le1-\|U\|$ が別にあれば rate と BJU_reverse で $c/2\le m_a\le1/h$（$a/h\le1/2$）。逆に真空直交上でも $A=I$ の例は低損失だけから正の質量が出ないことを示す。BJU_exclusion により固定強結合の一様収縮とも両立しない。

## 4　実Wilson列で検証する独立な一層条件（紙上）

同一時間面の実中心化観測 F に対し、定常性、反射による時間零面の固定、OS 二ステップ相関公式を仮定する。$V=\mathbb E F_0^2>0$ とすると
$$1-b_1=\mathbb E[(F_2-F_0)^2]/(2V)$$
が $y=j(F)/\sqrt V$ に対して成立する。中間面で可測な予測量 P を置く。両端で $\mathbb E[(F_t-P)^2]\le aDV/2$ が独立に示せれば二乗の三角評価から $1-b_1\le aD$。BKB_power を U に使うか、正の収縮のスペクトルで $b_i\ge b_1^i$ を使えば $aD\le1/2,\ a\le1$ のとき $S_N/N\ge e^{-4D}$。この経路は長時間相関を入力しない。ただし元の観測の一層損失条件は有限帯生存より強く、BKC_mixture の小さな低エネルギー成分を救えない。

具体的候補は局所面の平均 $F=\sum c_x F_x$ とその中間面への平行移動。残差 $r_x=F_{x,t}-P_x$ の近接対は二乗平均の積の平方根、遠隔対は中心化後の Yoshida 型包絡 $C_\beta e^{-m_\beta d}$ を使う。例えば非負の対称上界行列の最大行和が $aDv/2$ 以下、$V\ge v\sum c_x^2$ なら $2|c_xc_z|\le c_x^2+c_z^2$ で上記条件を満たす。遠隔の小ささだけでは対角項を制御できない。overlap は窓の局所近似 z に対し指数誤差が $S_N/2$ 以下なら重なりが $S_N/2$ 以上と証明する。混合からノルム誤差への移送には局所条件付き期待値などの追加評価が必要。

BJC の時間希釈、BJK の共有辺、BJN の鎖、BJR〜BJT の二箱交換、BJY〜BJZ の対辺障害を回避する実測度・調整結合・一様定数は未構成。BJV〜BKC の各反例を保持する。実調整列、全真空直交空間の強圧性、連続極限とその非自明性はいずれも未証明。

## 5　認証記録

[診断 R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52536979263) の represent と band を修復した。時刻零の格子移動と作用素のべき乗の書き換えを明示した。定理文12件は維持した。[R2](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52538550293) は両runnerで Lean MCP と直接 Lean が成功。公理は Classical.choice、Quot.sound、propext のみ。[正式PR #8706](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8706) の統合前12項目は全件成功。[Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c8c8cf3fdc34a0bbf1c6bdcfed013ef313351bc0/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTimeWindowV1_PZ37BKD.lean) と [公開処理](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52541815310) を参照。詳細は同じディレクトリの record.json に記録する。
