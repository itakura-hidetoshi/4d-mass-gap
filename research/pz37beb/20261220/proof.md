# BEB R1　複素物理Hamiltonianと二格子転送作用素のスペクトル対応

$0<|\beta|\le 1/6912$ の無限体積 Wilson SU(2) 格子系を考える。正本 [a2ae4ff58603](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2ae4ff58603984f201662252f625a7576951fc4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalExactHamiltonianTransferSpectrumV5_PZ37BEB.lean) の `p4Q2PZ37BEB_joint` は、有限辺集合ごとの Gibbs 核の作用で不変な一つの確率測度 $\mu$ と、その OS 構成から得た転送作用素 $T$、複素物理 Hamiltonian のグラフ $Q$、半群 $W$ について、次の二つを同時に与える。

$$
\begin{aligned}
t>0 \quad &\Longrightarrow\quad
 \bigl(t+0i\in\sigma_{\mathbb C}(Q)\iff e^{-2t}\in\sigma_{\mathbb R}(T)\bigr),\\
\sigma_{\mathbb C}(Q)&=\{0\}\cup
  \left\{-\tfrac12\log r+0i\ \middle|\ r>0,\ r\in\sigma_{\mathbb R}(T)\right\}.
\end{aligned}
$$

ここで $B$ は真空直交部分への一格子時間並進の制限、$E=(\ker B^2)^\perp$、$T=B^2|_E$。左辺のスペクトルは、すべての $f,x$ に対し $Rf=x\iff(x,f+zx)\in Q$ を満たす全域有界複素線形作用素 $R$ が存在しない $z$ の集合である。右辺では有界作用素環の実スペクトルを用いる。$T$ は単射でも $0$ が連続スペクトルに入る可能性がある。対数の引数を正に制限し、真空の $0$ を別に加える。

## 1　有界レゾルベントによる同値

$V$ を励起 Hamiltonian $L$ の定義域とする。既証明の $G=\Phi(g)=(I+L)^{-1}$ には
$G(x+y)=x\iff\exists u\in V,\ u=x,\ Lu=y$
というグラフの特徴付けがある。$t>0$、$c=1+t$ とし、$c^{-1}I-G$ が可逆と仮定する。

`BEB_inverse` は $A=I-cG=c(c^{-1}I-G)$ と $D=A^{-1}G$ を用いる。$A$ の左右の逆等式から

$$
 Dz=x\iff Gz=x-cGx
 \iff G\bigl(x+(z+tx)\bigr)=x
 \iff x\in V,\ Lx=z+tx
$$

を得る。逆作用素と $G$ の可換性は仮定しない。$t\ne0$ なので、真空上の $-t^{-1}$ と $D$ を `BDO_inverse` で合わせれば $(0\oplus L)-tI$ の全域有界逆が得られる。対偶と `BEA_pole` を合わせた `BEB_resolvent` の結論は

$$
 t\in\sigma_{\mathbb R}(0\oplus L)\iff (1+t)^{-1}\in\sigma_{\mathbb R}(G)
 \qquad(t>0).
$$

## 2　転送作用素の復元

$[0,1]$ 上で $g(0)=e(0)=0$ とし、正の引数では

$$
g(r)=\frac{2}{2-\log r},\qquad e(s)=\exp(2-2/s).
$$

`BDN_continuous` は両関数の連続性と $e(g(r))=r$ を与える。点ごとの式から、ここで使う $g$ と既存のレゾルベントに使われた $g$ を一致させる。`BEB_step` で `BDH_step` の不等式を $E$ に制限する。これを `BDQ_calculus` に渡して $\Phi$ の単位・恒等関数・積の保存を得る。

`BEB_calculus` では `BDN_recover` によって $\Psi(\mathrm{id})=G,\ \Psi(e)=T$ を満たす連続汎関数計算を得る。`BDN_unique` が多項式との一致を与えるため、`BEA_calculus` を今度は $G,\Psi$ に適用できる。`BEB_reverse` は $s=(1+t)^{-1}\in(0,1)$ に対し

$$
s\in\sigma_{\mathbb R}(G)\Longrightarrow
e(s)=\exp(2-2(1+t))=\exp(-2t)\in\sigma_{\mathbb R}(T)
$$

を導く。二格子の時間差が指数の係数 $2$ に対応する。

## 3　同じグラフでの集合等式

`BEB_iff` は、直和座標の逆作用素の存在と実グラフ $P$ の逆作用素の存在との同値、および $P$ と $Q$ の実軸上の同値を使う。戻りの向きには `BEA_map` と `BEA_graph` による移送と $-\tfrac12\log(e^{-2t})=t$ を使う。

`BEB_spectrum` は、$0\in\sigma_{\mathbb C}(Q)$ と $\sigma_{\mathbb C}(Q)\subseteq\{0\}\cup[7/23040,\infty)$ を用いる。非零点は正の実数 $t$ に限られ、$r=e^{-2t}$ と置けば $t=-\tfrac12\log r$ となる。逆包含は真空と、任意の正の転送スペクトル点に対する BEA の結論から従う。

`BEB_lift` は BEA の複素化の構成を強化し、選んだ実グラフ $P$ の直和座標とのレゾルベント同値を結論に残す。`BDT_gap` で得た同じ $Q$ に、スペクトル対応、中心化した空間的 plaquette の有効質量、半群と偶数格子時刻の相関公式、零時刻補正を結び付ける。`BEB_joint` は `BDZ_joint` の証人にこの構成を適用する。測度の一意性から別々に選んだグラフを同一視する操作は含まない。

## 4　射程

正のスペクトル点には格子単位で $7/23040$ の下界がある。今回の集合等式だけから、特定の plaquette の有効質量が正のスペクトル下端に一致することや、正規化可能な固有ベクトルの存在は導いていない。$T$ のノルムを実スペクトル点として使う下端の同定は次段階に残る。一格子並進の正値性、奇数時刻の完全復元、面積則、弱結合域、連続体極限も対象外である。

## 5　検証

R1で9宣言すべてを認証した。候補の修復・再実行はない。BEAの履歴については、手元の事後照合で最初に7件すべてを索引に求めた。親検査が失敗版3件を修復受領書で検証し、残る成功版4件を索引に収録することを確認したため、両者を分けて再照合した。7件の実バイト、CRC、SHA-256、受領書が一致した。候補、評価器、CIの検査条件は変更していない。

[診断PR #8160](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8160) の [Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50582560607) と [別runnerの独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50583752580) で、実 Lean MCP 全文評価の後に直接 Lean を実行した。どちらでも全9宣言の公理集合が `Classical.choice`、`Quot.sound`、`propext` と完全に一致した。[正式PR #8161](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8161) の差分は認証済みの Lean ファイル1件。[正式Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50585171107) と [マージ後の公開・読戻し](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50586079244) の照合結果は [record.json](record.json) に記録した。
