# BDW R2 — 真空分離と格子連結相関

2026年12月20日 JST

## 証人と時間の規約

定理 `p4Q2PZ37BDW_joint` は $0<|\beta|\le 1/6912$ を仮定する。
BDV_joint から順に同じ測度 $\mu$、正時間側観測量空間 $D$、OS像 $j$、実物理部分空間 $M$、真空 $v$、複素Hamiltonianグラフ $Q$、複素半群 $W$ を取り出す。
FlowOS 内で同じ $W$ に ResultOS を追加し、既存の全結論を保存する。
時間 $t\ge0$ は物理的ユークリッド時間である。熱浴時間と区別する。

## 真空と励起

$\Omega=\iota v$、$c=7/23040$ と置く。第一引数が共役線形の内積で
$R x=\langle\Omega,x\rangle\Omega$、$x^\circ=x-Rx$ とする。
center と norm は規格化から $\langle\Omega,x^\circ\rangle=0$ と
$\|x^\circ\|^2=\|x\|^2-|\langle\Omega,x\rangle|^2$ を導く。
fix は自己共役性と真空固定から $\langle\Omega,W_tx\rangle=\langle\Omega,x\rangle$ を示す。
したがって $W_tR=RW_t=R$ であり、projection は $(W_t-R)x=W_tx^\circ$ とBDU由来の指数収縮を使って
$\|W_t-R\|\le e^{-ct}$ および作用素ノルム収束を得る。

decay の結論は次式である。

$$
\begin{aligned}
\langle x,W_ty\rangle-\langle x,\Omega\rangle\langle\Omega,y\rangle
 &=\langle x^\circ,W_ty^\circ\rangle,\\
|\langle x^\circ,W_ty^\circ\rangle|
 &\le e^{-ct}\|x^\circ\|\|y^\circ\|
 \le e^{-ct}\|x\|\|y\|.
\end{aligned}
$$

第一式では左の真空係数の複素共役に注意する。第二式ではCauchy–Schwarzと真空直交部分での収縮を使う。

## 同一測度の格子相関

$f,g\in D$ は実観測量とする。$\pi:H\to M$ は直交射影、$\Pi$ は周囲空間に戻した射影とし、
$F_f=\iota\pi j(f)$、$r_f=j(f)-\Pi j(f)$ と置く。
mean はBDVの全格子時刻公式で第一引数を定数1、時刻を零とする。
embed は $r_f\perp M$ と $v.val=j(1)$ を用いた期待値の移送を可能にする。apply により
$\langle\Omega,F_f\rangle=\langle F_f,\Omega\rangle=\mu(f)$ を得る。

$$
C_{2n}(f,g)=\int f(\Theta U)g(\tau_{-2n\hat 0}U)\,d\mu(U).
$$

grid ではBDVの射影補正を保持する。

$$
C_{2n}(f,g)-\mu(f)\mu(g)=
\langle F_f^\circ,W_{2n}F_g^\circ\rangle+
\mathbf 1_{n=0}\langle r_f,r_g\rangle.
$$

$n>0$ なら絶対値は $e^{-7n/11520}\|F_f^\circ\|\|F_g^\circ\|$ 以下である。
$n=0$ で対角成分を取ると

$$
V_{\rm OS}(f)=C_0(f,f)-\mu(f)^2=\|F_f^\circ\|^2+\|r_f\|^2.
$$

pair は二成分のCauchy–Schwarzを平方差 $(ad-bc)^2\ge0$ から示す。これを物理成分と残差のノルムに適用すると、零時刻を含むすべての自然数 $n$ について

$$
|C_{2n}(f,g)-\mu(f)\mu(g)|
\le e^{-7n/11520}\sqrt{V_{\rm OS}(f)}\sqrt{V_{\rm OS}(g)}.
$$

## 適用範囲

BDVの複素グラフスペクトル下界と今回の相関評価が同一の存在証人で成立する。
この格子単位の下界の最適性、正エネルギー固有状態、一格子転送の正値性、奇数時刻の復元、通常のGibbs分散との一致、面積則、弱結合・連続体極限は結論に含めない。
