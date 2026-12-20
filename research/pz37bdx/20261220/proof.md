# BDX R2 — OS分散とGibbs分散の差、Wilson loopの時間相関

2026年12月20日 JST

## 同一測度での比較

Wilson SU(2) 無限格子上で $0<|\beta|\le 1/6912$ とする。
p4Q2PZ37BDX_joint は BDW_joint の存在証人を順に再利用する。
同じ DLR 測度 $\mu$、正時間側有限支持実連続観測量の空間 $D$、OS像、物理半群と複素Hamiltonianグラフを保持する。
BDB_invariant をこの $\mu$ に適用し、時間零格子点反射 $\Theta$ の測度保存を得る。

実連続観測量 $f$ に対して

$$
V_\mu(f)=\int f^2\,d\mu-\mu(f)^2,\qquad
V_{\rm OS}(f)=\int(f\circ\Theta)f\,d\mu-\mu(f)^2.
$$

difference で連続性とコンパクト性から積分可能性を確認し、反射による二次モーメントの保存と平方の展開を使う。

$$
V_\mu(f)-V_{\rm OS}(f)=\tfrac12\int (f\circ\Theta-f)^2\,d\mu.
$$

compare と grid で $f\in D$ の場合に BDW の零時刻公式を適用する。
物理的な中心化成分と射影残差のノルム二乗の和が $V_{\rm OS}(f)$ なので
$0\le V_{\rm OS}(f)\le V_\mu(f)$ となる。一般の観測量で両分散の一致は仮定しない。

## 偶数格子時刻

$f,g\in D$ と $n\in\mathbb N$ に対して
$C_{2n}(f,g)=\int f(\Theta U)g(\tau_{-2n\hat 0}U)\,d\mu(U)$ と書く。
BDW の OS 分散評価と平方根の単調性から

$$
|C_{2n}(f,g)-\mu(f)\mu(g)|
\le e^{-7n/11520}\sqrt{V_\mu(f)}\sqrt{V_\mu(g)}.
$$

時刻零を含む。指数係数は二格子刻みで $2(7/23040)$ である。

## Wilson loop

閉じた有限歩道 $p$ の規格化 Wilson loop を $W_p$ とする。BCO_observable により歩道の辺集合に局所的で、絶対値は1以下である。unit は確率測度であることから $V_\mu(W_p)\le1$ を得る。
両閉路の支持辺の基点時刻がすべて非負なら、loops は反射付き連結相関を $e^{-7n/11520}$ で上から抑える。

さらに全支持辺が時刻零にあり、方向が時間方向でない場合、slice は反射で各辺が固定されることから $W_p\circ\Theta=W_p$ を導く。
この条件を両閉路に課すと $V_{\rm OS}(W_p)=V_\mu(W_p)$ であり、

$$
\left|\int W_p(U) W_q(\tau_{-2n\hat0}U)\,d\mu(U)
-\mu(W_p)\mu(W_q)\right|\le e^{-7n/11520}.
$$

この評価は格子上の時間分離に関するもの。閉路が張る面積に関する面積則、奇数時刻の物理半群による復元、ギャップ下界の最適性、連続体極限は結論に含めない。
