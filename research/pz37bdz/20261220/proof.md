# BDZ R3　空間的plaquetteの相関比と二格子転送作用素の実スペクトル

正本 `e994b2b15cd94036f8cc940efb1f728c3589185d` の `p4Q2PZ37BDZ_joint` は、$0<|\beta|\le 1/6912$ のもとでBDYの証人を引き継ぐ。以下で $n$ は二格子刻みの回数、$T$ は物理励起空間 $E=(\ker B^2)^\perp$ 上の制限作用素である。

## 相関比から残差へ

中心化した空間的plaquette $u$ とその真空直交OS像 $z=j(u)$ を取る。BDYが与える同じ測度と観測量について

$$
C_n=\int u(U)u(\tau_{-2n\hat0}U)\,d\mu(U)
=\|B^n z\|^2>0,\qquad R_n=\frac{C_{n+1}}{C_n}\uparrow r,
\qquad 0<r\le e^{-7/11520}.
$$

$x_n=B^nz$ とおく。自己共役性により $\langle x_n,B^2x_n\rangle=C_{n+1}$ であり、$\|B^2x_n\|^2=C_{n+2}$ でもある。BDZ_residual で二乗を展開すると

$$
\frac{\|(B^2-rI)x_n\|^2}{C_n}
=R_{n+1}R_n+r^2-2rR_n.
$$

右辺は零に収束する（BDZ_limit）。全ての $C_n$ が正なので、BDZ_unit で $v_n=x_n/\|x_n\|$ を構成できる。$\|v_n\|=1$ かつ $\|(B^2-rI)v_n\|\to0$ となる。

## 物理励起空間への制限

BDH_square と BDH_split により $B^2$ は自己共役で、その像は $E$ に含まれる。$x_{n+2}=B^2 x_n$ から、BDZ_shift は $w_n\in E$ を構成し、その周囲の空間での値が $v_{n+2}$ に一致することを示す。$T$ の作用をこの埋め込みで比較すれば

$$
\|w_n\|=1,\qquad \|(T-rI)w_n\|\to0.
$$

最初の $z$ が $E$ に属するという仮定は要らない。BDVの時刻零の射影補正は保持したままである。

## スペクトル所属

BDZ_spectrum は一般の実ノルム空間上の有界作用素 $P$ に対する補題である。単位ベクトル列 $a_n$ の残差が零に収束し、$rI-P$ が可逆なら、その逆 $S$ に対して $1\le\|S\|\|(P-rI)a_n\|$ となり矛盾する。さらに逆三角不等式から $r-\|P\|\le\|(P-rI)a_n\|$ を得る。

BDZ_transfer、BDZ_signal、BDZ_joint でこれを順に適用し、同一の相関比の極限について

$$
r\in\sigma_{\mathbb R}(B^2)\cap\sigma_{\mathbb R}(T),
\qquad 0<r\le\|T\|\le e^{-7/11520}
$$

を得る。ここで使うのは有界作用素環の実スペクトルである。$r$ が固有値であること、$r=\|T\|$、非有界Hamiltonianのグラフスペクトルへの移送、全体の正のスペクトル下端との一致は今回の結論に含めない。一格子転送の正値性や連続体極限も仮定していない。

## 検証履歴

[診断PR #8156](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8156) で、R1の実内積の書き換えと完備性に依存した上界の証明を修正し、R2で不要となった ring をR3で除いた。全8定理の文、局所記法、設定を維持した。R3のSandboxと別runnerの独立認証では実Lean MCPの全文評価を直接Leanに先行させた。[正式PR #8157](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8157) はLeanソース1本。実行ID、ZIP、公理集合、修復履歴、公開受領書の照合結果を [record.json](record.json) に保存した。
