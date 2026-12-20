# BDY R2　空間的plaquetteの偶数時刻相関と有効質量

正本 `11966140a118f1cfe05c6dbd858ca804cd55d3f6` の `p4Q2PZ37BDY_joint` は、$0<|\beta|\le 1/6912$ のもとでBDXの同一証人に次の観測量を加える。

## 観測量と測度

BDJの基準plaquetteを軸0と軸2の交換で空間内に移し、基準plaquetteの平均を引いた実観測量を $u$ とする。BDY_seed はBDJの反射不変性、平均零、二格子相関の厳密正値性を取り出す。BDG_measure でGibbs測度の一致を示し、有限支持の条件からBDXの観測量空間に入れ直す。別々のOS完備化の同一視は用いない。

BDW_mean によって $z=j(u)$ は真空直交空間 $K$ に属する。以下で $n$ は二格子刻みの回数である。BDY_signal は反射不変性と全自然数時刻のOS公式を使う。

$$
C_n=\int u(U)u(\tau_{-2n\hat0}U)\,d\mu(U)
=\langle j(u),A^{2n}j(u)\rangle=\|B^nz\|^2.
$$

ここで $C_1$ がBDJの Ctwo に当たる。$C_0$ は射影前のOSノルムの二乗であり、BDVの時刻零の射影残差は保持される。

## 相関比と最良の幾何減衰率

$y=B^nz$ と置く。自己共役性から $C_{n+1}=\langle y,B^2y\rangle$ となる。BDY_moments はCauchy–Schwarzと作用素ノルム上界から

$$
C_{n+1}^2\le C_n C_{n+2},\qquad C_{n+1}\le e^{-7/11520}C_n
$$

を得る。$C_1>0$ と第二式から $C_0>0$、第一式の帰納から全項が正になる。BDY_positive により $R_n=C_{n+1}/C_n$ は単調非減少で、極限 $r=\sup_n R_n$ は $0<r\le e^{-7/11520}$ を満たす。

BDY_lower は任意の $k,n$ について $C_{k+n}\ge C_k R_k^n$ を示す。もし $q>0$ に対して $C_n\le Lq^n$ が全時刻で成立し、ある $R_k>q$ があれば、$(R_k/q)^n\le Lq^k/C_k$ となり矛盾する。BDY_sharp と BDY_shape により

$$
C_0R_0^n\le C_n\le C_0r^n,\qquad
(\exists L\in\mathbb R,\ \forall n,\ C_n\le Lq^n)\iff r\le q\quad(q>0).
$$

したがって格子単位の有効質量 $-\frac12\log R_n$ は単調非増加で、$-\frac12\log r\ge 7/23040$ に収束する。係数 $1/2$ は時間差が二格子であるために入る。

## 適用範囲と検証

最良性はこの観測量の偶数時刻列に限る。全物理空間の正のスペクトル下端との一致、正規化可能な固有状態、一格子転送の正値性、面積則、連続体極限は結論に含めない。

診断PR [#8154](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8154) でR1の累乗展開の誤りを修正し、8定理の文と局所記法・設定を維持した。R2はSandboxと別runnerで実Lean MCP全文評価、直接Lean評価の順に通過した。正式PR [#8155](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8155) の変更は認証済みLeanファイル1本。各ZIP、標準3公理、実行IDと公開受領書は [record.json](record.json) に記録した。
