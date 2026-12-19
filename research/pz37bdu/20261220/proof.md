# BDU R1 — 複素物理半群と右生成作用素の定義域

[正式PR #8138](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8138) ・ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/f8d53ec6b4fd2f907bd928ff8c7df8688613a6b2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalComplexSemigroupGeneratorV5_PZ37BDU.lean)

## 主結果

$0<|\beta|\le 1/6912$ の Wilson SU(2) 格子理論で、物理実 Hilbert 空間 $M=\operatorname{ran} I$ とその複素化 $M_\mathbb C$ を使う。実物理半群を $S$、正の実 Hamiltonian のグラフを $P$、複素化したグラフを $Q$ とする。非負実時間 $t$ について

$$W_t(x+iy)=S_tx+iS_ty$$

を構成した。複素グラフ $Q$ と半群 $W$ は EvolveOS の同一の存在証人に結び付いている。

$$ (x,y)\in Q\ \Longleftrightarrow\
\lim_{h\downarrow0} h^{-1}(W_hx-x)=-y.$$

したがって $\operatorname{Gen}_+(W)=-H_\mathbb C$ で、両辺の定義域は完全に一致する。$W_t=e^{-tH_\mathbb C}$ はこの生成作用素による半群の表記である。独立に構成した非有界スペクトル汎関数計算の指数関数との比較は本定理に含めていない。

## 証明の構成

1. **lift・laws**　WithLp 2 の両成分へ同じ実連続線形写像を作用させる。複素スカラーの実行列表示から複素線形性が従う。時刻零と半群則を座標ごとに移す。
2. **adjoint・positive**　複素内積の四つの実内積に実自己共役性を適用する。$W_t=W_{t/2}^{*}W_{t/2}$ から正値性が従う。ここで $W_1$ と一格子転送作用素の同一性を仮定しない。
3. **bound・decay**　両成分のノルム評価を二乗して加える。複素真空 $\Omega=(v,0)$ との直交は各成分の $v$ との直交を与える。したがって $x\perp\Omega$ なら $\|W_t x\|\le e^{-7t/23040}\|x\|$ となる。
4. **limit・generator**　直和から積への連続線形同値とその逆で右差分商の収束を移す。複素の極限が存在することと両実成分の極限が存在することが同値になる。実グラフの右生成作用素との一致を各成分で使い、負号を保って $Q$ を復元する。存在量化した極限値の符号を反転させると定義域の集合等式が得られる。
5. **flow・joint**　強連続性を各軌道から移し、真空固定と実埋め込みへの制限を示す。BDT_joint が保持する PhysicalOS の内部から $J,S,P$ を取り出し、同じ $P$ へ BDT_gap を適用する。得られた $Q$ をそのまま BDU_flow に渡す。別々の存在証人の一致を仮定していない。

## 適用範囲と検証

時刻2では実部分に $S_2=A^2|_M$ が保持される。これは物理的ユークリッド時間の半群である。熱浴時間との同一視、複素時間への解析接続、格子間隔の極限、弱結合への外挿は行っていない。

[Sandbox #8136](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8136) と [独立認証 #8137](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8137) で実 Lean MCP 全文評価を直接 Lean に先行させた。10宣言すべてで標準3公理が一致した。実行ID・成果物・受領書の固定値は record.json に収録した。
