# BDT R2 — 物理 Hamiltonian の複素自己共役性とスペクトルギャップ

[正式 PR #8135](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8135) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/95151404b57ba3b8c63b9f984203ea80c2e6b430/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalComplexHamiltonianGapV5_PZ37BDT.lean)

## 結論と適用条件

Wilson SU(2) 格子理論で $0<|\beta|\le 1/6912$ とする。BDS の物理 Hilbert 空間 $M_{\mathbb C}$ 上で、実 Hamiltonian のグラフ $P$ を複素化した $Q$ が、稠密定義閉自己共役作用素 $H$ を定める。格子時間を単位として

$$\ker H=\mathbb C\Omega,\qquad
0\in\sigma(H)=\{t+i0:t\in\sigma_{\mathbb R}(P)\}
\subseteq \{0\}\cup[7/23040,\infty).$$

右端の区間は複素平面内の実軸上にある。下界の最適性や正の離散固有値の存在は含まない。

## グラフと内積

graph は $((x_1,x_2),(y_1,y_2))\in Q$ を両方の $(x_j,y_j)\in P$ で定める。複素スカラー作用に関する閉性は P の実線形性から従う。domain は連続射影による閉集合の逆像の共通部分、実グラフの単価性、稠密集合の積の像を使う。

adjoint は mathlib の Submodule.adjoint に対し $Q^*=Q$ を示す。逆向きの包含には二成分の交差項も含めて実随伴条件を四回使う。随伴から元のグラフへの包含には虚部が零の試験対を代入し、実部・虚部の条件を分離する。

vacuum と energy は真空線の複素化と次の評価を与える。

$$\operatorname{Im}\langle x,Hx\rangle=0,\qquad
\operatorname{Re}\langle x,Hx\rangle\ge(7/23040)\|x-\langle\Omega,x\rangle\Omega\|^2.$$

## 通常の非有界作用素スペクトルとの対応

Lean の InvC は全空間上の有界複素線形写像 R について
$$Rf=x\iff (x,f+zx)\in Q$$
を要求する。右辺は $x\in D(H)$ かつ $(H-zI)x=f$ そのものである。任意の f に x=Rf を代入すれば全射性が、二つの解に同値を適用すれば単射性が従う。逆に単射・全射で逆が有界なら、その逆を R に取る。このため InvC の否定で定めた集合は通常の閉作用素のスペクトルである。$zI-H$ を使う流儀では逆写像の符号だけが変わる。Lean ではこのグラフ定義で結論を述べており、有界作用素環の spectrum は使用していない。

real は実逆作用素を両成分へ適用する。逆向きには実ベクトルの埋め込みと第一射影で逆作用素を取り出す。

lower は内積の虚部と Cauchy–Schwarz から $|\operatorname{Im}z|\|x\|\le\|(H-zI)x\|$ を得る。nonreal は完備なグラフ Q 上で $F(x,y)=y-zx$ を考える。$b=|\operatorname{Im}z|>0$ のとき
$$\max(\|x\|,\|y\|)\le [1+(1+|z|)/b]\|F(x,y)\|.$$
よって F は単射で値域は閉じている。値域に直交する w は $(w,\overline z w)\in Q^*=Q$ を満たすため、共役点での下界から零となる。全射性が従い、F の連続線形逆の第一射影が R である。第一成分に対する元の下界で $\|R\|\le 1/b$ を得る。

gap は非実数を除外し、実軸上の同値を使って集合の等式を証明する。joint は BDS_joint の存在証人からグラフ、真空、実半群を取り出して適用する。実グラフは右生成作用素の負号に対応し、二格子時刻で $S_2=A^2|_M$ を保持する。

## 範囲と検証

熱浴時間と物理時間の同一視、一格子転送作用素の正値性、Wilson loop 面積則、弱結合・連続体極限は仮定にも結論にも追加していない。

R1 の停止箇所は稠密像の補題名、零対の所属、零スカラーの型の差である。R2 は10定理の文、局所記法と設定を保持した。各工程の SHA、実行 ID、受領書ハッシュは record.json を参照。
