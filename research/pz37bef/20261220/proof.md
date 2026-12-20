# BEF R3　ゲージ不変な局所観測量による物理質量ギャップの同定

2026年12月20日 JST

## 結論

固定格子の無限体積 Wilson SU(2) 系で $0<|\beta|\le 1/6912$ を仮定する。$D$ は非負時刻の有限個の辺に依存する実連続観測量の空間とする。$D^G$ はすべての頂点ゲージ変換に対して各配位で不変なものの族である。時刻零反射を $\Theta$、時間並進の作用を $\tau$ とし、BEF の符号規約で

$$
C_u(n)=\int u(\Theta U)\,u(\tau_{-2ne_0}U)\,d\mu(U)
       -\left(\int u\,d\mu\right)^2
$$

と置く。$C_u(1)>0$ のとき $r_u=\lim_{n\to\infty}C_u(n+1)/C_u(n)$ が存在し、$m_u=-\tfrac12\log r_u$ と書ける。BEF_joint は同じ測度、同じ二格子転送作用素 $T$、同じ複素 Hamiltonian のグラフに対して

$$
\{m_u:u\in D,\ C_u(1)>0\}
=\{m_v:v\in D^G,\ C_v(1)>0\}
$$

および

$$
\inf_{v\in D^G,\ C_v(1)>0}m_v
= -\tfrac12\log\|T\|=m_{\rm gap}\ge 7/23040
$$

を与える。集合は、観測量と比の極限を証人に持つ値で定義している。下端が特定の観測量で達成されるとは仮定していない。

## 証明の要点

**1　片側だけにゲージ変換を施す。** 頂点ゲージ場 $h$ に対して $k(x)=h(x-e_0)$ を $x_0>0$ に、$k(x)=1$ を $x_0\le0$ に置く。BEF_cut は、反射側の辺の両端の時刻がともに零以下であり、1格子先の辺の両端は正であることを使う。時間方向の辺では反射に伴う始点の移動も含めて確かめる。したがって反射側は変わらず、並進側には元の $h$ が作用する。

**2　平均後も支持と1格子の相関を保つ。** $v(U)=\int u(h\cdot U)\,dh$ を全頂点ゲージ群の正規化Haar測度で定める。BEF_average は BCV_orbit と BCV_average を使い、$v$ が同じ有限辺集合で局所的であり、点ごとにゲージ不変であることを示す。BEF_shift は BCP_invariant に対応する測度保存性を使って変数変換し、BEF_pair は連続性とコンパクト性から積分可能性を得てFubiniの定理を適用する。任意の $f\in D$ に対し

$$
\langle j(f), A j(v)\rangle=\langle j(f), A j(u)\rangle
$$

が成立する。$A$ はOS完備化上の1格子作用素である。

**3　転送後のベクトルを同定する。** BEF_step は全局所族の像 $j(D)$ の稠密性を使って $A j(v)=A j(u)$ を得る。BEF_reduce は $A$ の自己共役性と真空固定性、BDW_mean を使い、平均値の一致と $C_v(n)=C_u(n)$ をすべての $n\ge1$ で導く。ここで必要な稠密性はBEEに含まれる。ゲージ不変族の稠密性を追加仮定していない。

**4　値の集合を比較する。** BEF_values は正信号条件を保存し、正の添字で商の列が一致することから極限を移す。逆の包含は $D^G\subseteq D$ による。BEF_joint はBEEの存在証人を順に取り出して保持し、BED由来の最大下界を集合の等式で移送する。

## 適用範囲

一般に結論から直接得られるのは $j(u)-j(v)\in\ker A$ である。$j(u)=j(v)$ や $C_u(0)=C_v(0)$ は結論に含めない。個別の Wilson loop や plaquette に限定した下端達成、孤立固有値の存在、面積則、弱結合極限、連続体極限は未証明である。熱浴時間と物理時間の区別はBEEから維持した。

## 修復と検証

[診断PR #8168](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8168) で8定理の文を維持した。R1では CutEF の記法事前検査と積分の書換え、R2では不要なタクティク列と変数変換の式の展開に伴う計算量超過を記録した。R3は一般の測度保存写像に対する積分の等式を局所補題に切り出した。評価器、時間上限、計算量上限は維持した。

[Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50622457089) ／ [別runner独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50623870965)

[正式PR #8169](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8169) ／ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50625386346) ／ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50626432580)

Sandbox と独立認証の runner ID は 1000455099 と 1000455105。両方の実 Lean MCP と直接 Lean、および正式 CI で、全8定理の各公理集合が Classical.choice、Quot.sound、propext と一致した。正式統合コミットは 69fbdfbce97cab06e8be412564695526d69b252b。実行識別子と証拠ハッシュは同じディレクトリの record.json に収録した。
