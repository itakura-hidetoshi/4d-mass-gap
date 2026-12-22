# PZ37BEW R1　有限時刻と極限の残余相関比による孤立性判定

無限体積 Wilson SU(2) 格子系で $0<|β|≤1/6912$ とする。$E$ は複素物理 Hamiltonian の正の実エネルギースペクトル、$b=\min E$ は物理質量下端。BEV R2 と同じ Gibbs 測度、OS 完備化、転送作用素、複素グラフとゲージ不変局所測度族を使う。相関の時刻は二格子物理時間であり、熱浴時間と区別する。

$$R_u(n)=e^{2nb}C_u(n)-\mu_u(\{b\}),\quad
r_u(n)=R_u(n+1)/R_u(n),\quad n\ge1.$$

$R_u(1)>0$ の観測量だけを使う。BEV はこの条件で分母の正値と $r_u(n)\nearrow q_u=e^{-2(m_u^+-b)}\in(0,1]$ を保証する。Lean では $D_u(k)=R_u(k+1)$ として $k=0$ から扱う。

## 同じ観測量での有限時刻判定

任意の $d>0$ とゲージ不変局所 $u$ について

$$\mu_u((b,b+d))>0\iff R_u(1)>0\ \land\ \exists n\ge1,\ r_u(n)>e^{-2d}.$$

BEU により左辺は $R_u(1)>0$ かつ $m_u^+<b+d$ と同値。BEV により質量不等式は $q_u>e^{-2d}$ と同値。単調収束する列では極限がしきい値を厳密に超えるとき、かつそのときに限って有限項がしきい値を超える。右端に等しい場合を除くため厳密不等号が必要になる。

## 大域判定

$Q$ を有効な全観測量の極限値集合、$P$ を同じ観測量の全有限時刻の比の集合とする。どの有限項も対応する極限以下にあり、全有限項の上界は極限でも保たれる。従って両集合の上界集合は一致する。

$$b\text{ が }E\text{ で非孤立}\iff\operatorname{IsLUB}(P,1)\iff\operatorname{IsLUB}(Q,1).$$

実際、BEU の帯域検出条件を使うと、任意の $d>0$ に対して $e^{-2d}$ を超える有限項があることが非孤立性と同値になる。任意の $x<1$ に対して $\max(x,0)<y<1$ を選び $d=-\log(y)/2$ とすれば、$x$ は上界になれない。逆に $1$ が最小上界なら $e^{-2d}<1$ は上界になれない。

$Q$ が非空なら $\sup P=\sup Q$ であり、上限が 1 なら非孤立、1 未満なら孤立。$Q$ が空なら $P$ も空で $b$ は孤立する。空集合の実数上の sSup の規約には依存しない。

各 $d$ に対して観測量と時刻は変わってよい。特定の有限個の測定から孤立性を認証するものではない。下端の実際の孤立性、下端原子の有無、連続体極限は未決定。

## Lean 宣言と証拠

接頭辞は `MGAP4D.MathlibAnalytic.p4Q2PZ37BEW_`。cross と local が有限時刻への移行、lub が指数しきい値と最小上界、bounds が上界集合の一致、sup と test が非空・空の場合、family が BEU・BEV の接続、joint が Wilson の存在証人の保持を担う。joint はエネルギー・エントロピー競合と Yoshida 型混合の条件も継承する。

[診断 #8203](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8203) ／ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50944504883) ／ [正式 PR #8204](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8204) ／ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50948614469)

[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50950579713) ／ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3482e3dc9be2ff4f546169a32c5b4cebd48a4a61/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSResidualRatioSupremaIsolationV5_PZ37BEW.lean)。初回で両台が合格し、全8宣言の公理は Classical.choice、Quot.sound、propext と一致。GitHub の正本を読み戻し、検証対象とのバイト一致を確認した。識別子と受領書は record.json に収録。
