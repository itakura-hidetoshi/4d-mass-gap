# BEK R4　ゲージ不変局所観測量による励起スペクトルの測度論的復元

[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8179) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/cdca738fdced7eff027cbb5d3d27ebcb81caa413/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGaugeInvariantSpectralMeasureSupportV5_PZ37BEK.lean) ・ [認証記録](record.json)

## 定理と対象

$0<|\beta|\le 1/6912$ の無限体積 Wilson SU(2) 格子系で、BEJ の Gibbs 測度、熱浴のエネルギー・エントロピー評価、Yoshida 型空間混合、OS 完備化、二格子転送作用素 $T$、複素物理 Hamiltonian のグラフ $Q$ を保つ。時間変数に用いるのは OS 構成による物理時間である。

ゲージ不変な非負時刻局所観測量 $u$ の中心化された複素物理ベクトルを $\xi_u$ とする。既存の直和表示 $J$ で $x_u=(J^{-1}\operatorname{Re}\xi_u)_2$ を取る。BEI の中心化の等式から虚部は零である。BEK_joint は同じ $I$ を実現する $J$ を取り、全観測量について同時に測度族を与える。

## 転送変数上の表現

BEK_square と BEK_measure は BDM の実連続汎関数計算 $\Phi$ の乗法性と自己共役性を用いる。非負連続関数は連続な平方根の二乗なので、$h\mapsto\langle x_u,\Phi(h)x_u\rangle$ は正線形汎関数となる。実 Riesz–Markov–Kakutani 表現により $[0,1]$ 上の有限測度 $\nu_u$ を得る。

$$
\int h\,d\nu_u=\langle x_u,\Phi(h)x_u\rangle,\qquad
\int h^2\,d\nu_u=\|\Phi(h)x_u\|^2 .
$$

半群則 $T=U(1)^2$ と BDH_step で BDM_calculus を適用し、多項式上の一致と一様稠密性により、既存の $\Phi$ との等号を証明した。

## スペクトル外の排除

BEK_local では $r\notin\sigma(T)$ に対し $d(s)=r-s$ と置く。$\Phi(d)$ は可逆である。可逆元の開性により、十分小さい $\varepsilon>0$ を取り、$d$ を $[-\varepsilon,\varepsilon]$ に切り詰めた $k$ に対しても $\Phi(d-k)$ が可逆になる。$h=(\varepsilon-|d|)_+$ は $h(r)>0$ かつ $(d-k)h=0$ を満たす。したがって $\Phi(h)=0$ である。BEK_bound は二乗積分の式から $h=0$ が $\nu_u$ ほとんど至る所で成立することを示し、連続性により $r$ を台から除く。

## エネルギー変数への移送と復元

$$
m(r)=-\tfrac12\log r,\qquad
\mu_u=m_*(\nu_u|_{(0,1]}) .
$$

この制限は $r=0$ に形式的な有限エネルギーを割り当てることを防ぐ。BEK_push は $\|T\|\le e^{-7/11520}$ から、各台が閉集合 $\{t\ge7/23040\mid e^{-2t}\in\sigma(T)\}$ に入ることを示す。

逆に正のスペクトル点 $t$ を含む任意の開集合 $U$ について、BEJ を $U\cap(0,\infty)$ に適用する。BEJ_transport による直和表示と真空成分の消滅から、ある $u$ と窓関数 $h$ について $\Phi(h)x_u\ne0$ となる。BEK_hit は $\mu_u(U)=0$ なら $h(0)=0$ と窓の台の条件から二乗積分が零になることを示す。よって $\mu_u(U)>0$ である。BEK_family は正測度開集合と台の交わりを用いて次を得る。

$$
\overline{\bigcup_{u\in D^G}\operatorname{supp}\mu_u}
=\{t\in\mathbb R\mid 0<t,\ t\in\sigma(H_{\mathbb C})\}.
$$

Lean では右辺のスペクトル所属をグラフ $Q$ に対する逆作用素の不存在で記述する。観測量は領域に依存してよい。作用素値の Borel 射影族、特定の plaquette による下端達成、下端固有状態、連続体極限はこの定理の範囲外である。

## 検証履歴

R1 では局所記法の ν.restrict が識別子として捕捉され、FamilyEK がセクション終了後に使えなかった。R2 で (ν).restrict と明示し、セクション終端を移した。R2 では零測度集合の補集合、作用素ノルムの単位元、半群則の書換えに診断が残った。R3 では二重否定を明示し、スペクトル所属から空間の非自明性を導き、半群則の適用箇所を指定した。R3 で残った診断は BEK_hit の未使用の完備性仮定のみ。R4 はこの補題に限り omit [CompleteSpace E] in を指定し、不要な暗黙引数を除いた。明示した8定理文を保存し、警告検査を維持した。


Sandbox と独立認証はそれぞれ runner 1000455268 と 1000455270 で実行。両方で実 Lean MCP、直接 Lean の順に全8宣言を検査し、各宣言で Classical.choice、Quot.sound、propext の3種を確認した。正式CIの監査も一致した。公開後のキャッシュ読戻しは exact_no_build_imports_success。

[R1 失敗](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50676303533) ・ [R2 失敗](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50677358856) ・ [R3 失敗](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50678670514) ・ [R4 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50679862905) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50681535802) ・ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50682828322) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50683946347)
