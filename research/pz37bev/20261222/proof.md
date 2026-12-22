# PZ37BEV　残余相関比による残余有効質量の復元

## 物理系と観測条件

無限体積 Wilson SU(2) 格子系、$0<|β|≤1/6912$。[BEU R1](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8200) の同一 Gibbs 測度、OS 完備化、二格子転送作用素 $T$、複素物理 Hamiltonian、ゲージ不変局所観測量の測度族を保つ。$b=-\log\|T\|/2$ は正のスペクトル下端。$C_u(n)$ の時刻は物理時間 $2n$ で、熱浴時間とは区別する。

$$R_u(n)=e^{2nb}C_u(n)-\mu_u(\{b\}),\qquad m_u^+=\inf(\operatorname{supp}\mu_u\cap(b,\infty)).$$

$R_u(1)>0$ のとき、すべての $n≥1$ について $R_u(n)>0$ である。Lean では $D(k)=R_u(k+1)$ とおき、$n=0$ の相関表示を仮定しない。

$$\frac{D(k+1)}{D(k)}\nearrow q_u=e^{-2(m_u^+-b)}\in(0,1],\qquad
b-\frac12\log\frac{D(k+1)}{D(k)}\searrow m_u^+.$$

矢印は等号を許す単調収束を表す。単一の有効な観測量で $q_u=1$ ならその残余支持の下限は $b$。逆に全体で非孤立であっても、ある一つの観測量が下限を達成するとは BEU からは言えない。下端の実際の孤立性、原子の有無は未決定。

## 証明の流れ

$\nu=\mu_u|_{(b,\infty)}$、$x(t)=e^{-2t}$、$F(n)=\int x(t)^n\,d\nu(t)$ とする。以下の宣言には共通の接頭辞 `MGAP4D.MathlibAnalytic.p4Q2PZ37BEV_` が付く。

1. `convex` は $a=F(n)>0$、$c=F(n+1)$ に対し $x^n(ax-c)^2≥0$ を展開し積分する。$c^2≤aF(n+2)$ を得る。
2. `shape` は $b≥7/23040$ から $x≤e^{-7/11520}$ を得る。$F(1)>0$ から $F(0)>0$ を導き、対数凸性と正値性を同時に進める。BDY_shape の仮定が揃い、未補正の相関比の単調性と正の極限が従う。
3. `scale` は BET_residual と BEM_scale により $D(k)=e^{2(k+1)b}F(k+1)$ を得る。`ratio` は隣接比に残る因子 $e^{2b}$ を明示して極限を移す。
4. `optimal` は比の極限 $q$ が全隣接比の上界であることから $D(k)≤q^kD(0)$ を示す。逆向きに BEU の最良指数上界へ BDY_sharp を適用し、$m_u^+=b-\log(q)/2$ を得る。
5. `limit` は対数の単調性と正の極限での連続性から、各時刻の質量推定値の単調収束を導く。`family` は BEU の最大下界と最良減衰率を用いる。`joint` は BEU_joint の証人をそのまま返し、エネルギー・エントロピー競合と Yoshida 型混合を含む従来の結論を保持する。

## 修復と公開

[診断 #8201](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8201) で R1 の両台が積分加法性の書換えに失敗した。R2 では Pi.add_apply で関数の加算を各点で展開する1行を追加した。8宣言の定理文と局所記法は不変。旧 R1 の再起動分を別に保存した。

[R2 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50926743569) ／ [正式 PR #8202](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8202) ／ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50930553585) ／ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50932785007)。標準3公理の一致とマージ後ソースの同一性を確認。受領書は record.json に収録。
