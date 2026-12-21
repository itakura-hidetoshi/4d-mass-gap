# PZ37BEU R1　非孤立性と局所残余有効質量

## 対象と結論

無限体積 Wilson SU(2) 格子系で $0<|β|≤1/6912$ とする。[BET R2](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8198) の証人をそのまま使う。$E$ は複素物理 Hamiltonian のスペクトルの正の実エネルギー部分で、$b=\min E=-\log\|T\|/2$。$u$ はゲージ不変局所観測量、$C_u(n)$ は物理時間 $2n$ の相関、$\mu_u$ は同じ観測量の正エネルギー測度。熱浴時間はこの $n$ に含めない。

$$R_u(n)=e^{2nb}C_u(n)-\mu_u(\{b\}),\qquad S_u=\operatorname{supp}\mu_u\cap(b,\infty).$$

$R_u(1)>0$ と $S_u\ne\varnothing$ は同値。この条件のもとで局所残余有効質量を $m_u^+=\inf S_u$ とする。$b$ が $S_u$ の集積点なら、$b\notin S_u$ であっても $m_u^+=b$ が可能である。

$$m_u^+=\max\{m\in\mathbb R:\ \forall k\in\mathbb N,\ R_u(k+1)\le e^{-2k(m-b)}R_u(1)\}.$$

これは指数上界の最良定数による質量の特徴付けである。隣接相関比の極限との同一性は今回の定理には含まれない。

### 同一観測量での判定

各 $u$ と $d>0$ について次の三条件が同値。

1. $\mu_u((b,b+d))>0$。
2. ある $k\in\mathbb N$ で $R_u(k+1)>e^{-2kd}R_u(1)$。
3. $R_u(1)>0$ かつ $m_u^+<b+d$。

右端にのみ原子がある場合は開区間内の正質量にならない。$k=0$ は等号なので、違反を検出する $k$ は必ず正である。

### 全局所観測量からの判定

$$\begin{aligned}
b\text{ が }E\text{ で非孤立}
&\iff \forall d>0\ \exists u\ \exists k,\ R_u(k+1)>e^{-2kd}R_u(1)\\
&\iff \forall d>0\ \exists u,\ \mu_u((b,b+d))>0\\
&\iff \operatorname{IsGLB}(\{m_u^+:R_u(1)>0\},b).
\end{aligned}$$

実数上の最大下界という命題を使うため、空集合の sInf の規約から結論が生じない。観測量は $d$ ごとに変わってよい。非孤立性と下端原子の存在は別の条件であり、ここから下端の連続スペクトル所属を結論しない。

## Lean 証明の経路

宣言の接頭辞は `MGAP4D.MathlibAnalytic.p4Q2PZ37BEU_`。

| 宣言 | 内容 |
|---|---|
| rate | BET_lower から帯域質量の消失を得る。支持点の任意の開近傍には正の質量があるため、消失は $S_u$ の下界 $b+d$ を与える。BET_upper で逆向きを閉じる。 |
| active | BET_residual と支持の性質から正の残余を判定。残余初項がゼロなら BET_upper の $d=0$ から全減衰率が成立し、支持点の存在と矛盾。 |
| optimal | 非空かつ下に有界な $S_u$ に isGLB_csInf を適用し、rate の下界判定を最大指数率へ移す。 |
| band | rate の否定と optimal を使い、同一観測量について三条件を接続。 |
| break | BET の孤立性判定を否定し、量化順序を保持する。 |
| glb | 任意の右近傍からの近似と最大下界の同値。 |
| family | BEP 由来の支持閉包を使って共通下界を導き、局所判定を全体に接続。 |
| joint | BET_joint の Gibbs 測度、OS 完備化、転送作用素、複素グラフと測度族を再利用。エネルギー・エントロピー競合、Yoshida 型混合、既存の BER・BES・BET の各結論を保持。 |

[診断 #8199](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8199) ／ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50915674992) ／ [正式 PR #8200](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8200)。識別子と監査証拠は record.json に収録。

## 認証

初回で両 runner の実 Lean MCP、直接 Lean、独立照合に合格。標準公理 Classical.choice、Quot.sound、propext の一致を全8宣言で確認した。[正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50919489182) の追加成果物8件と [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50922574139) の受領書を再照合した。[マージ後のソース](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/702c3f4fc23fcf1bad5a8e601d5287ed90ccec7f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSNonIsolationOptimalResidualMassV5_PZ37BEU.lean) と並列検査対象のバイトは一致した。
