# PZ37BFE　ゲージ不変局所観測量の絶対連続成分と本質スペクトルの半直線

$0<|\beta|\le 1/6912$ の無限体積 Wilson SU(2) 格子系を扱う。$E$ は正の実エネルギースペクトル、$S$ は物理 Hamiltonian の本質スペクトル、$\lambda$ は実直線のルベーグ測度である。

## 対象と主張

既存のゲージ不変局所観測量 $u$ に対する転送スペクトルの測度を $\nu_u$ と書く。証明で分解するのは、これを正の転送パラメータに制限したうえで $r\mapsto-\frac12\log r$ により押し出した有限エネルギー測度 $\rho_u$ である。これが Lean の PushEK に当たる。

$$
\exists u,\ (\rho_u)_{\mathrm{ac}}\ne 0
\ \Longrightarrow\
\lambda(E)=\infty,\quad
\exists M>0,\ [M,\infty)\subseteq E .
$$

同じ半直線の複素数への標準埋め込みが $S$ に含まれる。端点を含む各点について特異 Weyl 列、非 Fredholm 性、非孤立性が成立し、任意の $z\in S$ を加えた点にも伝わる。

## 証明

1. **BFE_split**　有限測度 $\rho$ を $\rho_{\mathrm{s}}+f\lambda$ と分解する。特異部分は $\lambda$ と互いに特異である。$f\lambda=0$ は、$\rho$ が $\lambda$ と互いに特異であること、および Radon–Nikodym 微分 $f$ が $\lambda$ に関してほとんど至る所ゼロであることのそれぞれと同値である。固定版 mathlib の Lebesgue 分解を適用した。
2. **BFE_support**　$\rho$ の支持 $K$ は閉集合であり $\rho(K^c)=0$ である。もし $\lambda(K)=0$ なら $K^c$ が互いに特異であることの証人になり、絶対連続部分はゼロとなる。従って非零の絶対連続部分があれば $\lambda(K)>0$。$K\subseteq E$ なら単調性から $\lambda(E)>0$ を得る。
3. **BFE_family**　既証明の $E=\overline{\bigcup_u\operatorname{supp}\rho_u}$ から各支持の包含を得る。[BFD](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8219) の測度二分法と区間抽出を使い、$[a,c]\subseteq E$、$0<a<c$ と $M=a\lceil a/(c-a)\rceil$ を得る。半直線が存在しなければ全ての $\rho_u$ が $\lambda$ と互いに特異であることも導く。
4. **BFE_joint**　BFD の存在証人を保持し、同じ測度族の存在量化の内側で BFE_family を適用した。Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian のグラフ、局所測度族は共通である。BFA の加法閉性に至るエネルギー・エントロピー競合と Yoshida 型空間混合の成果、および BFB・BFC の本質スペクトル判定を継承する。熱浴時間と物理時間の同一視は行わない。

## 適用限界

非零の絶対連続部分を持つ観測量の存在は仮定に残る。半直線の存在だけからそのような観測量を逆に取り出せるとは主張しない。また、特異測度には純点成分と特異連続成分の両方があり得る。スペクトル集合の形状からスペクトル型全体は確定しない。弱結合や連続体極限への拡張も未証明である。

## 認証

[診断PR #8220](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8220) の [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51065008387) は R1 で成功。2つの独立した runner で Lean MCP と直接 Lean の順に検査し、4宣言の公理はそれぞれ Classical.choice、Quot.sound、propext のみに一致した。[正式PR #8221](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8221) の [正式Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51073318462) と [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51077506336) が成功した。統合コミットは a82ea9e1d299a4a8bc8398e6dc12879546804cec。[認証記録](record.json) に検証用マージ、統合ツリー、各受領書と監査の結果を収録した。
