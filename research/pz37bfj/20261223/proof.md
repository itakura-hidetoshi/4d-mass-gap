# PZ37BFJ　エネルギー区間ごとの質量と実時間相関

## 有限正測度に対する評価

実直線上の有限正 Borel 測度 $\rho$ と幅 $h>0$ に対し、
$I_k=[kh,(k+1)h)$、$m_k=\rho(I_k)$、$P(h)=\sum_{k\in\mathbb Z}m_k^2$ と置く。
$Q(h)=(\rho\otimes\rho)\{(x,y):|x-y|\le h\}$ は BFI の閉じた近接条件を保つ。

**geometry**　$D_j=\bigcup_k I_k\times I_{k+j}$ とする。各点 $x$ の区間番号は $\lfloor x/h\rfloor$。同一区間の点対の距離は $h$ 未満である。番号が2以上離れれば距離は $h$ より大きい。そこで

$$D_0\subseteq\{|x-y|\le h\}\subseteq D_0\cup D_1\cup D_{-1}.$$

端点の原子を省略する必要はない。隣接区間の点対には距離が $h$ を超える組も含まれるので右は包含とした。

**strip**　各 $j$ で左側の区間が互いに素だから、積測度の可算加法性により
$$(\rho\otimes\rho)(D_j)=\sum_k m_km_{k+j}.$$
有限な積測度から実数への変換と級数の収束を証明する。Lean の HasSum により総和の値と収束を同時に確保する。

**bounds**　$j=0$ のとき右辺が $P(h)$。整数の平行移動は全単射なので $\sum_k m_{k+j}^2=P(h)$。各項で $2m_km_{k+j}\le m_k^2+m_{k+j}^2$ を用いれば、どの $D_j$ の質量も $P(h)$ 以下である。三つの集合の被覆から

$$P(h)\le Q(h)\le3P(h).$$

**iff**　従って $P(h)\le Ch$ が十分小さな正の $h$ で成立すれば $Q(h)\le3Ch$。逆方向は同じ定数でよい。BFI_iff と BFI_dyadic を合成すると、$F(t)=\int e^{-itx}\,d\rho(x)$ に対して

$$P(h)=O(h)\iff Q(h)=O(h)\iff F\in L^2(\mathbb R)\iff\sum_{n\ge0}\int_{[2^n,2^{n+1})}|F(t)|^2\,dt<\infty.$$

## 同じ Wilson 系への接続

**family・joint**　$0<|\beta|\le1/6912$ について BFI_joint の Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian のグラフ、ゲージ不変局所スペクトル測度 $\rho_u=\mathrm{PushEK}(\nu u)$ を保持する。同じ $\nu$ の上で BFF の結論を使う。上の線形上界から $\rho_u\ll\lambda$ が従う。さらにその測度が非零なら絶対連続成分も非零となる。

BFE・BFD・BFC・BFB によって $\lambda(E)=\infty$、ある $0<a<c$ で $[a,c]\subseteq E$、$M=\lceil a/(c-a)\rceil a$ として $[M,\infty)\subseteq E$ が従う。その複素埋め込みは本質スペクトルに属し、各点について特異 Weyl 列、非 Fredholm 性、非孤立性が従う。

一つの非零局所測度でこの仮定を満たすことは未証明である。エネルギー・エントロピー競合と Yoshida 型空間混合から区間質量を評価する接続は今後の課題である。熱浴時間での緩和、ユークリッド時間での減衰、物理実時間での二乗可積分性を区別する。

## 認証履歴

[診断PR #8232](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8232) の [R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51236428406) で両runnerとも1035行の無限和の変換に失敗した。R2では ENNReal.tsum_toReal_eq を用いて各項の実数化と和の実数化を結んだ。定理文と記法を保ち、変更は証明中の1行に限定した。

[R2 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51239548898) の両runnerがR1の失敗証拠を照合し、Lean MCP と直接 Lean を通過した。6宣言の公理集合はそれぞれ Classical.choice、Quot.sound、propext。[正式PR #8233](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8233) と [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51246977527) で同一ソースを検査した。

[正本](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/366eb01a9c5f30a6d7b17fb301e88e50709f22a6) の [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51251834256) では正式出力を再利用し、再ビルドなしのインポート検査を行った。記録対象は各改訂版の当該実行である。証拠パック展開後に python3 verify.py でファイルのSHA-256と内部ZIPのCRCを確認できる。Leanの再実行は含まない。
