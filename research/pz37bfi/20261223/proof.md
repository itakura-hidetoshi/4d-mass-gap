# PZ37BFI　近接エネルギー対と実時間相関の二乗可積分性

## 判定条件

実直線上の有限正 Borel 測度 $\rho$ に対して

$$F(t)=\int e^{-itx}\,d\rho(x),\qquad
Q_\rho(h)=(\rho\otimes\rho)\{(x,y): |x-y|\le h\}.$$

Lean では有限な積測度の実数値を Measure.real で取り、右側からの線形上界を
$\exists C\ge0,\ \exists r>0,\ \forall h\in(0,r],\ Q_\rho(h)\le Ch$
と展開している。この条件は $F\in L^2(\mathbb R)$ と同値であり、BFH の二進時間区間での二乗積分の総和可能性とも同値である。ゼロ測度もこの同値に含む。

## 同じ窓から両向きを得る

**p4Q2PZ37BFI_kernel**　$0\le b\le1$ で、$[-2,2]$ 上で 1、$|x|\ge3$ で 0 となる滑らかな関数をとる。$D=\int b$ は $1\le D\le6$ を満たす。正規化した近似恒等核は $b(x/h)/(hD)$ である。証明では正規化定数を残したまま核の重なりを扱う。

mathlib の Fourier 変換は位相に $2\pi$ を含む。$w(t)=|\widehat b(t)|^2$ とおくと、$w$ は連続かつ可積分で $0\le w(t)\le w(0)=D^2$。平行移動の Fourier 変換と Schwartz 空間の Plancherel 等式によって

$$k(z)=\int b(x-z)b(x)\,dx=\int w(t)e^{-2\pi itz}\,dt.$$

$|z|\le1$ なら $x\in[0,1]$ で両因子が 1 である。$|z|>6$ なら両因子が同時に非零になる点はない。従って
$\mathbf1_{|z|\le1}\le k(z)\le6\mathbf1_{|z|\le6}$。

**p4Q2PZ37BFI_window**　$h>0$ を固定する。被積分関数の絶対値は $w(ht)$ で、その積分は $\rho(\mathbb R)^2\int w/h$ と有限である。Tonelli による可積分性判定と Fubini による順序交換で

$$Q_\rho(h)\le
\iint k((x-y)/h)\,d\rho(x)d\rho(y)
=h\int w(ht)|F(2\pi t)|^2\,dt
\le 6Q_\rho(6h).$$

**p4Q2PZ37BFI_iff**　線形上界があれば $0<h\le r/6$ に対して中央の時間積分は $36C$ 以下である。右側から $h\to0$ とし、非負の被積分関数 に Fatou の補題を適用して $D^2\int |F(2\pi t)|^2\,dt\le36C$。逆に二乗可積分ならすべての $h>0$ に対して $Q_\rho(h)\le h D^2\int |F(2\pi t)|^2\,dt$。変数の定数倍は二乗可積分性を変えない。

**p4Q2PZ37BFI_dyadic**　同じ測度について BFH_iff と合成する。境界の原子を捨てる処理は用いない。

## Wilson 系への条件付き適用

**p4Q2PZ37BFI_family と p4Q2PZ37BFI_joint**　$0<|\beta|\le1/6912$ で BFH_joint の Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian のグラフおよびゲージ不変局所測度 $\rho_u=\mathrm{PushEK}(\nu u)$ をそのまま使う。線形上界により BFF の同じ測度についての絶対連続性が従う。さらに一つの $u$ で $\rho_u\ne0$ と線形上界が両立すれば、その絶対連続成分は非零である。

BFE・BFD・BFC・BFB までの結論を BFF の局所定理から引き継ぐ。$\lambda(E)=\infty$ かつ、ある $0<a<c$ で $[a,c]\subseteq E$。$M=\lceil a/(c-a)\rceil a$ とすると $[M,\infty)\subseteq E$ で、複素数への埋め込みは本質スペクトルに含まれる。各点に特異 Weyl 列が存在し、非 Fredholm 性と非孤立性が従う。

エネルギー・エントロピー競合と Yoshida 型空間混合からこの条件を満たす非零の局所測度を得ることは未解決である。熱浴時間の混合とユークリッド時間の指数減衰から物理実時間の二乗可積分性は推論していない。半直線の無条件の存在、下端の孤立性、散乱、連続体極限について新たな結論はない。

## 認証履歴

診断PR #8230 で6宣言の定理文と局所記法を固定した。R1 は指示関数の可積分性、複素数への埋め込み、G と無限大記号の衝突など18件の診断。R2 は積分の定数倍、実不等式、ENNReal.ofReal の連続性で4件。R3 は積分と共役の交換で1件。R4 は integral_conj を等式の合成で適用した。両runnerでそれぞれ過去3回分の失敗ZIPを照合し、修復受領書を生成した。

- [R4 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51213342816) で両runnerの Lean MCP と直接 Lean が成功。6宣言の公理集合は各々 Classical.choice、Quot.sound、propext。
- [正式PR #8231](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8231) と [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51221134918) で同じソースを検査。
- [統合コミット](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/fc13066f836b6698878116cfba56febe2aa65ef2) と [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51225823654) で正式ビルド出力を引き継ぎ、再ビルドなしでインポートを検査。record.json は各版の対象実行を収録し、同じPRで再起動した旧版の重複実行は含めない。
