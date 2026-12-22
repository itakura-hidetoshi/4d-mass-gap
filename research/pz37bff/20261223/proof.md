# PZ37BFF R6　実時間相関の二乗可積分性による局所スペクトル測度の判定

## 仮定と結論

有限正 Borel 測度 $\rho$ に対し $F(t)=\int e^{-itx}\,d\rho(x)$ と置く。
$F\in L^2(\mathbb R,dt)$ なら $\rho\ll\lambda$。さらに $\rho\ne0$ なら Lebesgue 分解の絶対連続成分は非零である。一般測度の部分には格子模型の仮定を要しない。

## Fourier 規約と有界性

固定版 mathlib の Fourier 変換は指数に $-2\pi i tx$ を用いる。$G(t)=F(2\pi t)$ とすれば、非零定数倍による変数変換で $G\in L^2$ となる。Schwartz 試験関数 $\phi$ に対し $\psi=\mathcal F^{-1}\phi$ と置く。すると

$$\int \phi\,d\rho=\int\!\int e^{-2\pi itx}\psi(t)\,dt\,d\rho(x)=\int \psi(t)G(t)\,dt.$$

絶対積分は $\rho(\mathbb R)\|\psi\|_1<\infty$ なので Fubini を適用できる。複素内積の第一変数に $\overline G$ を入れ、Cauchy–Schwarz と Plancherel により
$|\int\phi\,d\rho|\le C\|\phi\|_2$ を得る。ここで $C=\|\overline G\|_2$。

## 同時近似と絶対連続性

$\lambda(A)=0$ である可測集合について $f=1_A$ は $L^2(\rho+\lambda)$ に属する。和測度はコンパクト集合上で有限である。mathlib の正則性に基づく滑らかな近似定理 MemLp.exist_eLpNorm_sub_le で、任意の $\varepsilon>0$ に対してコンパクト台の滑らかな複素関数 $g$ を取り、
$\|f-g\|_{L^2(\rho+\lambda)}\le\varepsilon$ とする。測度の単調性と $f=0$ ルベーグ概至から

$$\|g\|_{L^2(\lambda)}\le\varepsilon,\qquad \|f-g\|_{L^2(\rho)}\le\varepsilon.$$

よって $\rho(A)\le(\|1\|_{L^2(\rho)}+C)\varepsilon$。これが任意の正の $\varepsilon$ で成り立つので $\rho(A)=0$。
BFE_split によれば絶対連続成分が零なら $\rho\perp\lambda$ であり、絶対連続性と合わせて $\rho=0$ となる。

## 同じ局所測度族への適用

$0<|\beta|\le1/6912$ の Wilson SU(2) 系で BFE_joint の Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian のグラフと局所測度族を引き継ぐ。エネルギー・エントロピー競合と Yoshida 型空間混合の仮定は親定理のまま。$\rho_u=\mathrm{PushEK}(\nu u)$ が非零かつその Fourier 積分が二乗可積分である $u$ が一つあれば、BFE の局所判定から BFD・BFC・BFB の結論を得る。$\lambda(E)=\infty$ で、ある $0<a<c$ について $[a,c]\subseteq E$、$M=\lceil a/(c-a)\rceil a$ とすると $[M,\infty)\subseteq E$。半直線上の本質スペクトル所属、特異 Weyl 列、非 Fredholm 性、非孤立性、既存の和に関する結論も保持する。

## 適用範囲

実時間相関はエネルギー測度の Fourier 積分として定義した。別途与えた時間発展の行列要素との同一性は追加で主張しない。熱浴時間の混合やユークリッド時間の指数減衰からこの条件は導いていない。正の一点質量では Laplace 変換は減衰するが実時間 Fourier 積分の絶対値は一定である。条件を満たす非零観測量の存在、無条件の半直線、連続体極限は未証明。

## 修復履歴

- R1 は記法の区間数の照合で停止。R2 で BFE の既存区間にまとめ、50組の検査を維持した。
- R2 の局所記法 G との衝突、内積定理の参照、和測度の局所有限性を R3 で修正。
- R3 の Fubini 交換後の式と未使用の簡約規則を R4 で整理。
- R4 の積分内の定数抽出で生じた書き換え失敗を R5 で修正。測度・定数・関数を指定した直接適用に変更。
- 同一の診断 PR で過去版も再起動した。実行名と候補を照合し、取消し・失敗と成功を区別する。
- R5 は両方の Lean ジョブで成功したが、比較ジョブで修復受領書の不足により停止した。R6 は同一の Lean ソースを使用し、R1〜R5 の定理文6件と記法定義、旧パック、実行とアーカイブを照合して受領書を作成した。R3 の再実行で一方が依存準備中に停止した件は候補未観測として残した。

## 認証と正本

- 親 [BFE R1](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8221) は a82ea9e1d299a4a8bc8398e6dc12879546804cec。
- 診断 [#8222](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8222) と [#8223](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8223) は未統合で閉鎖した。
- [R6 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51142282162) の Sandbox runner は 1000458064、独立 runner は 1000458065。各6宣言の公理は Classical.choice、Quot.sound、propext と一致。警告・エラーとも0。
- [正式 CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51151377066) の対象 HEAD は 048141f0becfd2563e9824c048352f3d9e5a5a33、検証用マージは 300de633255079fc8d7b478b63a81893c35e54b3。
- [正式 PR #8224](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8224) の統合 SHA は f4ff5097b96ef9a1ee88a7af4a40e8ea5d7f24db。[Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/f4ff5097b96ef9a1ee88a7af4a40e8ea5d7f24db/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSRealTimeL2LocalSpectralRayV5_PZ37BFF.lean) の blob は d7debb8a3907f47f8e8376763bca5bd4e39ee236。
- [統合後公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51155600854) の受領書と実行別の結果は record.json に収録した。
