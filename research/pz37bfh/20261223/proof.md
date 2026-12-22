# PZ37BFH R1　実時間の二進区間による二乗可積分性の判定

## 有限正測度についての同値

$\rho$ を実直線上の有限正 Borel 測度とする。実時間の Fourier 積分 $F(t)=\int e^{-itx}\,d\rho(x)$ と、各区間の二乗積分

$$I_n=[2^n,2^{n+1}),\qquad A_n=\int_{I_n}|F(t)|^2\,dt\quad(n=0,1,\ldots)$$

を用いる。主張は

$$\sum_{n\ge0} A_n<\infty\quad\Longleftrightarrow\quad F\in L^2(\mathbb R,dt).$$

これは積分条件と二乗可積分性の同値である。スペクトル半直線の存在とこの条件の同値は主張しない。

### 二進区間から全実時間へ

- **bands**　実数 $t\ge1$ に対して $2^n\le t<2^{n+1}$ となる自然数をとる。半開区間の選択により異なる区間は交わらない。
- **finite**　BFG_control の強可測性と $|F(t)|\le \rho(\mathbb R)$ から有限測度集合上の二乗積分が存在する。これによって、積分不能な関数の Bochner 積分が定義上ゼロとなる場合を排除する。
- **iff**　各 $A_n$ は非負である。総和可能性から mathlib の integrableOn_iUnion_of_summable_integral_norm を使って $[1,\infty)$ 上の可積分性を得る。$[0,1]$ を加え、BFG_symmetry の $F(-t)=\overline{F(t)}$ によって負の時刻にも移す。逆向きは hasSum_integral_iUnion を可測かつ互いに素な区間に適用する。

### べき減衰から総和可能性へ

**power**　ある $\delta>0$ と実数 $C,T$ があり、すべての $R\ge T$ で

$$\int_{[R,2R)} |F(t)|^2\,dt\le C R^{-\delta}$$

と仮定する。$R=2^n$ とすると、十分大きい $n$ で $A_n\le C(2^{-\delta})^n$。比 $2^{-\delta}$ は 1 未満であり、有限個の初項は総和可能性に影響しない。

$R>0$ で区間長 $R$ で正規化すると、上の条件は二乗平均が $C R^{-(1+\delta)}$ 以下になるという意味を持つ。平均がゼロに収束することだけからは、この評価は得られない。点ごとの減衰率を仮定せず、区間内の一時的な増大を許容する。

## 同一の物理模型への適用

**family・joint**　強結合 $0<|\beta|\le1/6912$ について、BFG_joint が与える同じ Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian のグラフと $\rho_u=\mathrm{PushEK}(\nu u)$ を使う。BFG の点ごとの判定を保持し、同じ $\nu$ に対して BFF の局所判定を適用する。

一つのゲージ不変局所観測量で $\rho_u\ne0$ かつ二進区間の二乗積分が総和可能ならば、$\rho_u\ll\lambda$ かつ絶対連続成分は非零。BFE・BFD・BFC・BFB によって $\lambda(E)=\infty$、ある $0<a<c$ で $[a,c]\subseteq E$。さらに $M=\lceil a/(c-a)\rceil a$ から始まる半直線の包含、本質スペクトル所属、特異 Weyl 列、非 Fredholm 性、非孤立性が従う。

## 未証明の範囲

対象系での総和可能性やべき減衰、条件を満たす非零観測量の存在は未証明である。エネルギー・エントロピー競合と Yoshida 型空間混合は親定理の構成に保持する。熱浴時間の混合やユークリッド時間の指数減衰を実時間の仮定に転用していない。ここでの実時間相関は測度の Fourier 積分である。別途与えた時間発展の行列要素との一致、純絶対連続性、連続体極限について追加の主張はない。

## 認証と正本

- 親は [BFG R2](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8227) の正本 2e71be1e97db17f27e86f3074e9c27ba0ca4aa2c。
- [診断 PR #8228](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8228) は未統合で閉鎖した。[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51186303667) は Sandbox runner 1000458216、独立 runner 1000458217、照合ジョブ 158120254690。警告・エラーは各0件。6宣言はそれぞれ Classical.choice、Quot.sound、propext と一致。
- [正式PR #8229](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8229)、[正式Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51194331403)。候補 HEAD 3ef932bb2c8bf15618eee6f34060f765fd9a5a86、検証用マージ c9ea8a84a0365820a8378549ae0d33f2c2ef6735。
- [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/849fc2d9f5f3e16f1b6699828b79334d8b02c6f6/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSDyadicTimeL2SpectralRayV5_PZ37BFH.lean) の統合 SHA 849fc2d9f5f3e16f1b6699828b79334d8b02c6f6。ソース blob 3f22b961b348f2212c70e7ea8f026fa2e8b4ca78。[統合後公開 CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51197947314) の照合結果を record.json に収録。
