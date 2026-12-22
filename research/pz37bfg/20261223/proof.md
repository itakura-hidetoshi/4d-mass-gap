# PZ37BFG R2　正の実時間における減衰と局所スペクトル測度

## 結論を得るための条件

有限正 Borel 測度 $\rho$ の Fourier 積分を $F(t)=\int_{\mathbb R}\exp(-itx)\,d\rho(x)$ とする。
ある実数 $\alpha,C,T$ に対し

$$\alpha>1/2,\qquad t\ge T\ \Longrightarrow\ |F(t)|\le C(1+t)^{-\alpha}$$

が成立すると仮定する。$T$ を大きくすれば正の時刻だけで仮定を確かめられる。全実時間で $|F(t)|\le C(1+|t|)^{-\alpha}$ という条件は $T=0$ でこの仮定を満たす。

## 証明の経路

1. **symmetry**　複素共役と Bochner 積分の交換から $F(-t)=\overline{F(t)}$ を得る。
2. **control**　連続な積分核のパラメータ積分から強可測性を得る。核の絶対値は1なので $|F(t)|\le\rho(\mathbb R)$。
3. **tail**　共役対称性より $|F(t)|=|F(|t|)|$。$|t|\ge T$ の両端で $|F(t)|^2\le C^2(1+|t|)^{-2\alpha}$ を得る。
4. **l2**　全時刻で次の可積分な関数により支配する。

$$ |F(t)|^2 \le \rho(\mathbb R)^2\,\mathbf{1}_{[-T,T]}(t)+C^2(1+|t|)^{-2\alpha}. $$

第1項はコンパクト区間上の定数。第2項は $2\alpha>1=\dim_{\mathbb R}\mathbb R$ により mathlib の integrable_one_add_norm を適用できる。これで $F\in L^2(\mathbb R,dt)$ を得る。$\alpha=1/2$ では非零の定数を使った減衰上界の二乗積分が対数発散する。個別の $F$ が二乗可積分である可能性は残る。

5. **family**　BFF の局所判定にこの $L^2$ 証拠を渡す。$\rho\ll\lambda$ が従い、$\rho\ne0$ なら絶対連続成分も非零になる。
6. **joint**　$0<|\beta|\le 1/6912$ の Wilson SU(2) 系において BFF_joint の同じ Gibbs 測度・OS 完備化・二格子転送作用素・複素 Hamiltonian のグラフと $\rho_u=\mathrm{PushEK}(\nu u)$ を使う。BFF の既存の結論をすべて保持し、局所測度族の同じ証人に正時間の判定を加える。

## 物理的帰結と限界

非零の局所測度で上記の減衰を満たすものが一つあれば、BFE・BFD・BFC・BFB を通じて $\lambda(E)=\infty$。ある $0<a<c$ に対し $[a,c]\subseteq E$ と $M=\lceil a/(c-a)\rceil a$ を得て、$[M,\infty)\subseteq E$。この半直線上で本質スペクトル所属、特異 Weyl 列、非 Fredholm 性、非孤立性が従う。半直線全体の絶対連続スペクトル性は主張しない。

エネルギー・エントロピー競合と Yoshida 型空間混合は親定理の構成に含まれる。熱浴時間の混合やユークリッド時間の減衰から実時間の仮定を導く推論は用いていない。ここでの実時間相関は Fourier 積分で定義される。別に構成した実時間ユニタリ群の行列要素との一致、条件を満たす非零観測量の存在、無条件の半直線包含、連続体極限は今回の証明範囲外である。

## 修復と認証

- 親は [BFF R6](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8224) の正本 f4ff5097b96ef9a1ee88a7af4a40e8ea5d7f24db。
- [R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51165483908) では共役と積分の交換時に integral_conj の書き換えが失敗した。R2 は測度と積分核を指定して等式を合成し、複素指数の符号を展開した。6件の定理文・記法定義の保存と、R1 の両ジョブの失敗証拠を検査した。
- [R2 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51169206286) は Sandbox runner 1000458136、独立 runner 1000458137、照合ジョブ 158063146805。エラーと警告は各0件。6宣言それぞれについて Classical.choice、Quot.sound、propext と一致。
- [正式PR #8227](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8227)、[正式Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51177808946)。候補 HEAD 529377f71696611b8ca08720dd0853fc348fd61d、検証用マージ ddb7d045d3b0ab91177764031a61d93e4f88dc95。
- [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/2e71be1e97db17f27e86f3074e9c27ba0ca4aa2c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPositiveTimeTailSpectralRayV5_PZ37BFG.lean) の統合 SHA 2e71be1e97db17f27e86f3074e9c27ba0ca4aa2c。ソース blob 28c47b758311ccbbcbd5a5f63a52fa3bffcee40a。[統合後公開 CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51183741234) の照合結果を record.json に収録。
