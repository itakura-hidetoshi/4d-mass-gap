# PZ37BEZ　局所有効質量の倍化と正のスペクトル下端の2倍

無限体積 Wilson SU(2) 格子系で $0<|β|≤1/6912$ とする。$E$ は複素物理 Hamiltonian の正の実エネルギースペクトル、$b=\min E=-\log\|T\|/2$。同一の Gibbs 測度、OS 完備化、二格子転送作用素 $T$、複素グラフ、ゲージ不変局所スペクトル測度族を BEY_joint から取り出す。$n$ は物理時間 $2n$ の添字であり、熱浴の時間とは区別する。

## 三つの相関からスペクトルを検出する

局所観測量 $u$ の中心化相関を $C(n)$ とし、$C(1)>0$ とする。BED_center で $w=u-\langle u\rangle_\mu 1$ が同じ相関曲線を持つことを示す。空間第1方向に離した積 $v_k=w\,\tau_k w$ の中心化相関を $F_k(n)$ とする。BEY_product、BEY_mix、BEY_square により、固定した時刻で

$$F_k(n)\longrightarrow C(n)^2.$$

これがエネルギー・エントロピー競合と Yoshida 型空間混合を使う箇所である。ReductionEF により正時刻の相関はゲージ平均で保存される。BEL のモーメント表示と BEK の支持条件から、$n≥1$ で

$$F_k(n)=\int_{[0,1]}x^n\,d\nu_k(x),\qquad \operatorname{supp}\nu_k\subseteq\sigma_{\mathbb R}(T).$$

$R_n=C(n+1)/C(n)\to r$ とする。$q=r^2$ が閉集合 $\sigma_{\mathbb R}(T)$ に属さないと仮定すると、ある $\varepsilon>0$ が存在し、全支持上で $(x-q)^2≥\varepsilon^2$。$x^n$ を掛けて積分すれば

$$\varepsilon^2 F_k(n)\le F_k(n+2)-2qF_k(n+1)+q^2F_k(n).$$

まず $k\to\infty$ とし、次に正の $C(n)^2$ で割る。すると

$$\varepsilon^2\le (R_{n+1}R_n)^2-2qR_n^2+q^2\longrightarrow(r^2-q)^2=0.$$

矛盾から $r^2\in\sigma_{\mathbb R}(T)$。二つの極限の交換も、距離に関する一様な混合評価も要らない。

## 下端への移行

局所有効質量 $m=-\log(r)/2$ ごとに $e^{-2(2m)}=r^2$ である。BED の下限等式から $b$ は局所有効質量集合の閉包に属する。指数関数の連続性と転送作用素のスペクトルの閉性から $e^{-2(2b)}\in\sigma_{\mathbb R}(T)$。$2b>0$ なので、正エネルギーとの対応を適用すると

$$2b\in E,\qquad b\in A=\{t-b:t\in E,\ b<t\},\qquad 0\le\Delta_b=\inf A\le b.$$

BEY と BEX が示す同じ残余相関比の復元公式を保持する。下端を達成する局所観測量の存在を仮定しない。$2b$ の固有値性、$2b$ が次のスペクトル点であること、$\Delta_b>0$、一般の加法閉性、連続体極限はここでは結論しない。

## 検査と修復

- [R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50977747193) では両 runner の Lean MCP が880行目の積分加法の書換えで停止した。関数の差を取った形と、各点で値を引いた形の表記が一致しなかった。R2 では差と和の可積分性にそれぞれ明示的な関数型を与えた。8宣言の定理文と記法定義は同一である。[旧版の再実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50979980030) も同じ箇所で停止した。
- [R2 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50979980395) では Sandbox 1000457046 と独立 runner 1000457044 がそれぞれ Lean MCP と直接 Lean を実行した。両者の8宣言すべてで警告・エラーは0件、公理は Classical.choice、Quot.sound、propext に一致した。比較受領書は 17516221575。認証済みソースの blob は `b2072bfee898b5cbd63389acaaff4e785583cb02`。
- [正式 PR #8210](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8210) の head は `08a80b61a5ccd3ae54e3ba041680ea6915ac6031`。[正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50984416109) の検証対象、統合後の SHA、公開受領書は record.json で区別している。
- [統合コミット](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/a44e444b6a770bf5636ac9784630f6566eb8bf97) と [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50987120049) 。証拠パックには旧版の自動再実行分も含めた。
