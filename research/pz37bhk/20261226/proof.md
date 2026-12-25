# PZ37BHK R4 | Support gaps and projected Wilson blocks

2026年12月26日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/ff81a7774c065b1a4b28f4bcb3a3b061afa603d1/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSupportGapsProjectedWilsonBlocksV5_PZ37BHK.lean) • [PR #8421](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8421) • [認証記録](record.json)

## 1. 六面交換網の支持と費用

同一リンクを囲む六面を頂点とする。$F_{uv}$ は向き付きの係数、$b_u=\sum_v(F_{uv}-F_{vu})$、$G_A f$ は許容辺 $A$ 上の差 $f_u-f_v$、$L_A=\mathrm{div}\,G_A$。BHJ の GapJ は $c\|G_A f\|_2^2\le\|L_A f\|_2^2$ を全ポテンシャルに要求する。零空間を除く有限グラフの評価である。

* BHK_full は全順序対で $L f(u)=12f_u-2\sum_v f_v$ を計算し、BHI の完全グラフ射影と BHJ_exact から $\|Lf\|^2=12\|Gf\|^2$ を得る。有向の両方向を数える規約。
* BHK_star は全辺の始点が $o$ のとき $\|b\|^2=\|F\|^2+b_o^2-F_{oo}^2$ を示す。BHK_spokes では勾配の自己辺がゼロなので $c=1$ が使える。任意の星形部分支持で下界が最良とは主張しない。
* BHK_mask は BHJ_threshold の切断評価を実際の非自己辺だけで足す。$L_A f=b$、$e$ を許容する非自己順序対の個数とすれば $\|G_A f\|^2\le(3e/2)\|b\|^2$。六面で $e\le30$ なので手計算で一律45以下。$e=0$ は費用ゼロ。辺数の代入は別の Lean 宣言には含めない。

## 2. 二側の Wilson 積分と係数復元

各項の $Y_{e,u}$ は $W_{p_e}$ と BHI の側面エネルギーの積を同一の $\mu$ で積分したもの。端点 $i_e,j_e$ を除いた面にわたり側面エネルギーを和にする。BHK_raw は任意の有限な二側の和に対し

$$\sum_e(a_eY_{e,j_e}-b_eY_{e,i_e})=\mathrm{BlockI}(w)+E,\qquad w_e=(a_e+b_e)/2,$$
$$E=\sum_e\frac{a_e-b_e}{2}(Y_{e,j_e}+Y_{e,i_e})$$

を示す。$E$ は符号付きで保存する。BHK_solve, flux は BHI_incidence と BHJ_hodge から各面 $q$ の集計行列 $M_q$ の非零支持 $A_q$ にポテンシャルを取る。

$$L_{A_q}f_q(u)=\sum_e w_e(1_{(p_e,i_e)=(q,u)}-1_{(p_e,j_e)=(q,u)}).$$

BHK_balanced は右辺が全節点で消える場合に、元の積分和が正確に $E$ だけとなることを示す。入力の両側係数 $a_e,b_e$ は任意。格子上の一般の近傍行和からこの積分族への表示とその係数は、別途導出が必要である。

## 3. Hodge 分解と補償射影

BHK_price, boundary は BHE_exchange, BHI_residual, BHI_block を合成する。$\beta\ge1$、同一 DLR 確率測度、全 Wilson 面平均の一致を仮定。基点 $o$、各節点 $(q,u)$ に対し $J=\mathbb E_\mu[(Cg)^2]$ とすると $u\ne o$ での費用は

$$P_{q,u}=12e^{-\beta N}+ \sqrt{(\mathbb E_\mu[g^2]-J)\,128(6R_I+C_A/\beta)}.$$

$N$ は交換の向きで56または72。対角 $u=o$ は厳密にゼロ。各 $u$ の交換写像は面ラベル $q$ に共通。評価は

$$|\mathrm{RawK}|\le |E|+\sum_{(q,u)}|L_{A_q}f_q(u)|P_{q,u}.$$

循環成分を落とした後に絶対値を取る。基点への比較用交換と、係数行列の元の辺は区別する。境界費用には発散を用い、勾配の二乗ノルムと同一視しない。符号付き平均の絶対値を絶対値の平均には置き換えない。

## 4. 共分散と二乗平均差

BHK_nonneg, cross は $W_pW_q\ge0$、共通平均 $x$ と BGN_cov の中心0、中心 $x$ の展開から $\mathrm{Cov}(W_p,W_q)\ge-x^2\ge-R_I^2$ を導く。BHK_adjacent で BHJ_adjacent と併用し、$V=2R_I-x^2$ として

$$\mathrm{Cov}\ge\max(e^{-12|\beta|}/8-V,-x^2),\quad \mathbb E[(W_i-W_j)^2]\le\min(4V-e^{-12|\beta|}/4,4R_I).$$

BHK_excess は任意の閾値 $t$ で二乗平均差を $t\mathbb E[W_p+W_q]+\sum_{r=p,q}\mathbb E[(W_r(W_r-t))_+]$ で抑える。BHK_quadratic は $t=R_I$ で後半が $D R_I^2$ 以下なら全体が $(2+D)R_I^2$ 以下とする。負の共分散の抑制と、二乗平均差全体の高次抑制の仮定は異なる。後者の一様な裾条件は未証明。

## 5. 調整列と遠方混合

BHK_rate, iterate は $0<\theta\le1-6ma$ なら $-\log\theta\ge6ma>0$ を得て、$|x_{d+1}|\le\theta|x_d|$ を反復する。BHK_uniform は BHI_uniform の遠方指数評価をこの一段収縮から供給する。$k\ge t-r$、$x_k=F_n(l)$、$|x_0|\le L$、有界な物理半径、遠方での単独ブロック、近傍の表示誤差と流出入差の予算等の仮定の下で

$$\mathrm{Row}_n\le a_n C(A+4/m)^3,\qquad \mathrm{Row}_n\to0.$$

この定理の近傍入力は BHI の境界予算である。BHK_boundary の射影費用の総和をこの次数にする一様評価、調整 Wilson 列での収縮係数の構成、BHG_slope の比極限の実証は残る。固定強結合の定数を調整列に外挿しない。BGJ の整列反例、低次奇数項の非消失、BGU_tuned と BHD_obstruction を保持する。熱浴時間・ユークリッド時間・物理実時間を同一視せず、OS 完備化や物理スペクトル測度の変更は行わない。

## 認証

R4 で18定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。R1 両系の失敗を保存。局所インスタンス名の衝突、星形和の再帰書換え、射影記法の事前検査、負号直前の let 区切り、積分の被積分関数を修正。局所名・積の射影表記・区切り文字の限定的な正規化後に定理文と記法を照合。 R2 は照合スクリプト生成時に旧局所名まで置換されたため記法照合で停止。Lean 評価前の失敗として保存。R3 は旧名の固定を修復し、R2 の Lean ソースをそのまま再提出。 R3 の両系で PriceK の条件式への書換えが失敗。R4 は証明内で条件式を明示し、等号による代入の前に対角費用をゼロに書き換えた。

- [並列認証 51856618095](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51856618095)
- [正式CI 51858058141](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51858058141)
- [正本公開 51858772013](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51858772013)

正式検証 HEAD e72471d68595d39e08403e35350f19c52234f5e7、検証用マージ 9258c7d1eba12c500ad95e1b2e2abf6debb6c790、正本 ff81a7774c065b1a4b28f4bcb3a3b061afa603d1。公開時は認証済み差分を再利用。
