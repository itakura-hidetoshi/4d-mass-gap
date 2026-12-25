# PZ37BHG R3 | Wilson projection gain and triangular cancellation

2026年12月26日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/8fab1389611a62e5e705b94b897518f8ee49cb32/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGainTriangleCancellationV5_PZ37BHG.lean) • [PR #8407](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8407) • [認証記録](record.json)

## BHG の到達点と適用条件

BHF R1 と同じ格子上の同じ確率測度 μ を使う。格子幅に応じて μ は変わり得る。Z は有限領域 D の補償重み、r は許容対合 T の密度比、Wₚ は Wilson エネルギー、g=Wₚ(1−Z)、J=E[(Cg)²]。Δ は Fan の射影差。Φᵢⱼ(f)=E[fΔᵢⱼ] とする。OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族を変更しない。熱浴・ユークリッド時間・物理実時間の移送は行わない。

### 1　実 Wilson 重みの射影減少量

BHG_dual、BHG_mean、BHG_floor。有限領域 DLR、β≥0、GoodV と対合性を仮定する。全プラケットの平均一致は不要。f≥0 が連続なら、BHF_gain、BHD_quad、BHE_pair から E[f Cf]=E[(Cf)²]。さらに (1+r∘T)Cf=f+f∘T と BHE_change による E[r∘T]=E[r²] から、任意の実数 t について

$$
2t\,E[f]\le E[(Cf)^2]+t^2(1+E[r^2]).
$$

t=E[f]/(1+E[r²]) を代入する。N=|Inc D|、L=max(0,exp(−12|β|)−2exp(−βN)) と書く。BGW_wilson と BHDP_dlr で E[g]≥L、BHD_second と BHC_drop で E[r²]≤exp(2βN)。従って

$$
J\ge \frac{E[g]^2}{1+E[r^2]},\qquad
J\ge\frac{L^2}{1+e^{2\beta N}}.
$$

BHE_transfer で用いた i≠k の領域なら BGU_support により N=56 または 72。明示下界は β(N−12)>log 2 で正となるが、β が大きいときには指数的に小さい。実測度の二次モーメントを残す第一式の方が情報量が多い。E[(Dg)²]=E[g²]−J。二乗平均そのものと符号付き平均の絶対値を区別する。

### 2　異なる方向と領域を使う三経路

BHG_edge、BHG_triangle、BHG_block。BGL_projection を使い、Δᵢⱼ=Pᵢ−Pⱼ と表す。Pᵢ は六本の staple に対する Proj v (v i)。従って Δᵢⱼ+Δⱼₖ=Δᵢₖ は各配置で成立し、共通の連続重み f で積分しても保たれる。Xᵢⱼ=Φᵢⱼ(Wₚ) なら

$$
vX_{ij}+wX_{jk}-zX_{ik}=(v-z)X_{ij}+(w-z)X_{jk}.
$$

係数 (+1,+1,−1) のこの局所ブロックは表示誤差ゼロ、合計ゼロ。BGW_block の各側面差に共通の Wₚ を掛けた具体例である。これは積分前に相殺し、DLR も傾き条件も不要。異なる面の重みを同一視していない。一般のブロック M には表示誤差 M−(vXᵢⱼ+wXⱼₖ−zXᵢₖ) が残る。三経路表示の存在を一般の物理ブロックへ仮定なしで拡張していない。

BHG_paths、BHG_uniform。各組に対し異なる領域 Dᵤᵥ と対合 Tᵤᵥ を許し、各対合の残差作用素を $\mathcal D_{uv}$、補償重みを $Z_{uv}$ と書く。BHE_transfer により $R_{uv}=\Phi_{uv}(\mathcal D_{uv}[W_p(1-Z_{uv})])=\Phi_{uv}(W_p)-\Phi_{uv}(W_pZ_{uv})$。共通の面 p と相異なる i,j,k について

$$
|R_{ij}+R_{jk}-R_{ik}|\le
12(e^{-\beta N_{ij}}+e^{-\beta N_{jk}}+e^{-\beta N_{ik}}).
$$

右辺は β≥0 なら 36exp(−56β) 以下。BHE_exchange で全対合を選び、BHE_exponent を 56,72 に適用した。aₙ>0、aₙ→0、十分後 βₙ≥κ(−log aₙ)、κ>1/56 のとき、十分後すべての p,i,j,k で左辺は aₙ 以下。個別残差の絶対値和の主張ではない。

#### 一般の有限経路への数式上の帰結（追加の Lean 宣言ではない）

各辺 e=(u,v) に Wilson 面 pₑ と係数 cₑ を付す。BHG_edge と有限和の交換により、面 p と方向 u ごとに流出係数和から流入係数和を引いた量 bₚᵤ を使って

$
\sum_e c_e\Phi_{uv}(W_{p_e})=\sum_{p,u}b_{pu}E[W_p P_u]
=\sum_{p,u}b_{pu}\Phi_{uo}(W_p)
$

となる。最後の o は任意の基準方向で、各面ごとに係数差の総和がゼロだから自由に選べる。従って面別に流出入が釣り合えば和は厳密にゼロ。全プラケット平均一致と β≥1 の下では BHF_local を u≠o に適用し、u=o はゼロとして

$
|M|\le |\mathrm{error}|+16\sqrt{R(6R+C_A/\beta)}\sum_{p,u}|b_{pu}|.
$

経路数全体の代わりに面別の不均衡のみが残る。M が一般のブロックなら error はその表示差であり、独立の評価が必要。

### 3　調整と遠方の評価

BHG_slope。βₙ/(−log aₙ)→ℓ>1/56 を与えれば中間の κ を選べ、18段・56面および27段・72面の圧力条件が同時に成立する。特定の物理的調整則の極限 ℓ 自体は入力である。

BHG_far。d≤3t、t≥0、6ma≤λ₀、|x|≤c exp(−λ₀t+r)、c,m,a≥0 のとき

$$
|x|\le c e^r e^{-2mad}.
$$

c,r を一様に選べれば C_far=c exp(r)。固定強結合の BGF_yoshida での距離変換を一般化した。調整列での元の混合不等式を構成する部分は未証明。BGF_tail と BHF_uniform には遠方の単点繊維や近傍表示など別の条件もある。BGJ_aligned、低次奇数項の非消失、BGU_tuned、BGW_tuned と BHD_obstruction は引き続き有効。

### 4　前回の粗い上界に対する障害（数式による導出、Lean 未検査）

BHF で提案した 2R−J≤Ca²/(6R+C_A/β) の経路を再検討する。β≥1、DLR、全プラケット平均一致を仮定する。以下では結合 β を固定し、試験領域の逆幅 s≥1 を独立に取る。

BHB_box と BHB_trial を s に適用する。有限領域 Λ で bump の積は 0 と 1 の間で、Haar 積分は exp(−|Λ|KZ(s)) 以上。正の支持上で局所作用は 8|Inc Λ|/s²+2|EdgeB Λ| 以下。従って物理結合 β の局所分配関数は

$$
Z_\Lambda^{\rm part}\ge
\exp[-\beta(8|\mathrm{Inc}\,\Lambda|/s^2+2|\mathrm{EdgeB}\,\Lambda|)-|\Lambda|KZ(s)].
$$

規格化 Haar に対する条件付き Gibbs 確率の相対エントロピーの非負性から、条件付き平均作用は −log Z_part / β 以下。DLR で平均し、BHC_box の 4n⁴ 本、6(n⁴+2n³) 面、境界 24n³−6n² を代入し、面数で割って n→∞ とする。各 p で

$$
E[W_p]\le R_s=8/s^2+2KZ(s)/(3\beta),
\qquad KZ(s)=\log(2s(9s)^4).
$$

R=R_β は BHC の従来の上界。s=√β とすると BHF_gain と BHF_energy から J≤E[g²]≤2R_{√β} なので

$$
2R-J\ \ge\ 2(R-R_{\sqrt{\beta}})
=\frac{(10/3)\log\beta-16+16/\beta}{\beta}.
$$

特に β が −log a と同程度で a→0 なら (2R−J)(6R+C_A/β) は十分後、正定数倍の (log β/β)² 以上であり、一様な Ca² 以下にはならない。これは余裕を含む上界 2R を起点とした十分条件の障害。実残差 E[g²]−J や実相関の減衰を否定しない。次は実二乗平均と J の差、異なる重みの経路間で残る係数差と表示誤差を直接扱う。連続極限・非自明性・正の物理質量ギャップの同時実証には至っていない。

## 認証

R3 で10定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。R1 (#8404, run 51802945848) は二つのジョブで同じ診断を記録。分数の大小比較を分子と分母に分け、予約記号 λ₀ を rate0 に変更し、不要なタクティクの連結を解消。10定理の文は当該変数の表記を除いて一致。修復受領書と失敗ハッシュを record.json に収録。 R2 (#8405, run 51804220306) は466行目の不要なタクティク連結の警告のみ。R3 はこの箇所のみを逐次実行に変更。

- [並列認証 51805428502](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51805428502)
- [正式CI 51806770542](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51806770542)
- [正本公開 51807590052](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51807590052)

正式検証 HEAD 26c8a1c3caea23cc3b8d6063b43d51f4ddfadaf7、検証用マージ b72be70b787f60d23be7278a592993d9a5517651、正本 8fab1389611a62e5e705b94b897518f8ee49cb32。公開時は認証済み差分を再利用。
