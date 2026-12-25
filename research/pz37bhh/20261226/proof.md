# PZ37BHH R2 | Finite Wilson networks and trial optimization

2026年12月26日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/436ba73521d7fb33b42cd51936d6be4d498f58ef/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFiniteExchangeNetworkTrialObstacleV5_PZ37BHH.lean) • [PR #8410](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8410) • [認証記録](record.json)

## 1　有限経路網の完全相殺

BHH_network は任意の型の辺・頂点と、端点を含む有限集合 A に対して成立する。辺集合 S、始点 i、終点 j、実係数 w、頂点関数 f とする。並行辺、自己ループ、負の係数を許す。流出から流入を差し引く。

$$
b_z=\sum_{i(e)=z}w_e-\sum_{j(e)=z}w_e,\qquad
\sum_{e\in S}w_e(f(i(e))-f(j(e)))=\sum_{z\in A}b_z f(z).
$$

BHH_balance では全頂点の b がゼロであることと、すべての実数値 f について左辺がゼロであることが同値。逆方向は各頂点の指示関数で検出する。固定した観測だけでのゼロから一般に釣り合いは復元できない。例えば定数関数では一辺だけでも差はゼロである。

## 2　実 Wilson 重みと面別の表示

BHH_wilson、BHH_cancel では各辺に面 pₑ と二つの staple 方向 iₑ,jₑ を割り当てる。有限の辺は自然数で添字付ける。頂点は (面,方向) で区別し、有限集合 A が全端点を含む。任意の基準方向 o で、BHG_triangle から

$$
X=\sum_e w_e\Phi_{i_ej_e}(W_{p_e})
=\sum_{(p,u)\in A}b_{pu}\Phi_{uo}(W_p),\qquad
\Phi_{ij}(f)=E_\mu[f\Delta_{ij}].
$$

従って面別の釣り合いは任意の確率測度で X=0 を保証する。面を忘れた釣り合いのみでは、異なる Wilson 重みが残る。

BHH_faces は同じ方向対を逆符号で比較したときの残差を与える。

$$
|\Phi_{ij}(W_p)-\Phi_{ij}(W_q)|
\le\sqrt{E[(W_p-W_q)^2]E[\Delta_{ij}^2]}.
$$

これには BGW_cs を使用。BGN_cov によって第1因子を同じ中心での二つの二乗平均と交差項に書き換えられる。例えば面 p の i→j、j→k と面 q の i→k に係数 +1,+1,−1 を与えると BHG_triangle により残差は上式の i,k の場合そのものになる。p=q なら厳密にゼロ。これは定理を組み合わせた例である。

## 3　試験領域の逆幅を独立に選ぶ

BHH_partition、BHH_pressure、BHH_dlr、BHH_local は BHB_box、BHB_trial、BHC_box の有限領域と境界数を再利用する。β≥1 は固定したまま、Haar 試験関数の逆幅 s≥1 を選ぶ。物理結合や測度を s に変更しない。DLR と全プラケット平均の一致の下で

$$
E[W_p]\le R_s(\beta)=\frac8{s^2}+\frac{2K(s)}{3\beta},
\qquad K(s)=\log(2s(9s)^4).
$$

BHH_log、BHH_optimal では $t=\sqrt{24\beta/5}\ge1$ に対し、すべての $s\ge1$ で $R_t\le R_s$。証明は $\log((t/s)^2)\le(t/s)^2-1$ に帰着する。この試験関数族から得る上界の最適化であり、実 Wilson 平均がその値を取るという主張を含まない。

### 粗い上界を使う十分条件の障害

BHH_obstacle は従来の $R=R_\beta(\beta)$ を対象とする。$g=W_p(1-Z)$、$J=E[(Cg)^2]$。GoodV の対合 T と同じ有限領域の密度比を用い、BHF_gain と BHF_energy により $J\le E[g^2]\le2E[W_p]$。比較に $s=\sqrt\beta$ を選ぶと

$$
\beta(2R-J)\ge (10/3)\log\beta-16+16/\beta.
$$

BHH_noBudget はこの下界が十分後に成立し、βₙ→∞、βₙaₙ→0 なら、任意の固定 C について十分後に

$$
C a_n^2 < (2R_n-J_n)(6R_n+C_A/\beta_n)
$$

を示す。従ってこの積で一様な二次予算を達成する方針は成立しない。下界が掛かる対象は上界に含まれる余裕を含む量である。実残差 $E[g^2]-J$、符号付き相関、最適化後の上界に同じ障害を転用しない。

## 4　近傍から遠方までの行和

BHH_near では BHF_local の直接評価と面別の流出入を合成する。$K_\beta=16\sqrt{R(6R+C_A/\beta)}$ として

$$
|M|\le |M-X|+K_\beta\sum_{(p,u)\in A}|b_{pu}|.
$$

M は実ブロックの符号付き和。BGW_block の側面差に $w_e W_{p_e}$ を掛けて同じ方向対ごとに足したものなら線形性と BGN_split から M=X。より一般のブロックには表示誤差 |M−X| を保持する。絶対値の平均、平均の絶対値、二乗平均を同一視しない。

BHH_uniform は各格子 n で同じ Gibbs 測度を使い、BHG_far、BGF_tail、BHD_row を合成する。格子幅 0<aₙ≤A、aₙ→0、m>0、C≥0。十分後に βₙ≥1、全プラケット平均一致、以下の条件を課す。

* 近傍 $a_n<e^{-ma_nd}$ で、各ブロックに上の有限表示を与え、右辺が $a_n C e^{-ma_nd}$ 以下。
* 遠方は単点繊維で、$d\le3t$、$6ma_n\le\lambda$、$|F|\le c\exp(-\lambda t+r)$、$c e^r\le C$、$c,t\ge0$。c,t,r,λ は格子・位置ごとに選べる。

このとき十分後に

$$
\sum_l a_n^3 e^{ma_nd_l/2}\left|\sum_{k:b_n(k)=l}F_n(k)\right|
\le a_n C(A+4/m)^3
$$

となりゼロに収束する。新しい経路網の条件には κ>1/56 を使わない。従来の作用抑制・経路エントロピー比較は別の経路として保持する。固定強結合の Yoshida 定数を調整列に移していない。一般の物理ブロックの係数と誤差がこの予算を満たすこと、遠方の一様な入力、調整列での無条件の O(a)、連続極限の非自明性と正の物理質量ギャップの同時実証は未証明。

BGJ_aligned、低次奇数項の非消失、BGU_tuned、BHD_obstruction を保持する。OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族に変更はない。熱浴時間、ユークリッド時間、物理実時間の同一視は行わない。

## 認証

R2 で15定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。R1 (#8408, run 51832841275) は FluxH の if 構文を局所記法の事前検査が処理できず、両ジョブで同じ診断を記録。R2 は該当する二つの条件式を ite で表記した。定理文15件を保持し、当該置換後の全局所記法を照合。

- [並列認証 51834108896](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51834108896)
- [正式CI 51835479294](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51835479294)
- [正本公開 51836263768](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51836263768)

正式検証 HEAD 1705e8a7971550829d1a242a389610f2252f79a2、検証用マージ 954d81d5c7972af292800c39118f141f9e349445、正本 436ba73521d7fb33b42cd51936d6be4d498f58ef。公開時は認証済み差分を再利用。
