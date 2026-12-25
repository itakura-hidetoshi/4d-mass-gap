# PZ37BHI R2 | Wilson side blocks and exchange flow decomposition

2026年12月26日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/da873e790d9bbb49ac75a86798bae8242f4b8056/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSideNetworkOptimizedBoundaryV5_PZ37BHI.lean) • [PR #8413](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8413) • [認証記録](record.json)

## 1　近傍 Wilson 側面差からの構成

BHI_cont、BHI_nodes、BHI_side、BHI_block は BGW_block の局所観測を対象とする。有限の索引集合 S の各項 e が、面 pₑ、Fan の二方向 iₑ,jₑ、符号付き実係数 wₑ を持つ。側面和を SideE の記法で Sᵤ と略記する（i,j にも依存する）。実 Wilson エネルギー W を重みに用いたブロックは

$$
M=\sum_e\{E[(w_eW_{p_e})S_{j_e}]-E[(w_eW_{p_e})S_{i_e}]\}
=\sum_e w_e\Phi_{i_ej_e}(W_{p_e}).
$$

BGW_block を各項に適用して得た式であり、このクラスの表示誤差は厳密にゼロ。端点集合は (pₑ,iₑ) と (pₑ,jₑ) の二つの像の和集合で構成する。BHH_wilson により任意の基準方向 o を選んで面別の流出入差 bₚᵤ を用いた表示に変換できる。一般の格子相関 F の各近傍ブロックにこの表示が存在するという仮定は導いていない。

## 2　流入・流出の幾何と循環

BHI_incidence、BHI_total、BHI_cut、BHI_pairing、BHI_cycle、BHI_energy。各面 p で同方向の平行辺を加算し、係数のない組をゼロで埋めた六方向の実行列 F を取る。

$$
b_u=\sum_v F_{uv}-\sum_v F_{vu},\qquad
H_{uv}=(b_u-b_v)/12,\qquad Z=F-H.
$$

b は BHH の FluxH と一致し、総和は 0。符号は流出超過、釣り合い、流入超過を区別する。H は b と同じ流出入差を持ち、Z は全方向で釣り合う。分母 12 は有向の全順序対に対する 2×6 から来る。任意の頂点関数 f について

$$
\sum_{u,v} Z_{uv}(f_u-f_v)=0,\qquad
\sum_{u,v}F_{uv}(f_u-f_v)=\sum_{u,v}H_{uv}(f_u-f_v),
\qquad \|F\|_F^2=\|Z\|_F^2+\|H\|_F^2.
$$

従って b=0 なら H=0、逆も H の流出入差から従う。自己ループや対称な往復成分も循環側に入る。これは六方向の全行列空間での直交分解。H と Z は元の疎な網にない方向対にも値を持ち得る。物理的な交換手順を追加していない。単純閉路の一意な列挙や元の支持上の最小費用流は主張していない。

## 3　異なる面と最適化済み集中率

BHI_local、BHI_Q、BHI_variance、BHI_covariance、BHI_faces。β≥1、有限領域 DLR、全プラケット平均一致の下で、BHH_optimal の逆幅、BHA_wilson、BHA_Q を用いる。以下の記号を使う。

$$
s_*=\sqrt{24\beta/5},\quad R_*=8/s_*^2+2\log(2s_*(9s_*)^4)/(3\beta),
\quad B_*=6R_*+C_A/\beta,\quad C_A=2+24e.
$$

平均 x=E[Wₚ] は R_* 以下、R_* は旧 R 以下。Q=E[Δ²]≤128B_*。V=2R_*−x²、Kₚᵩ=Cov(Wₚ,Wᵩ) と書けば

$$
|K_{pq}|\le V,\quad
E[(W_p-W_q)^2]=\mathrm{Var}(W_p)+\mathrm{Var}(W_q)-2K_{pq}\le2(V-K_{pq}).
$$

BHH_faces と合わせて符号付き観測差の絶対値は $\sqrt{256(V-K_{pq})B_*}$ 以下。正の共分散による改善を保持する。異なる面で共分散の正値や距離減衰を無条件に仮定しない。

## 4　実残差と境界費用

BHI_transfer、BHI_residual、BHI_near、BHI_boundary。BHE_exchange、BHE_transfer、BHF_gain、BHF_residual、BHF_sqrt を再利用。補償重みを Zᴰ、g=Wₚ(1−Zᴰ)、J=E[(Cg)²] と書く。交換対合・反対称性の条件の下で

$$
E[(Dg)^2]=E[g^2]-J,\qquad
|\Phi_{ij}(W_p)|\le 12e^{-\beta N}+\sqrt{128B_*(E[g^2]-J)}.
$$

ここで i≠j、N は 56 または 72。実二乗平均を保持している。BHH_noBudget の障害は旧上界を用いた別の量について成立する。直接評価は $K_*=16\sqrt{R_*B_*}$。上の側面ブロックに対して

$$
|M|\le K_*\sum_{(p,u)\in A}|b_{pu}|.
$$

A は実際の端点集合。任意の別の観測 Y には |Y−M| を別途加える。符号付き和、絶対値和、二乗平均の順序を維持する。

## 5　物理的な支持半径と調整列

BHI_far、BHI_uniform。距離 d≤3t、格子幅 a>0、支持半径 r、物理半径 ar≤B、λ≥6ma、振幅 L≥0 とする。|x|≤L および t>r のとき |x|≤L exp(−λ(t−r)) を入力すると、t≤r と t>r の両方で

$$
|x|\le L e^{6mB}e^{-2mad}.
$$

格子単位の r が増えても B と L と m が一様なら遠方定数は $C_{\rm far}=L e^{6mB}$。固定強結合の Yoshida 評価を調整列に移したわけではない。元の指数減衰と λ の下限の実証は残る。

aₙ→0、0<aₙ≤A、m>0、C≥C_far とし、各格子の同じ Gibbs 測度で上記の局所条件が十分後に成立するとする。遠方 exp(−maₙd)≤aₙ では単点繊維と上記の振幅・支持・減衰条件を使う。近傍では |Y−M|+K_*Σ|bₚᵤ|≤aₙ C exp(−maₙd) を要求する。BGF_tail と BHD_row で重み付き行和は十分後に $a_n C(A+4/m)^3$ 以下となりゼロに収束する。

一般の物理ブロックの表示誤差、係数差の一様予算、調整 Wilson 列での減衰入力、無条件の O(a)、連続極限の非自明性と正の物理質量ギャップの同時実証は未完了。エネルギー・エントロピー競合、BGJ_aligned、低次奇数項の非消失、BGU_tuned、BHD_obstruction を保持。OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族を変更せず、熱浴時間、ユークリッド時間、物理実時間を区別する。

## 認証

R2 で21定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。R1 (#8411, run 51839336697) の両ジョブで有限和の書換えと行和の局所表示の書換えに失敗。R2 は流出入差を独立の関数として扱い、行和には境界評価と三角不等式を直接適用した。全21定理の文と局所記法を保持。

- [並列認証 51840491574](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51840491574)
- [正式CI 51841888857](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51841888857)
- [正本公開 51842888335](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51842888335)

正式検証 HEAD 3fad2e9aef78e57a47e97256b0da7f87c1e856cd、検証用マージ c4d4938b0027d59c0d8a8b39a34d55f4beba4aa5、正本 da873e790d9bbb49ac75a86798bae8242f4b8056。公開時は認証済み差分を再利用。
