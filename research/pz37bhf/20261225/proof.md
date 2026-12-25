# PZ37BHF R1 | Wilson energy and signed block bounds

2026年12月25日 JST • [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/10539a6b4450bdb70dacd98de33bd566886332cf/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonProjectionGainSignedBlocksV5_PZ37BHF.lean) • [PR #8403](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8403) • [認証記録](record.json)

## BHF の評価範囲

各格子の中で同一の確率測度 μ を用いる。BHE の交換対合 T、密度比 r、Wilson エネルギー W、補償重み Z、射影差 Δ を使い、Φ(f)=E[fΔ]、g=W(1−Z)、Q=E[Δ²] とする。OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族の変更はない。熱浴、ユークリッド、物理実時間の同一視もない。

### 射影と局所集中

- BHF_gain は BHE_compensated にゼロを代入し BHE_pair を適用する。連続 f に対して E[f²]=E[(Df)²]+E[(Cf)²]。減少がゼロとなる必要十分条件は Cf=0 a.e. である。ここで C は補償射影、D はその残差。BHE_invariant の P と区別する。
- BHF_energy と BHF_residual は β≥0 で BHD_Z、BHD_mass とSU(2) の規格化指標の絶対値上界から E[(Dg)²]≤E[g²]≤E[W²]≤2E[W]、さらに E[(Dg)²]≤2E[W]−E[(Cg)²] を与える。局所集中をまだ使わない。
- BHF_sqrt と BHF_local では β≥1、有限領域 DLR、全プラケット平均の一致を使う。最後の条件は BHC_symmetry の並進・回転の仮定から得られる。R=8/β²+2 log(2β(9β)⁴)/(3β)、B=6R+(2+24e)/β、J=E[(Cg)²] とおく。BHC_local と BHC_Q で E[W]≤R、Q≤128B。BGW_cs の直接評価と BHE_exchange、BHE_transfer の補償評価はそれぞれ

$$
|\Phi(W)|\le 16\sqrt{RB},\qquad
|\Phi(W)|\le12e^{-\beta N}+16\sqrt{(R-J/2)B}.
$$

後者はある許容対合について成立し、J を捨てれば継承時の目標を含む。前者には加法項がない。後者の方が小さいとは限らない。符号付き平均の絶対値、絶対値の平均、二乗平均は別の量である。

### 近傍の表示誤差と符号

経路集合 S、係数 v、面 p に対し Xₓ=vₓΦ(Wₚₓ)、Yₓ=vₓΦ(Wₚₓ Z) とする。BHF_signed は同じ i,k,T について次を示す。

$$
 M-\sum_S Y_x=(M-\sum_S X_x)+\sum_S v_x\Phi(Dg_x).
$$

BHF_near で左辺の絶対値が aHu 以下、|vₓ|≤Lu、12L+H≤C、作用抑制条件が成立すると |M|≤aCu。BHE_near の各項別上界は三角不等式と BHE_transfer でこの予算を満たす十分条件である。逆向きの含意は使わない。異なる対合の残差を同一の D でまとめていない。

具体例（以下は数式による帰結）。BGW_block の左右の側面差の和で wₓ(U)=vₓ Wₚₓ(U) と取れば、有限和の線形性により M=ΣXₓ、表示誤差は厳密にゼロになる。さらに同じ面に付く係数は Vₚ=Σ_{x:pₓ=p}vₓ へ集約できる。相反する係数の対は消える。特に 2 項 x,y が同じ面に写り vₓ=−vᵧ なら、この 2 項の残差は各格子で厳密に 0。これは係数の仮定を伴う相殺であって、低次奇数項が一般に消えることを意味しない。一般の F には BHD_block の RestD があり、実際の調整列のブロックがこの例に一致する保証はない。

### 行和と残る仮定

BHF_uniform は BHE_steps、BHD_row、BGF_tail を使う。正の格子幅 a→0、a≤A、m>0、C≥0 は一様。十分後に β≥κ(−log a)、κ>1/56、遠方で単点繊維と |F|≤C exp(−2mad)、近傍で上記の表示と予算（u=exp(−mad)）が必要である。すると重み付き行和は a C(A+4/m)³ 以下となりゼロに収束する。

以下は仮定の適用範囲の点検で、追加の Lean 宣言ではない。

1. BHE_pressure により 18 段・56 面と 27 段・72 面で必要な作用差はそれぞれ 56β+log a≥log 18、72β+log a≥log 27。例えば aₙ=exp(−56n), βₙ=n なら前者の左辺は 0。β→∞ と a→0 だけでは κ>1/56 は出ない。これはスケール条件の例で、物理的調整列の反例ではない。
   一方 βₙ/(−log aₙ)→λ>1/56 が分かれば κ=(λ+1/56)/2 と選べる。これは実際の調整則に対する確認項目である。
2. BGF_yoshida の固定強結合では、支持半径 r、振幅 u,v と遠方の係数 c を固定できれば C_far=max(uv,c) exp(7r/23040)。距離条件 d≤3n、6ma≤7/23040 と同定済みの指数評価を要する。|β|≤1/6912 と上の正の傾きは最終的に両立しない。調整列に一様な遠方評価は別途必要。
3. β が −log a と同程度なら粗い集中評価は O(log β/β) で止まる。BGJ_aligned、低次奇数項の非消失、BGU_tuned、BGW_tuned の粗い費用の障害を保持する。BHD_obstruction は F=1、b=id の一般化を排除する。個別の Wilson 列での不可能性は示していない。
4. 実係数の同定と符号付き予算、物理的調整則、遠方定数、無条件の O(a)、連続極限での非自明性と正の質量ギャップは未証明。

## 認証

R1 で8定理を検証。新規公理なし。各定理の公理は Classical.choice、Quot.sound、propext。失敗・修復なし。

- [並列認証 51799761756](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51799761756)
- [正式CI 51801024286](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51801024286)
- [正本公開 51801739329](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51801739329)

正式検証 HEAD 444bde73a4e5127a8fbe730b0febb7d99a3dbf6c、検証用マージ 05ff5ea12b1f87f358d9b75fa93b5b99feae372e、正本 10539a6b4450bdb70dacd98de33bd566886332cf。公開時は認証済み差分を再利用。
