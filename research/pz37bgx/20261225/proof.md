# PZ37BGX　交換対の集約、局所密度補正とWilson平均

2026年12月25日 JST

## 二面の分散と二次補正

BGX_correct は同じ Fan の異なる二面 i,k に対し、BGV_cov の交差項に BGW_floor を代入する。後者は BGW_variance の一リンク下限に由来する。一般DLR測度で両面の平均が ε 以下、ε ≤ 1 のとき

    Q ≤ 128 ε − 64 ε² − 4 exp(−12 |β|).

符号付き平均の二乗と射影差の二乗平均 Q は別の量である。交差項には共通中心 ε を使い、独立性や正相関を仮定しない。|β| が大きい領域では補正自体が小さくなる。

## 18段・27段の実経路

BGX_change は有限領域 D の Haar 保存持ち上げをもつ連続写像 T につき、局所Boltzmann重み I と r(U) = I(TU)/I(U) を用いて E[f(TU) r(U)] = E[f(U)] を示す。分子と分母の向きが重要である。条件付きHaar分布で変数変換し、DLRで同じ μ に戻す。T が μ を保存する必要はない。

BGX_loss、step、triple、path、cap では e の一リンク熱浴残差 z_e = f − K_e f に対し

    L(T,e) = E[max(1−r(U),0) z_e(TU)²],
    B(P,Q,e) = 4 CostQ(e) + 2 [L(P,e) + L(Q,e)].

ここで CostQ(e) = E[z_e²]。係数 max(1−r,0) は 0 と 1 の間にある。|z_e(TU)| ≤ r₀ なら L(T,e) ≤ r₀²。全配置の最大密度比を用いない。BGV_block の可逆な三段操作を BGV_chain で接続し、FullT に局所的な f について、各段の始点 P_t と終点 Q_t が存在し

    f(U) − f(SwapV U) = Σ_t (f(P_t U) − f(Q_t U)),
    E[(f−f∘SwapV)²] ≤ N Σ_t B(P_t,Q_t,e_t).

N は BGU_pairs の段数で、同符号18、異符号27。新しい費用の利点は密度比による一律の指数倍を避けることにある。補正の小ささや旧評価に対する一様な優越は未証明。BGV_path の旧上界も有効で、両方が使える場合は小さい方を利用できる。

## 一リンク分配関数

六つの Staple に対して P(y) = Σ_i χ(y v_i), Z = ∫ exp(βP) dHaar とする。BGX_pressure は 1+x ≤ exp x を x = L−βP に適用し、exp L ≤ Z なら条件付き平均で β E[6−P] ≤ 6β−L を得る。BGX_wilson は連続な外部配置依存の L について

    β E[Σ_i W_i] ≤ 6β − E[L]

を導く。BGX_unit は β > 0 の一般DLRで Z ≥ 1 から六面和平均 ≤ 6 を示す。これは六面の算術平均 ≤ 1 を意味する。各面の期待値がすべて同じとは仮定していない。

BGX_mass と BGX_weak は各外部配置 U で連続な試験関数 0 ≤ u ≤ 1 があり、u > 0 の部分で P ≥ 6−δ(U)、∫u ≥ exp(−K) の場合を扱う。δ は連続で、試験関数の大域的な可測選択は不要。

    E[Σ_i W_i] ≤ E[δ] + K/β.

従って β → +∞ で右辺を小さくするには、外部 Staple の整列不足の平均と試験領域の質量を同時に制御する必要がある。固定の K で δ が零に近づくとは仮定しない。β とともに K が増えるなら K/β を追跡する。

## 交換対と格子間隔

BGX_pairs は番号付き有限集合の各項が同じ重みを持つ二つの SideE 積分の差であるとき、向き付き交換対 q ごとに重み W_q を合算して Σ_q E[W_q Δ_q] に変換する。対角も含む36個の添字を使う。対角の射影差は零で、非対角は30通り。BGW_block を各部分和に使う。異なる符号を先に絶対値で捨てない。

BGX_scale は対称な g からのずれ |w−g| ≤ aL から V ≤ 4a²L² を得る。BGX_Q の Q ≤ 144 は一様な粗い上界。BGX_near は各交換が同じ μ を保存するとき BGW_bound を適用する。u = exp(−mad) として |W_q−g_q| ≤ a L_q u なら

    |Σ_q E[W_q Δ_q]| ≤ 12 a u Σ_q L_q.

近傍の余りは |R| ≤ a H u として別計上する。BGJ の整列反例や非消失の奇数項を消去しない。

## 一様移送の範囲

BGX_row は近傍 u > a のブロックが上記の有限和と余りで表され、12 Σ_q L_q + H ≤ C の場合を扱う。遠方 u ≤ a にのみ |F_l| ≤ C exp(−2mad_l) と単点ブロック条件を課す。BGF_tail と BGC_row を使い、BGX_uniform で各格子の距離重み付き絶対行和を評価する。

    Σ_l a³ exp(mad_l/2) |Σ_{b(k)=l} F_k| ≤ a C (A+4/m)³ → 0.

m > 0、C ≥ 0、0 < a ≤ A の定数は列で共通。各格子の有限集合、中心、ブロック割当て、測度は変化してよい。対象はブロック化後の行和である。全体の和への復元には b が集合内に留まる条件の下で既証明 BGF_balance を使える。

これらの条件は調整Wilson列に移送するときの入力である。実際の全相関ブロックの表示、交換不変性、一様な変動幅、遠方減衰を調整列のDLR条件から一括して導いたものではない。OS完備化・二格子転送・複素Hamiltonian・スペクトル測度族は変更しない。熱浴更新の費用をユークリッド時間や実時間の評価と同一視しない。連続極限と非自明性および正の物理質量ギャップの同時実証は未完了。

## 証拠と修復

- 正本 formal/real-hilbert-uniform-coercive-strong-limit。親 077d49cbe4d897e57101655b7d749892b621bb63。
- [診断 #8368](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8368) で局所記法の事前検査、積分の積と各点での差の照合に失敗した。DistX、NearX、RowX の3記法だけに quotPrecheck の局所設定を追加し、記法本文と直後の復帰を固定した。積の可積分性と差を明示した。
- [診断 #8369](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8369) の未使用仮定の警告を、格子間隔の非負性から |a| = a とすることで解消した。[初回R3 #8370](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8370) の字句エラーは乗算記号の空白のみ修正した。両runnerの失敗成果物を別途照合し、lexical_repair に記録した。定理文20件を維持した。
- [診断 #8371](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8371)　[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51742805518)　77f70818d7ed857818a3a0363d79c9dc69cbde39
- [正式PR #8372](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8372)　[正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51744505356)　e3cb065278dbbdb8347c9ba2480c96d888da5c5c
- [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/233097d11105f86c0dcced3a4719cec616008d94/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPairBlocksLocalDensityWilsonPressureV5_PZ37BGX.lean)　233097d11105f86c0dcced3a4719cec616008d94
- [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51745472993)　認証済みの差分を再利用。公理集合は20件とも Classical.choice, Quot.sound, propext。
