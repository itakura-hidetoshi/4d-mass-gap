# PZ37BGY　局所作用差、一リンクの一様集中、密度比で補正した交換

2026年12月25日 JST

## 結論と適用域

一リンク更新で外部を固定したとき、六面Wilsonエネルギーの条件付き平均と、その外部配置で達成可能な最小値との差は β → +∞ で一様に零へ近づく。最小値自体の零への収束は別の問題である。一般DLRで交換を扱うには局所交換の密度比を重みに織り込める。補正重みの二乗平均が小さいという条件と遠方減衰を併せて、調整列の行和を評価する。

## 局所作用差と熱浴費用

BGY_action、local、ratio、drop、step、loss、path。D は更新の有限領域、A は Inc D に含まれるWilsonエネルギーの和、r_T(U) = exp(−β[A(TU)−A(U)])。一般DLRに対する BGX_change と同じ向きである。β ≥ 0 の場合

    (1−r_T)_+ ≤ β [A(TU)−A(U)]_+.

熱浴残差 z_e = f − K_e f が T の像で |z_e| ≤ r₀ なら

    L(T,e) ≤ min{r₀², β r₀² E[(A(TU)−A(U))_+]}.

右辺の二項目には β が残る。作用増加の正部分の平均が十分小さい場合に効く。ここで用いる熱浴更新は実時間発展とは異なる。

P から Q へ一辺 e だけを更新するとき、作用差に寄与する面は Inc D のうち境界に e を含む面に限られる。この集合を S_e とし A_e をその面和とすると

    r_Q(U) = r_P(U) exp(−β[A_e(QU)−A_e(PU)]).

BGX_path の18段・27段の各一辺更新についてこの式を同時に得る。経路全体の始点からの累積差と、各段だけの作用差は区別する。過去の費用を一段の費用で置き換えることはしていない。

## 外部配置に依存しない集中

BGY_bump、lip、cap、compare、min、concentrate。v は任意の六つの Staple。P_v(y) = Σ_i χ(yv_i)、D_v(y) = 6−P_v(y) とし、A_v(β) を exp(βP_v) で傾けた確率測度での D_v の平均とする。

t > 0 のとき、単位元周囲で u_t(y) = min(1,max(0,t−√(2−2χ(y)))) を用いる。連続性と単位元での正値性、Haar測度の開集合での正値性から積分 m_t > 0。左移動 u_t(x⁻¹y) はどの中心でも積分 m_t を持つ。BGL_chord とトレースの巡回性により P_v(x)−P_v(y) ≤ 6 Chord(x,y)。従って K_t = max(0,−log m_t) を選ぶと BGX_mass と BGX_pressure から

    A_v(β) ≤ D_v(x) + 6t + K_t/β   (β > 0)

が全 v,x で成立する。コンパクト性によって最小化する x が存在する。任意の ε > 0 に対し t = ε/12, B = 1+2 K_t/ε と置けば

    ∀v ∃x, (∀y, D_v(x) ≤ D_v(y)) ∧ ∀β ≥ B, 0 ≤ A_v(β)−D_v(x) ≤ ε.

この量化順序により、しきい値を選んだ後で外部配置を変えても評価は有効。K_t の t → 0 における明示的な増大率は未評価。

## Gibbs平均の上限

BGY_wilson、align、anchor。各外部配置に対して選んだ試行リンク x(U) で D_v(x(U)) が連続なら、BGX_weak により E[Σ W_i] ≤ E[D_v(x(U))]+6t+K_t/β。試行リンクに第 i Staple の逆元を選ぶと

    E[Σ_l W_l] ≤ E[Σ_l (1−χ(v_i⁻¹v_l))] + 6t + K_t/β.

任意の基準 i で成立する。右辺第一項は外部 Staple の不整列の費用。全配置で同じ最小化選択が連続であることは仮定しない。六面の平均を一面に換算する場合は別途対称性を要する。

## 一般DLRによる交換と距離重み付き行和

BGY_exchange、tilt、far、near、row、uniform。BGV_chain と BGP_local を使って射影差 Δ の符号を反転する局所写像 F を構成する。対角の場合は恒等写像。F は有限積Haar保存の持ち上げを持つ。μ の交換不変性は必要ない。BGX_change の変数変換により

    2M = E[(w − (w∘F)r_F) Δ],
    4M² ≤ E[(w − (w∘F)r_F)²] E[Δ²].

M = E[wΔ] は符号付き平均。絶対値の平均の相殺は主張しない。r_F の変動により補正後の重みが増大する場合があり、従来の非対称成分の評価だけでは代用できない。

BGX_pairs の向き付き交換対別の集約を適用する。近傍で u = exp(−mad)、各対の集約重みの補正後二乗平均が 4 a² (L_q u)² 以下、余りが a H u 以下、12 Σ L_q + H ≤ C なら、ブロックは a C u 以下。遠方の単点ブロックでは d ≤ 3z, 0 ≤ z, 6ma ≤ γ, c exp(γr) ≤ C, |F_l| ≤ c exp(−γ(z−r)) を入力する。これらの条件下で

    Σ_l a³ exp(mad_l/2) |Σ_{b(k)=l} F_k| ≤ a C (A+4/m)³ → 0.

0 < a ≤ A, m > 0, C ≥ 0 は列を通じて同じ上限と係数を使う。β は格子ごとに可変。遠方の仮定は必要な減衰率の条件であり、実際の調整Wilson列からその率を構成したとは言えない。近傍の実相関の全表示、補正後二乗平均の一様評価、外部Stapleの整列が残る。BGJの整列反例は保持している。

各格子のGibbs測度は一つに固定。OS完備化、二格子転送、複素Hamiltonian、スペクトル測度族は変更しない。ユークリッド時間と物理実時間を区別する。連続極限の構成および非自明性と正の物理質量ギャップの同時実証は未完了。

## 認証と追記

- 正本ブランチ formal/real-hilbert-uniform-coercive-strong-limit。親 233097d11105f86c0dcced3a4719cec616008d94。
- [BGY R1 診断 #8373](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8373) の両runnerで BGY_ratio の書換えに失敗。指数関数の分子・分母を明示した。定理文22件、記法定義、基点は維持。
- [R2 #8374](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8374)　[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51749863503)　4ecee10149acb477de6ba914a0ae49b6b95ee8dd
- [正式PR #8375](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8375)　[正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51751345344)　29a030426642468156820a9ff07778731ea5db1c
- [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/962111aae40514f23389920261f7d96620aed135/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLocalWilsonLossUniformHaarConcentrationV5_PZ37BGY.lean)　962111aae40514f23389920261f7d96620aed135
- [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51752362035)　差分再利用。全22定理で Classical.choice, Quot.sound, propext のみ。
