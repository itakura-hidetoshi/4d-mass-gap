# PZ37BFZ　単一の正時間から生成子の下界と複素スペクトルへ

[正式PR #8275](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8275) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/347b4707719fac7fbf678ba12c7d9df74380509b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralDyadicGeneratorSpectralGapV5_PZ37BFZ.lean) ｜ [認証記録](record.json)

R1 #8274 は9宣言を初回認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 347b4707719fac7fbf678ba12c7d9df74380509b、正式検証head 38fff3bcfdcc63b9a59ab2e250d76d2a5b0c7afa。許容公理は Classical.choice、Quot.sound、propext のみ。

## 何を仮定するか

複素Hilbert空間上の対称な強連続収縮半群 T。T(0)=I、半群則と対称性は非負時間で使う。生成子の符号は T'(0+)x=−Hx。x は任意の定義域ベクトル。実数 m は任意で、正のギャップの解釈には m>0 が要る。

BFZ_gap は稠密な線形試験写像 X と格子側の時刻 τₙ→t>0、ノルム Nₙ(f)→‖Xf‖、対角相関 Cₙ(f)→Re⟨Xf,T(t)Xf⟩ を仮定する。各 f ごとに十分大きい n で 0≤Cₙ(f)≤exp(−mτₙ)Nₙ(f)²。BFN_dense がこの上界を同じ極限時刻で全ベクトルへ移す。格子側では t/2ⁿ のデータを求めない。

## 証明の経路

1. BFZ_half は対称性と半群則で ‖T(u/2)x‖²=Re⟨x,T(u)x⟩ を得る。平方根の順序と Cauchy–Schwarz により、時刻 u の対角上界から u/2 の同じ率の上界を得る。BFZ_dyadic は同じ x で繰り返す。
2. BFZ_energy は uₙ=t·2⁻ⁿ→0+ として次の不等式の両側で極限を取る。

   (1−exp(−m uₙ))‖x‖²/uₙ ≤ Re⟨x,(x−T(uₙ)x)/uₙ⟩.

   左は m‖x‖²、右は Re⟨x,Hx⟩。BCI_coercive の差商評価を複素空間の実部と離散時刻列に合わせた。BCI の熱浴半群を物理転送と同一視しない。ここまでは x ごとの評価で十分。
3. BFZ_lower は s<m で (m−s)‖x‖≤‖Hx−sx‖ を与える。BFZ_resolvent では固有核が零であることから BEQ_dense を適用し、閉性と BEQ_inverse で全空間上の逆作用素を構成する。作用素ノルムは 1/(m−s) 以下。
4. BFZ_spectrum は非実点を BDT_nonreal で除き、グラフの複素スペクトルを実軸の [m,∞) に制限する。スペクトルは既存のグラフ規約に従い、全空間上の有界な逆作用素 V が存在しない点の集合とする。
5. BFZ_transfer は BFY_graph の全右微分グラフ、閉性、自己共役性を再利用する。BFZ_nonnegative は BFW_bounds を t=1,m=0 に使う。BFZ_gap が BFN_dense と BFZ_transfer を合成する。

BFY_gap で求めていた射影族・スペクトル測度族・全正時間の対角積分表示はこの包含の入力から外れる。スペクトル射影の構成、台の同定、積分表示には従来の別の証明が要る。m がスペクトル下端に一致するとは主張しない。

## 適用の境界

- 真空を含む空間で T(t)Ω=Ω、‖Ω‖=1 なら m>0 の全ベクトル上界は成立しない。正のギャップを論じるには真空直交部分で半群の不変性、稠密性、上界をそろえる。零空間でも包含自体は成立するため非自明性の証明は独立に要る。
- 固定強結合では既知の物理単位下界 7/(23040a) と正の固定物理時間での有界励起の消失障害が残る。熱浴時間、二格子転送のEuclidean時間 2ak、物理実時間を区別する。
- 調整Wilson列では各 a の同じGibbs測度、OS完備化、二格子転送、複素Hamiltonian、スペクトル測度族の対応を維持する。エネルギー・エントロピー競合とYoshida型空間混合の評価を、真空差引き固定物理台の観測量とその有限線形結合へ移すことが残る。
- 計画Eの BFY_average が与える正の相関下界は、極限ベクトルを零から分離する側に使う。例えば同じ試験ベクトルで b exp(−Lτₙ)≤Cₙ≤exp(−mτₙ)Nₙ² があり b>0 なら極限で ‖Xf‖²≥b exp((m−L)t)>0。上界を稠密族で示す仕事と、下界を一つの生き残る観測量で示す仕事を分けられる。これは数式上の帰結であり、今回の9宣言にWilson列での実証は含まない。
- 計画Fの BFY_block で得る (1−η)min(α,γ) は、正しい単位で同じ生成子の形式に対する一様評価なら BFZ_spectrum へ直接接続できる。粗視化射影による形式領域の保存と、捨てる成分の下界、交差項の評価は別途必要。
