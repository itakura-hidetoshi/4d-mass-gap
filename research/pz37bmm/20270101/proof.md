# BMM　同一方策での到達速度、誤差と端点費用

[親の証明と記法](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/56a7ecd7385f0f06dee6457ccacbe90524b1f513/research/pz37bml/20270101/proof.md) を使う。有限周期箱、各空間周期は2以上。β,t≥1。以下で BMM_ は MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_ の略。紙上での核・作用の解釈と Lean の仮定を分けて記す。

## 1　二段の重み

時刻 x,y,z の基底状態を s,h(y),t'、移送固有値を l とする。初時刻と末時刻の空間半作用および各層固有の時間作用を A,B に残す。両半作用が同一の中間ポテンシャル V を参照するとき、Haar 積分内で

    [A exp(V/2) h/(l s)] [B exp(V/2) t'/(l h)] F
      = t'/(l² s) A B exp(V) F.

BMM_bridge は s,l と全 h が非零のとき任意の試験 F についてこの積分等式を与える。条件付き確率への正規化には分母の有限正値と可積分性を別途使う。有限箱で連続正密度、コンパクト群、確率 Haar なら成立する。中間の正方向辺は自軸と他の2軸が張る前後各1面、時間方向の前後各1面に入る。各面でその辺は一度だけ現れる。単位四元数の左右乗法と共役は直交写像なので傾斜ベクトルの長さは高々6β。

一頂点の同軸の出辺と入辺は周期2でも異なる。面内の同軸二辺は横にずれるのでこの対を含む面はない。他の変数を固定すると二辺の密度は a(u)b(v)。BMM_pair は積試験の反復積分を因数分解する。定数試験との比から条件付き独立、中心化交差項零を得る。格子の入射、Haar 分解、正の基底状態との同定は紙上。未来を参照して場を選ばない。

## 2　平行辺と積分

BML_trace の下界2と一辺の横分散下界を組ごとに用いる。方向 i の両端で数えた速度二乗を W_i とすれば ΣW_i=2Z。各方向の条件付き分散から 2β²W_i≤(4+6β)A を得る段階は実測度側の入力。BMM_incidence は3方向を平均する。BMM_gain は y 平均後の (4/3)β²Z≤(4+6β)A、A≤(3+12β)J、P≤S−2J/7 を使い、BML_integrate を 2Z/3 に適用して

    ∫S−∫P ≥ (4/1575) ∫Z

を得る。固定 y の反例は BML §1 のまま。周期1の自己ループには適用しない。

## 3　到達速度の直接計算

旧方策の整列入力 x、出力 w、対称行列 D、混合ベクトル b=Bx、残差 ρ=Dw−b を用いる。任意の補助方向 y に対し

    |x|²−|w|² = 2〈y,Dx−b−ρ〉+|x−Dy|²−|w−Dy|².

BMM_dual は平方展開と対称性だけを使う。BMM_reach は最後の非正項を落とし BML_reach で合計する。有限箱の同じ旧方策の経路空間で整列してから積分する。実速度への共役は等長で、次段のノルムを変えない。係数と各項の可積分性が必要である。補助方向は証明用で制御には使わない。

BML §3 の記法で R=diag(βr_e I), S=diag(β[v_e]×), B=R+S, D=R+Γ。Γ は空間作用の負の Hessian と後続の符号付き費用の条件付き平均および料金 I/t の和。R が零になり得るので各辺で任意の実スカラー d_e を選び y_e=d_e x_e とする。BMM_skew より 〈y,Sx〉=0 だが |Bx|²=|Rx|²+|Sx|²。従って一段損失の上界は

    L = 2〈y,Γx−ρ〉+|(I−R diag(d_e))x−Γy|².

βr_e が零から離れる辺では d_e=1/(βr_e) として対角項が完全に消える。小さい辺では d_e=0 でも式は有効。全ての辺で R が可逆との仮定は不要。方向を制限しない y で S を落とすと誤り。例えば x=(1,0), Sx=(0,1), y=(0,1) で交差は1。B=0 かつ厳密最小化なら w=0 で正の到達保証はない。

### 逆係数を使わない第二の到達式（紙上）

さらに BML §3 の分解を満たす同じ旧方策で、C_i(x)=〈x,R_i x〉、q_i は旧方策の符号付き残額とする。ここでは残差 ρ_i=D_i w_i−B_i x_i を真の係数で計算する。恒等式

    q_i = C_i(x_i) − 〈w_i,D_i w_i〉 + 2〈ρ_i,w_i〉

に D_i の空間作用分解を代入し、次段の整列入力 x_{i+1} へ条件付き平均で移す。p_{i+1} は同じ速度での空間 Hessian。Δ_i=C_i(w_i)−E_i C_{i+1}(x_{i+1}) と置く。ここで E_i は現在までの条件付き期待値である。すると

    C_i(x_i)−E_i C_{i+1}(x_{i+1})
      = q_i−E_i q_{i+1}+Δ_i+E_i(2q_{i+1}−p_{i+1})
        + |w_i|²/t−2〈ρ_i,w_i〉.

従って U_N には次の下界もある。

    β U_N ≥ E[C₀(x₀)−q₀+q_N]
      − Σ E[Δ_i+2q_{i+1}−p_{i+1}+|w_i|²/t−2〈ρ_i,w_i〉].

これは r_e≤1 と望遠和だけを使い、符号付き q_N の符号を仮定しない。終端が完全固定で q_N=C_N の場合、右辺に未知の C_N が再登場する。独立な下界が無い限り到達保証に使わない。特に第6節の p−2q の上界はここで必要な 2q−p の上界と向きが逆である。これを取り違えて循環させない。先の BMM_dual の経路には q_N が不要である。

## 4　同じ観測と物理時間

ここで B=(I−T)/a。BMM_same は B が対称半正定値で ‖B²g‖≤‖Bg‖≤‖g‖ なら m₃≤m₂、0≤〈g−Bg,B(g−Bg)〉=m₁−2m₂+m₃ より m₂≤m₁ を得る。BML_same で規格化、応答、低損失を同時に結論する。これは十分条件であり高周波成分への制約を強める。d=‖g+Bg‖≥‖g‖ なので同じ g の H R₀²+L R₀≤C‖g‖ は C d で抑えられる。ここで R₀ は中央速度の L² 上界、H,L は Hessian と勾配上界。具体的な g の構成は残る。

片側試験と端点 Fisher 上限が与える 31‖Tⁿf‖²≤1 を必要条件の検査だけに用いる。‖f‖=1、自己共役縮小、0<a<1、低損失ならスペクトル測度と偶数乗の凸性で ‖Tⁿf‖≥(1−a)ⁿ≥1−na。BMM_time は後者と 5kna≤1 より k<1/4 を証明する。より鋭く紙上では

    na ≥ a log(31)/(−2 log(1−a)),   k ≤ −2 log(1−a)/(5a log(31)).

従って a→0 で liminf na≥log(31)/2、limsup k≤2/(5 log(31))。等号付近では床関数を含む有限 a の検査が要る。これは成立範囲の除外に使い、速度や Fisher の導出には使わない。

## 5　誤差を含む端点検査

N=n−1、時刻 i の旧・新の残る期待費用を P_i,Q_i と書く。この節の Q は料金込みである。旧方策の同じ入力速度の二乗平均を U_i とする。新方策が旧制御を一段使い後続で切替可能なら、最適値では費用差が始点に向かって減らない。近似実行で超過 e_i を許せば

    P_{i+1}−Q_{i+1} ≤ P_i−Q_i+e_i.

BMM_trial は D≥mI, m>0、Du=b に対し BML_matrix と BML_error を合成して試行の超過を |Dw−b|²/m で抑える。異なる近似係数を使う場合、真の残差を再計算するか係数差を含む上界が要る。残差を旧方策の到達計算で使うこと自体は費用への加算ではない。新方策の超過と積分誤差の各項を一度ずつ加える。終端誤差は終端差で控除するか始点予算を同額減らす。

BMM_window は U_N≥U₀−Σ E L_i、終端差≥4U_N/1575 と上の再帰から

    I ≤ Q₀ ≤ P₀+Σe_i−(4/1575)(U₀−Σ E L_i)

の右辺が1/30以下なら 30Q₀≤1 と 30I≤1 を与える。I≤Q₀ には端点条件付き射影が必要。P₀、各 L_i、e_i は最終の I や Gram を用いず見積もる。U₀−Σ E L_i≤0 の場合は自明な U_N≥0 を使えるが正の改善は保証できない。

### 物理時間と速度料金の同時検査（紙上）

同じ旧方策で U_j=E|x_j|² とし、入力 x₀ を除く各到達速度の料金 U_j/t が旧費用 P₀ に非負項として一度ずつ含まれるとする。部分和の全てで BMM_reach を使えば

    t P₀ ≥ Σ_{j=1}^N U_j ≥ N U₀−Σ_{i=0}^{N−1}(N−i) E L_i.

この必要条件は最終の Fisher 上界を仮定しない。もし P₀≤M、全ての部分和で U₀−Σ_{i<j} E L_i≥u>0 なら t M≥(n−1)u。低損失と端点上限が両立する調整列では liminf a t≥u log(31)/(2M)。従って固定 t、有限 M、全層での正の一様到達保証を同時に課す経路は成立しない。終端だけの正下界にはこの排除は及ばない。t を大きくすると D≥I/t に基づく近似費用上界 t|ρ|² も大きくなる。例えば t が 1/a のオーダー、n も 1/a のオーダーなら、この上界の総和を o(1) にするための十分条件は時刻平均 E|ρ|²=o(a²)。積分誤差は別計上する。

## 6　同じ場の絶対値費用

再び q(w)=c+〈w,Dw〉−2〈b,w〉 は符号付き部分とする。BMM_block は D≥mI と 2|b|²≤m(K−p+2c) から p−2q(w)≤K を全 w で得る。BMM_local は原点を任意の y に移し、必要な十分条件を

    2|b−Dy|² ≤ m(K−p+2q(y))

に緩められる場合を扱う。y が厳密最小点なら残差零で BML_barrier の境界に一致する。y は w と異なってもよい。BMM_cost は実行した同じ w について P=h+q(w)、F=1−2U+p+2h を要求し、BML_cost に接続する。上の微分予算、H,L,R₀≥0 と K の一様上界があれば費用は C[16(1+√(16/15+K))+45/4] 以下。点ごとなら条件付き平均を取ってから同じ中央場で適用する。真の作用に対する余裕の一様性は残る。

## 7　四方向

BMM_axes は BMK_axes を用い同一 Hilbert 空間の四つの差観測の二乗ノルム≥m、相互距離二乗≤δ から和の二乗ノルム≥16m−6δ を得る。正四面体で等号の消失がある。BMM_limit は 16m>6δ、一様 c>0、G_i がこの下界を満たし A_i≥cG_i かつ両列が収束する場合に g>0、a≥cg>0 を得る。共通反射状態の存在、全真空直交空間にわたる強圧性、極限の構成はこのスカラー極限からは出ない。

## 残る実系での判定

同一の調整列と g を固定し、条件付き Haar の同定、符号付き Γ の到達方向別評価、真の残差と積分誤差、中央場の微分評価、時間窓を揃える必要がある。check.py は有限代数例と必要時間の独立検算であり、調整列の観測値は含まない。

## Lean 宣言と証拠

- [p4Q2PZ37BMM_bridge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L71)
- [p4Q2PZ37BMM_pair](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L86)
- [p4Q2PZ37BMM_incidence](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L95)
- [p4Q2PZ37BMM_gain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L104)
- [p4Q2PZ37BMM_skew](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L117)
- [p4Q2PZ37BMM_dual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L125)
- [p4Q2PZ37BMM_reach](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L133)
- [p4Q2PZ37BMM_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L144)
- [p4Q2PZ37BMM_window](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L154)
- [p4Q2PZ37BMM_block](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L165)
- [p4Q2PZ37BMM_local](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L176)
- [p4Q2PZ37BMM_same](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L188)
- [p4Q2PZ37BMM_time](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L208)
- [p4Q2PZ37BMM_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L216)
- [p4Q2PZ37BMM_axes](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L233)
- [p4Q2PZ37BMM_limit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0467f84baf5e834035b0a871bd80ce7f0dbefe6c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM.lean#L246)

[二つの独立実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53109240229) ・ [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8918) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53110997237)
