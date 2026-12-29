# PZ37BJT　二箱のゲージ不変反例と Wilson 級数

親 BJS R4 は 28dd2a4d7b0dd10897744fa377c4bdf7cd980e74。定理名の接頭辞は p4Q2PZ37BJT_。認証の SHA、各検査の結果、公理と修復履歴は同階層の record.json を参照。

照合した主な親ソース　[BFL](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/28dd2a4d7b0dd10897744fa377c4bdf7cd980e74/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSStrongCouplingScalingL2SpectralRayV5_PZ37BFL.lean) ｜ [BIS](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/28dd2a4d7b0dd10897744fa377c4bdf7cd980e74/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTransportLimitsProjectedLoopsV1_PZ37BIS.lean) ｜ [BJQ](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/28dd2a4d7b0dd10897744fa377c4bdf7cd980e74/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCesaroLineCoercivityV1_PZ37BJQ.lean) ｜ [BJA](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/28dd2a4d7b0dd10897744fa377c4bdf7cd980e74/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralRelativeTemporalTailDescentV1_PZ37BJA.lean) ｜ [BJS](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/28dd2a4d7b0dd10897744fa377c4bdf7cd980e74/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWeightedBoxExchangeObstructionV1_PZ37BJS.lean)

## 先に確認すべき証明の射程

| 目標 | 判定根拠 | 到達点 |
|---|---|---|
| β=0、六腕交換、ゲージ不変かつ非時間辺条件付き平均零 | 分散 N⁶、境界費用 O(N⁵)、共通の正の局所化因子 | actual で閉じる |
| 非零 β、同じ二箱 | 一端の逆密度で Haar 積分を復元できる。両端と境界の相関を別に制御する必要がある | correct まで形式化。後述の追加論証は未認証 |
| 明示された分離プラケット系列 | 6^k (2/3)^k (1/16)^k=(1/4)^k で総和可能 | uniform で閉じる |
| 元の調整列全体 | 係数・距離・同一の対象を結ぶ表現が必要。BIS と BJS の結合領域は交わらない | 未解決 |

## β=0 での定理と証明

実有限更新 SK 0 S にすべての有限 S で不変な確率測度 μ を取る。BJA の実作用、BIE の射影族、BIC の核同定を合成する。すべての交換中心を一度ずつ考え、非時間辺の情報を H とする。actual は各 γ>0 に対し連続なゲージ不変実観測 u と実数 M を構成し、x をその L² 類として

    E[x|H]=0,   x≠0,   ∀有限 F,   Σ_{z∈F} ‖x−P_z x‖² ≤ M < γ ‖x‖²

を証明する。有限部分和の上限でも同じ。共通固定成分を除いても一様下界は存在しない。この反例の対象は六腕交換形式。物理ハミルトニアンや全熱浴更新のギャップは別の問題である。

### 同じ試験関数で分散と散逸を比較する

時刻0に空間偶数格子箱 B と (1,1,1) だけずらした箱 C を置く。各 N³ 点、互いに素。各層の根からの空間辺積 L_p,R_p は非時間辺だけで決まり、単位配置で1となる。Z_p=L_p U_{p,0} R_p⁻¹ とすると全 Z_p が同じ左右作用を受けるため、中心化した実指標 f に対し X_{pq}=f(Z_p Z_q⁻¹) はゲージ不変。f は ±1 上で異なる値を取り、Haar 分散 V は正。

Y=Σ_{B×C} X_{pq}。BJR の内部・境界分類を二箱に平行移動する。境界集合 B₀ は高々 12N²、内部候補集合 I は高々 6N³ 個。非時間辺が単位元なら I∖B₀ の交換は各箱の対向二点の値を入れ替えるか何も動かさず、Y は厳密に不変。

    d(U) = Σ_{z∈I∖B₀} |Y(U)−Y(T_z U)|
    w(U) = max(1−sup_V |d(Fill(U,V))|,0).

Fill は非時間辺を U、時間辺を V から取る。連続写像の一様ノルムで上限を構成する。BJS_translate とゲージの逆作用で上限はゲージ不変。w は H 可測、全交換で固定され、w(1)=1。BIJ_full より W=∫w²dμ>0。w≠0 では d<1 となる。

chart は閉路のどちらの時間辺を更新しても、残りを固定すればその群変数から閉路への写像が Haar 保存となることを示す。異なる二対の片方だけに現れる時間辺で積分すると交差項は消える。variance は任意の部分集合 S⊆B×C に対して

    E[w Σ_S X_{pq}|H] = 0,   ‖w Σ_S X_{pq}‖² = |S| W V

を示す。分散は積分した値。任意の連続な H 可測重みを許す。全体では N⁶ W V。境界一中心で動き得る対は高々 12N³ 個であり、動かない部分を取り除いて射影残差のノルムを評価すると

    M ≤ 144 N⁵ W V + 6 N³ W.

従って比は 144/N + 6/(N³ V) 以下。W が箱とともに小さくなっても比の評価には影響しない。BJC・BJK・BJN の障害と両立する。

## 散逸回復の判定

recovery は各 x∈E について有限の中心集合 F を取れるという量化のもとで、γ‖x‖² 以下にならない残差和の存在と、各 v_z∈ker P_z についての証人和

    Σ_{z∈F} (2⟨x,v_z⟩−‖v_z‖²) ≥ γ‖x‖²

の存在が同値であることを示す。平方完成で最適な証人は x−P_z x。example は P_z v≠v の証人があるとき ker P_z が非零で、中心 z だけで係数1を回復することを示す。F の全 x 共通性や、上限がちょうど γ のときの有限集合での達成は主張しない。

## 非零 β の補正と次の証明の見通し

refresh, correct は任意の β=b で、時間辺 j を片端に持つ閉路 Z、外側可測の可積分 h、一辺の実重み I_j に対し

    ∫ h f(Z)/I_j dμ = (∫ h/I_j dμ)(∫ f dHaar)

を与える。この等式は一辺ごとに適用する。以下は次段階用の通常の論証で、今回の Lean 認証には含まれない。

1. 二箱の選択時間辺は同じ箱で距離2以上、異なる箱で空間三成分の差がすべて奇数。どの一枚のプラケットも二本を含まない。従って選択した他の時間辺の重みは j の外側可測になる。これは二箱の無条件独立性を意味しない。
2. c=exp(−48|b|)。補助ベクトル D=w Σ X_{pq}/(I_p I_q) を取る。一方にしかない端で correct を適用すると異なる対の交差項は消える。各対で X_{pq}² にも同じ式を使えば、任意の H 可測 L² 成分 g に対し ⟨D,wY−g⟩≥c²N⁶ W V、‖D‖²≤c⁻²⟨D,wY−g⟩。BJS_dual 型の平方完成から分散下界 c⁴N⁶WV を得る見通しがある。
3. 境界の一行の二乗を項数だけで抑えると O(N⁶) となり、12N² 中心との積では失敗する。必要なのは一行 O(N³) の評価。次の手順で通常の論証を組み立てられる。

### 境界項に必要な比較（Lean 未認証）

SU(2) の実指標 χ は中心元 −1 による符号反転から Haar 平均零。行和の二乗は、他端の輸送済み行列和の正規化 Hilbert–Schmidt ノルム二乗以下。これを展開すると対角項は N³、交差項は χ(Z_q Z_{q′}⁻¹) である。各項には w² を掛けたまま積分する。事象確率の下限で割らない。

q と q′ の空間最大座標差を d>0、ρ=72|b|<1 とする。q の時間辺を起点に BJA_buffer の再帰で d−1 回拡張する。HaloJ の各辺は起点と一枚のプラケットを共有するため AZG_boundary_coordinate により各座標の増分は高々1。帰納法で得る時間辺集合 S は q′ を含まない。存在命題だけでは外径は読めないので、形式化する際はこの帰納不変量が必要。

S の更新中は輸送を作る空間辺と q′ を固定し、試験関数を q の一辺の関数に凍結する。外部配置 U と、全時間辺を中央元 −1 で反転した U′ を比較する。S 内の変数にも同じ変換を行うと、時間方向を含むプラケットには時間辺が二本あるため作用が保存される。Haar 積も保存される。二つの更新で試験関数を変えないことが鍵である。凍結した q′ の値を反転しないので、二つの積分は符号が逆になる。BJA_mix の証明にある AZD の比較と AZE の一辺観測評価を U,U′ に適用すると、各積分の絶対値は ρ^d/(1−ρ) 以下。w² は S の外だけで決まり、BJA_refresh で元の積分に戻すと上界に W が掛かる。

最大座標差 d の殻には高々 (2d+1)³−(2d−1)³=24d²+2 点。従って一行あたりの重み付き二乗平均は

    N³ W [1 + Σ_{d≥1} (24d²+2) ρ^d/(1−ρ)]

以下。六腕で影響を受ける行と列は合計高々6本。行列の重複を補う交点の項も高々36個で、二乗和の定数倍の評価が使える。これにより境界費用は O_b(N⁵ W) まで下がる。内部では同じ局所化を使い、射影残差の係数 r/(1+r) を1で抑える。

### 連続なゲージ不変代表（Lean 未認証）

w は H 可測なので Y の条件付き平均だけを近似すればよい。有限経路から作った Y には有限支持がある。BJA_mix の時間辺集合 S_n による更新平均 R_n Y は連続であり、ゲージ変換を S_n 内にも同時に掛ける変数変換でゲージ不変。HideE を施した外部配置に対する更新平均との一様誤差を δ_n→0 とする。BJA_refresh から E[R_n Y|H]=E[Y|H]。従って R_n Y とこの条件付き平均の差はほとんど至る所で 2δ_n 以下。二つの近似の差に BIJ_full を適用すると、連続関数の一様 Cauchy 性が得られる。極限を g とすれば w(Y−g) が望む連続代表になる。存在だけの輸送定理から有限支持を推測せず、road の構成に支持有限性を保持することが必要である。

これらの追加計算には、符号反転時の有限更新の変数変換、明示的なバッファの外径、有限経路の支持管理という未形式化部分がある。β=0 の actual と異なり、非零 β のゲージ不変反例を認証済みとは数えない。

## Wilson 級数と調整列を区別する

layer, tail, uniform は BJS_coeff と AZH に基づく BJS_mix を再利用する。|b|≤1/6912、cylinder DLR 確率測度、任意の a>0 に対し (1/16)^n<a を満たす n を枝データの選択より先に固定できる。第 k 層 F_k は BJS の正規化された実 Wilson 係数・流束と、第1空間軸に n+k+2 ずらしたプラケットとの共分散の積を 6^k 枝で和したもの。

    |F_k| ≤ 8(1/16)^n (1/4)^k,
    |Σ_{k≥0} F_k| ≤ 32a/3,
    |Σ_{k≥0} F_k − Σ_{k<l} F_k| ≤ (32a/3)(1/4)^l.

枝数の増加を係数と空間混合の減衰が上回る。交換ギャップ、級数の収束や尾部予算を仮定しない。係数の形と分離距離はこの族の定義で指定した。原問題の調整列をこの級数に同定したわけではない。

### 原問題へ進む前の反証試験

- BJQ_tuned の F は任意の列で、展開近似と予算は data の中にある。data を外して F を自由変数のままにすると、F_n=1、a_n=1/(n+1) で結論は偽。これは物理的に指定された列の反例ではない。
- 分離を外し β=0 で同一プラケットとの実指標の共分散を取ると、Haar 分散は正の定数であり a に比例して消えない。接触項を含む原式では係数の縮小、差分相殺、または独立の近距離評価が不可欠。
- BIS_spatial の large は最終的に β_n≥1、BJS_mix は |β_n|≤1/6912。両方を同じ添字の末尾で満たす列は存在しない。BIS の結論は重み付き行和 RowX で、ここで得た分離級数の和とも異なる。仮定と対象の二つの橋渡しが要る。
- BFL_sequence は非零強結合列で a_n→0、2a_n k_n→t>0 のとき、同定されたモデルの −log(r_n)/(2a_n) が 7/(23040 a_n) 以上で発散し、指定の有界な相関が消失することを示す。固定した強結合のままでは非自明な有限物理スケールの極限を示せない。一般の調整経路が不可能という結論は出ない。

## 次に

元の調整列の定義と結合領域を固定し、短距離・接触項の反証試験を行う。許される展開、係数と分離の由来、残差上界を同一の添字で通常の証明として閉じてから Lean に移す。非零 β の二箱ではバッファ外径と符号反転比較を先に検証する。連続極限、非自明性と正の物理質量ギャップの同時実証は未完了。
