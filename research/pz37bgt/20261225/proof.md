# BGT R2　局所交換、Wilson平均と空間行和
2026年12月25日 JST

## 正本で検査した範囲

BGS R5を直接importし、14定理を追加した。以下の短名の接頭辞は MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_。同一格子で一つの測度を用いる。熱浴更新はユークリッド二格子転送とも物理実時間発展とも区別する。既存のOS完備化、転送、Hamiltonianとスペクトル測度族には変更を加えていない。

### 1　幾何と作用差（density、geometry）

中心辺の六つの面それぞれの外側三辺をArmで表す。FullTはその18辺、WingsT dは横軸dを除いた12辺。既存の格子のIncを用い、重複除去した影響面集合の濃度をLeanカーネルで直接計算した。有限集合DのWilson重みをIWとすると、各面の指標が[−1,1]に属すことから、任意の配置U,Vについて
`IW β D U / IW β D V ≤ exp(2 |Inc D| |β|)`。
|D|=12の三つのWingsTでは56面、係数112。FullTでは72面、係数144。任意の12辺・18辺に対する個数の主張はしていない。旧係数216はコピー経路の絶対連続性を保証しない。

### 2　反転を含む交換（signed、gibbs）

sを恒等または逆元とする。各対では順に
(x,y) → (xy,y) → (xy,s(x)) → (s(y),s(x))。
各段は片方だけを変更し、積Haar確率を保つ。第2段は(a,b)↦(a,s(ab⁻¹))、第3段は(a,b)↦(s(s(b)⁻¹a),b)。逆元保存とBGS_haarを合成した。

gibbsは配置空間上の確率ν、連続でνを保つT、非負連続fについて
`∫ f(TU) IW(U) dν ≤ R ∫ f(U) IW(U) dν`
を与える。R=exp(2 |Inc D| |β|)。νは基準測度で、μを不変と仮定していない。正の共通分配関数で割れば同じ比較を得る。

格子への適用は次の数学的合成による。Dの外側を固定し、内側を独立Haarとした配置分布をνとする。対以外の座標についてFubiniを使うとsignedの各段、従って各途中合成はνを保つ。外部配置は不変なので条件付きWilson確率についてgibbsを使え、外部を同じDLR測度で積分して各途中分布を支配する。BGSの30通りの列挙では同方向の異軸交換で未使用の横軸を除いたWingsT、向き反転でFullTとなる。30通りの対分解からこれらの支持への対応、積測度への持ち上げとDLR再積分は今回のLean定理に含めていない。

### 3　熱浴比較（common、heat）

XとYが一辺eだけで違うなら、二配置の熱浴条件付き平均Kₑfは等しい。両配置の分布が同じμに対して非負連続試験関数でR倍支配されるとき、
`∫(f(XU)−f(YU))² dμ ≤ 4 R ‖f−Kₑf‖²₂`。
共通の平均を引き、差の二乗を各残差の二乗和の2倍で抑えた。二点同時分布の支配は仮定しない。DLR条件下ではBGQ_conditionalから条件付き分散へ移せる。更新数18と27の混雑度は区別する。

### 4　Wilson平均の直接下限（lower、wilson、scale）

BGI_sixで一リンクのポテンシャルの絶対値は6以下。分子の重みにexp(−6|β|)の下限を使い、BGG_haarで1−χ(yg)のHaar平均を1とする。BGI_normalizerの分配関数上界exp(6|β|)、BGL_kernelとBGL_face、BBZ_integrateとDLR不変性を合成すると任意の実β、任意の面について
`exp(−12|β|) ≤ Eμ Wₚ`。
各格子にそのβのDLR確率μₙを取り、aₙ→0、最終的に|βₙ|≥1、Rₙ≥exp(12|βₙ|)、Dₙ≤Kなら
`aₙ² Dₙ < βₙ² · 18 · 120 Eμₙ Wₚₙ · 324 Rₙ`
が最終的に成立する。これはBGS_obstructionの下限仮定を実際のWilson平均で満たす結果。Rは選んだ比較係数であり、最良定数の下限ではない。

### 5　交換二乗平均（triangle、point、cov）

BGK_directionの達成方向を選びBGL_chordを二回使うと弦長に三角不等式が成立する。共通辺の逆元を中間点zに選べば、BGM_squareとBGL_faceからd(z,vₗ)²=2Wₚₗ。BGM_signedとBGL_projectionで|Δ|≤4d(vᵢ,vₖ)。従って
`Δ² ≤ 16(d(z,vᵢ)+d(z,vₖ))² ≤ 64(Wₚᵢ+Wₚₖ)`。
選んだ二面の平均が各ε以下ならEμΔ²≤128ε。任意の確率測度、共通辺の有効な六面チャート、異なるi,kで成立し、強結合もDLRも不要。BGSの46080/95に対し係数比は19/72。改善の源は点ごとの幾何で、共分散の符号を仮定していない。

BGN_identityから任意の共通中心cで
`E[(A−c)²]+E[(A'−c)²]−2E[(A−c)(A'−c)] ≤128ε`。
中心が両者の平均なら通常の共分散表示。|EΔ|、E|Δ|、EΔ²は異なる。前二者への移送は|EΔ|≤E|Δ|≤√(EΔ²)による。

### 6　近傍費用とYoshida型混合（gap、row）

固定強結合 |β|≤1/6912。近傍のラベルごとに、集約済みの符号付き和が一つの次数nのHaar積分項の有限和であり、六文字の長さnの語に重複なく対応し、各係数の絶対値がC exp(−mad)以下とする。次数はラベルごとに異なってよい。計数は6ⁿ以下、個々の抑制は(1/12)ⁿ/n!以下。2⁻ⁿ≤aなら対数予算が成立することをgapで示し、BGG_residualで近傍費用をaC exp(−mad)以下にした。BGR_rowの混合仮定、6ma≤7/23040、前置係数条件、遠方単独条件、ラベル閉性、0<a≤A、m>0の下で
`Σ a³ exp(mad/2) |Gₗ| ≤ a C (A+4/m)³`。
ここでGₗは各ラベルに集約した符号付き和。全次数の各項に同じ予算を何度も割り当てることはできない。低次奇数項の非消失とBGJの整列反例を保つ。実際の全近傍項での表現の構成、低次の相殺、調整列での一様混合は未確立。

## 診断・修復

R1では反転の二重適用の簡約、絶対値の直後の乗算記号、測度の像による積分の書き換えにエラーがあった。両runnerの診断を固定し、R2で場合分け、空白と連続性の型、変数変換の明示により修復した。全14定理の文・記法と親を保存。R1の失敗証拠、R2の修復受領書と公理監査はrecord.json参照。

正式PR [#8354](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8354)　[Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e78286f762573db8846eb72386c389bdf58b1647/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralGibbsIncidenceSignedCovarianceV5_PZ37BGT.lean)

[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51689527989)・[正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51690770250)・[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51691621375)

検証SHA 2649ac2bb9451e8193d5c8493160fbf58b8fbf90。正本SHA e78286f762573db8846eb72386c389bdf58b1647。候補と正本のblob aba4d69f6a4cff835459e0098fffe3387874b0ce。runner 1000462589 / 1000462590。14件すべて Classical.choice、Quot.sound、propext と一致。公開は exact_no_build_imports_success。
