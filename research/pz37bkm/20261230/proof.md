# PZ37BKM　Wilson 切断の射影、Haar 交換と六ステープル応答

親は BKL R5。認証対象は末尾の Lean 宣言。有限体積の具体例と一様性の検討は紙上の補足。C60 の有限群や別のサイトの共同忠実性を SU(2) の測度評価に移す仮定は置いていない。

## 1　Wilson 条件付き分解から Gram 上界へ

D=StripL N W は方向1の辺の帯。C は D のうち高さ n 以下の部分。S は高さ n と n+1 の間の W 枚の (1,3) 面。layer、bridge、cut は実際の辺番号で、S が C に接すること、C に接して S に属さない面の可動辺は C の中だけにあることを示す。基底方向は順序付きなので上の方向1の辺は第2辺、下は第0辺に決まる。n=2N−1 では上側が帯外であるが、除去後に必要な閉性は保たれる。

P_C を Wilson の C 更新とする。markov は外側と高さ n 以下だけに依存する X について、P_C X の依存域が高々一層広がることを証明する。更新後は C の値に依存しない。一般の条件付き確率の存在定理は使わず、有限ブロックの Haar 積分で分子と分母を比較する。

t=W|β|、w=exp(−β Σ_{p∈S} χ_p)。action と cancel が C 更新の非正規化重みから S の相互作用を打ち消す。decouple により

    m=P_C(Xw)/P_C(w)

は D 外だけに依存する。実際に分母は e^(−t) 以上で、更新の共通規格化を消した後は C の外にある可動辺は残らない。test は BKK_orth を二度使い、任意の C 外の連続観測 H について

    ⟨H,(X−m)w⟩ = 0

を与える。これは切断による独立性のうち収縮に必要な部分を積分等式として実装したものである。

### 収縮の証明

X は D 外の観測と直交しているとする。Y=P_C X、q=tanh t、a=2/(e^t+e^(−t)) とおく。scale と norm で |1−aw|≤q。Z=X−a(X−m)w とすると ⟨m,Z⟩=⟨m,X⟩=0、⟨Y,Z⟩=‖Y‖²。従って

    ‖Y‖² ≤ ‖Z‖²
    ‖Z‖²+‖m‖² = ‖(1−aw)(X−m)‖²
                ≤ q²(‖X‖²+‖m‖²).

contract と project がこの計算を形式化する。q=0 での除算はない。iterate では毎回 D 外との直交性を更新し、離れた右端との内積を変えずにノルムを収縮させる。

Xᵢ=(χ(PJ i)−m₀)/σ、‖Xᵢ‖₂≤1、Yᵢ=Xᵢ−P_D Xᵢ。residual と gram は各有限更新について不変な確率 μ の下で

    |⟨Yᵢ,Yⱼ⟩| ≤ (q²)^|i−j|

を得る。右端の符号反転と添字交換も使う。入力には Gram 上界、独立性、相関長の仮定がない。ここでの Gram は帯の外側を差し引いた残差に関するもので、無条件の全相関と混同できない。

## 2　幅選択と障害

wilson は BKL_obstruction を上の評価で閉じる。F=ΣXᵢ/N、g=E[F∘T]−EF、対合の密度比≤K、g≥4dK なら

    64d²N ≤ cosh(2W|β|),     log(64d²N) ≤ 2W|β|.

width は |β|>0 のとき、後者を満たす最小正整数 max(1,⌈log(64d²N)/(2|β|)⌉) を構成する。これは緩めた対数必要条件についての最小性であり、利得の存在を保証しない。β=0 では密度比は恒等的に1で、全域 Haar 保存から g=0。固定幅と有界な β でも N→∞ の一様利得は不可能。

## 3　全配置での対合と費用

T は GoodV D を満たす連続対合。例として BKJ_block の各辺の反射 Vₑ↦bₑVₑ⁻¹bₑ が使える。H は [0,1] 値の連続観測。各固定 u≥0 について H(U)+H(TU)>u のときだけ T を施し、残りを固定する。受容領域は T 不変。switch は可測不変集合上の切替で測度保存と対合性を証明する。haar は外側 A ごとにパッチ上へ持ち上げ、制限しても積 Haar を保存することを示す。パッチの単射性から持ち上げた写像にも対合性が従う。

## 4　共有面を含む全作用

A(U)=β[Act(Inc D,TU)−Act(Inc D,U)]。cost は H>0 の領域で |A|≤B なら、切替後に全 U で絶対対数費用≤B を与える。A(TU)=−A(U) を使う。B=C s² と取れば二次上界。BKL_cross の一辺展開を加算して費用を推測する必要はない。作用は接触面の集合全体で評価され、共有面も一回ずつ数える。滑らかに動く非自明な全配置変形を構成したという主張は含まない。切替は可測で、固定の正の閾値 α を保ったまま B<α にすると交換は空になる。

## 5　連続密度と交換後の質量

α>0、δ>0。H>0 なら α≤A≤B および ΔM=M∘T−M≥δ とする。H と H∘T の正領域は交わらない。seed は V=min(A−α,B−A,ΔM−δ)、ε>0 に対し

    H=min(1,max(0,V/ε))

を作り、各条件に ε の余裕がある場所で H=1 を証明する。A の連続性は action と各面の連続性から従う。u を [0,1] で一様に混合すると交換確率は H+H∘T。連続な密度は

    R=1+(H+H∘T)(exp(−A)−1).

ratio、exchange、density は 0≤R≤K=exp B、ER=1、‖R−1‖²≤K−1 と

    E[M(R−1)]=E[H(1−exp(−A))ΔM]

を与える。固定閾値での写像の連続性は不要。密度の式は BGX_change によるもので、元の連続対合 T だけを同定理に入力する。

## 6　六ステープルとエネルギー・エントロピー

M=Σ CJᵢ Xᵢ/N は各一辺更新の平均。BKJ_six と BGL_observe が対象面の更新を六ステープルから構成する。p=EH と置く。mass の二つの下界は

    E[H∘T] ≥ exp(−B)p,
    E[M(R−1)] ≥ (1−exp(−α))δ p.

BKL の Q と比較する。外側ごとに C={H>0} と C′=TC を一対とすると、条件付き Wilson 確率で π(C′)=∫_C exp(−A)dπ≤π(C)。従って Q=E外 min(πC,πC′)≥E[H∘T]。この集合への読み替えは紙上であり、mass は連続な重みで評価している。

gain は BKJ_wilson による ‖F−M‖²≤1/N と Cauchy–Schwarz により、g=E[F(R−1)] に対して

    g/K ≥ [(1−exp(−α))δ p − √((K−1)/N)]/K.

BKK_entropy で非負の候補 Hᵢ、ΣHᵢ≤JH、E Hᵢ≥exp(−cᵢ)、Σwᵢ=1、wᵢ>0、Σwᵢ(cᵢ+log wᵢ)≤L を与えれば p≥exp(−L)/J。ここで必要な事象の重みは交換前に計算できる。g や観測の長距離 Gram 下界を使って cᵢ を設定すると循環する。

### 有限 N の具体的な正質量証人（紙上、Lean 未認証）

N≥1、W≥6、β>0、σ>0。帯の辺を (n,r) で表す。外側はまず全て単位元とする。配置 U は全 i<N の (2i,1) だけを −I とし、他を単位元とする。配置 V は代わりに (2i,3) を全て −I とし、さらに (0,5) に χ(z)=1−η の z∈SU(2) を置く（0<η<2）。各配置内で変更辺は互いに同一面に乗らない。六枚の接触面により Act(U)=12N、Act(V)=12N+6η。いずれも Inc D に限った和である。各辺で bₑ²=VₑUₑ が必要な場合、ここでは Uₑ が中心元のため bₑUₑ⁻¹bₑ=Vₑ。SU(2) の対角化と固有角の半分で平方根を一つ選び、以後固定する。BKJ_block の反射積で TU=V。

基点辺 (2i,0) の更新では U の六ステープルは対象だけが −I、他の五個は I。V では全て I。f(t)=∫χ(y)exp(tχ(y))dy/∫exp(tχ(y))dy とすると

    ΔM(U)=[f(6β)+f(4β)]/σ>0,      ΔF(U)=2/σ.

実際、y と −y を組にすれば分子は χ(y)sinh(tχ(y)) の積分で、t>0 なら単位元近傍で厳密に正。他の変更辺の距離が2以上あることが重要である。η を選ぶと 0<6βη<B にできる。α と δ はそれぞれ 6βη と ΔM(U) より小さく正に取る。ε を十分小さくすれば、作用差・応答差の連続性から U を含む有限円筒で H=1。ΔF の正下界も必要なら seed の最小値に ΔF−δ′ を追加し、0<δ′<2/σ を使う。このとき exchange を F に直接適用して有限 N で正の g を得る。

円筒を定める有限辺集合を Λ、積 Haar 体積を v>0 とする。0≤Act(Inc Λ)≤2|Inc Λ| なので有限更新の不変性から p≥v exp(−2β|Inc Λ|)>0。これは実相関の仮定に依存しないが、体積一様ではない。固定幅、有界 β の障害と整合する。実調整列で H が十分大きい候補を多数作り、重複を差し引いて費用を相殺できるかが未解決。

## 7　スペクトルへの接続と未解決点

EF=0 なら g=E[FR]。上の連続密度を BKJ_joint に入力するには、4dK≤g に達する同一の種領域族と適切なスペクトル入力が必要。無条件に Q≥Q₀>0 とする命題は β=0 や恒等対合を含む設定では偽。特定の実調整列での存在問題は開いている。有限帯重み、真空直交空間上の一様強圧性、連続極限の非自明性と正の物理質量ギャップの同時証明も残る。

## 認証と参照先

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8742) ｜ [Sandbox・独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52669343654) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52670989547) ｜ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52671941195)

- [p4Q2PZ37BKM_layer](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L251)
- [p4Q2PZ37BKM_bridge](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L259)
- [p4Q2PZ37BKM_cut](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L299)
- [p4Q2PZ37BKM_markov](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L324)
- [p4Q2PZ37BKM_action](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L361)
- [p4Q2PZ37BKM_cancel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L371)
- [p4Q2PZ37BKM_decouple](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L383)
- [p4Q2PZ37BKM_test](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L419)
- [p4Q2PZ37BKM_scale](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L437)
- [p4Q2PZ37BKM_norm](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L449)
- [p4Q2PZ37BKM_contract](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L464)
- [p4Q2PZ37BKM_fix](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L493)
- [p4Q2PZ37BKM_project](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L499)
- [p4Q2PZ37BKM_iterate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L538)
- [p4Q2PZ37BKM_residual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L569)
- [p4Q2PZ37BKM_gram](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L606)
- [p4Q2PZ37BKM_wilson](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L641)
- [p4Q2PZ37BKM_switch](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L662)
- [p4Q2PZ37BKM_haar](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L686)
- [p4Q2PZ37BKM_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L711)
- [p4Q2PZ37BKM_ratio](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L724)
- [p4Q2PZ37BKM_exchange](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L763)
- [p4Q2PZ37BKM_mass](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L793)
- [p4Q2PZ37BKM_density](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L835)
- [p4Q2PZ37BKM_gain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L859)
- [p4Q2PZ37BKM_seed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L882)
- [p4Q2PZ37BKM_width](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c9d848b2c9a4d53a24e56bae8ae87609532457c/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM.lean#L903)
