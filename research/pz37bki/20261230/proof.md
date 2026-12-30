# PZ37BKI　中心反転の障害と局所輸送の条件

## 規格化と反例

BKHの一面標準偏差 σ>0 を維持し、F=(平均−m)/σ とする。直線平均の分散を分母に入れない。積Haar（β=0）では規格化相関和を N で割ると 1/N。したがって全結合で一様な結論には反例がある。BKH以前の反例と障害の仮定を変更しない。

## 固定中心反転には二つの障害がある

1. **平均の符号。** 到達条件 3d≤Y+dR と 2R≤1+R² から 5d≤2Y+dR²。E R²≤1/2 より E Y≥9d/4（drift）。方向1の基点辺の固定集合 I を中心反転すると、間隔2の対象面では選んだトレースだけが符号反転する。正側の Y は F−2Σ_I Xᵢ/(Nσ)。共通平均 m≥0 で E Y≤0 なので一本も成立しない（center）。m≤0 では負側に同じ議論を −X で適用する。したがっていずれの符号の m でも固定反転だけで両側を同時に満たすことはできない。Lean は反転後の式と平均を入力する。集合を配置で選ぶと E[1_I Xᵢ]=P(i∈I)m とは限らず、この証明は及ばない。
2. **絶対費用。** |Xᵢ|≤1 から 9dNσ/4≤2n。βσ≥c なら βn≥αN、α=9dc/8（support）。6n 枚のエネルギー和 H≥0 で EH<3n/2 とする。費用 k<6βn なら密度比条件から R²<1 上 H>3n。従って全域で H+3nR²≥3n となり矛盾（cost）。同じ対合の枝に制限した被覆を対合後に積分すると各枝は BKH_seed で 1/2 以上、枝数は 2J 以下（overlap）。

紙上で数え上げると、各集合の寄与をまとめて
Σᵢ exp(−3βnᵢ) ≤ 2J Σ_{I⊆[N]} exp(−3β|I|) = 2J(1+exp(−3β))^N ≤ 2J exp(αN)
が exp(−3β)≤α で成立する。BKA_entropy により exp(−L)≤Σᵢ exp(−kᵢ)/2。各項で費用を二分すれば exp(−L)/J≤exp(−2αN)（entropy）。α 固定で N→∞ のとき消えるのはこの方式の保証値。Lean の count は上記の重み付き計数を入力とする。6n の実格子数え上げ、DLR低温極限と一面分散下界の全格子への移送も紙上に残る。

## 一般軸・配置依存の対合

任意の χ(u)=0 の SU(2) 元に BHA_blend を適用し c²+s²=1 の正負回転を構成する（axis）。対平均の損失は (1−c)χ(x)≤s²（c≥0）。同じ辺を一度ずつ通る M 枚なら、巡回性と逆向きのトレース不変性で正方向に揃え、対平均の費用は βMs² 以下（β≥0）。rotation は一面の評価。片側の例 x=u では χ(u²)=−1 なので一次項が残る。平均から個々の密度比までは従わない。

固定した外側 x で b=b(x) とし y↦by⁻¹b を使う（reflect、block）。逆元と左右移動でHaar積分を保ち、二度作用させると元に戻る。連続 b なら積空間で連続・可測、第一成分を固定し連続試験関数の積分を保つ。b(x)=x が非定数例。全格子の GoodV への移送や小変位は自動ではない。例えば y=−b でも不動点なので点別の正の移動幅はない。

KuuOS main 9a1c4ee3613adf19c290c4458df9bf12104b6b9d を参照。QiC60SharedEdgeStrictJointDescentV6_16.selectedV616UniqueDescent の全射を (x,y)↦x にとると、軸が各ファイバーで一定であることと外側への一意な降下が同値。連続性は切断 x↦(x,1) から得る。PolygonRotationTransport の合成は局所化後の比較、DependentOriginationEtaV199.joint199_iff は比較経路の自己同型群の共同核に関する命題。ここでの SU(2) 作用との対応や定量的下界を与える仮定がない。別リポジトリからの Lean import は行わず、降下条件のみ紙上で利用した。

## 一次元混合、幅、スペクトル

BFRの整数両側和と BFS_scale から a Σ exp(−ma|j|)≤a+2/m（line）。直線座標が単射なら行ごとに平行移動して BKE_mix を適用できる（row）。近傍誤差の行和 D、遠方係数 C に対して (D+C(1+2/(ma)))Σqᵢ² が上界。対角を近傍だけで処理し零点を除けば紙上で遠方項は 2C/(ma) まで下げられる。qᵢ=1/N なら (D+C)/N+2C/(maN)≤1/2 が十分。N が 1/a のオーダーというだけでは定数を満たさない。対象は変換後の残差であり、元の観測に一様可和性を課すと BKH_obstruction に抵触する。

幅について、σ≤Kρ と両符号での生の変位の下界 bρ（残差補正込み）から d=b/(3K)>0 が選べる（width）。BKH_push と BKH_survival によって規格化相関和の平均は d² exp(−L)/(2J) 以上。joint は BKH_two、sum、joint を合成して v≤d² exp(−L)/J のもと有限帯 W≥v/8 と質量の上下界を出す。稠密試験での一様強圧性、スペクトル尾部、グラム同定、時間幅は別入力である。

実調整列で b/K の正下界、残差予算、点別費用と重複度の一様上界、真空直交空間全体の強圧性は未証明。一般軸の対平均と配置依存対合を同じ変換としては扱っていない。連続極限の存在・非自明性・正の物理質量ギャップの同時実証は未完了。

## 次の障害の紙上証明　凍結変数への移送

間隔2の各対象面から方向1の基点辺だけを動かす。残りの辺が生成する情報を B とする。どの作用面も動かす辺を二つ含まないので、有限ブロックの Wilson 条件付き密度は B の下で一辺ごとの積になる。各 Xᵢ は B と担当辺だけに依存する。共通分散 σ²>0 とすれば、M=E[F|B] について

E[(F−M)²] = Σ E Var(Xᵢ|B)/(N²σ²) ≤ 1/N。

これは β に依存しない。任意の方法で各符号のゲート質量 p を得たとき、P(±M>d/2)≥p−4/(Nd²)。実際、±F>d かつ ±M≤d/2 は |F−M|>d/2 に含まれる。さらに E[M²]≥d²p−1/N。従って可動辺を小回転や対合で動かすだけの議論でも、成功した場合には凍結側の条件付き平均に巨視的な二事象が残る。この結論は変換が存在しないという主張ではない。これを証明の仮定に戻すと目的の分散下界をほぼ仮定してしまう。

次の独立な検査対象は条件付き平均の局所式。外側で決まる六つのステープルを四元数ベクトルで和 S とし、対象面の単位ベクトルを v とする。右辺は χ(y g)=⟨y,v⟩ の向きで揃える。Z(t)=∫exp(t y₀)dHaar(y) とおけば、回転対称性と微分で E[Xᵢ|B]=(Z′/Z)(β|S|)⟨S/|S|,v⟩（S=0 では 0）。外側の摂動でこの局所式の符号付き利得を測る必要がある。ここでは全格子条件付き積分とこの式の Lean 化は未実施。

## 認証と参照先

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8726) ｜ [Sandbox・独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52638838470) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52640481126) ｜ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52641397891)

- [p4Q2PZ37BKI_drift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L180)
- [p4Q2PZ37BKI_center](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L197)
- [p4Q2PZ37BKI_support](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L214)
- [p4Q2PZ37BKI_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L220)
- [p4Q2PZ37BKI_entropy](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L244)
- [p4Q2PZ37BKI_axis](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L266)
- [p4Q2PZ37BKI_rotation](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L276)
- [p4Q2PZ37BKI_reflect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L289)
- [p4Q2PZ37BKI_block](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L301)
- [p4Q2PZ37BKI_line](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L323)
- [p4Q2PZ37BKI_row](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L347)
- [p4Q2PZ37BKI_overlap](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L367)
- [p4Q2PZ37BKI_width](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L383)
- [p4Q2PZ37BKI_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e7c83ff1bfd9ee85b6833b030852e12bc5d75052/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI.lean#L403)
