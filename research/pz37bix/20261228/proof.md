# PZ37BIX R1　認証と証明解説

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8581) ｜ [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e0d154524d4b0f5759597e76dfdce3f5866c4193/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralJointDetectionActiveEntropyV1_PZ37BIX.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52192417310) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52194710207)

初回認証で12定理を確認。両 runner の Lean MCP と直接 Lean で警告・エラーなし。Governance 12/12。系列累計 1,016 → 1,028。

## PZ37BIX　交換による共同識別と符号付き和

## 動機と適用範囲

KuuOS の QiC60DihedralV7_148（selectedV7148Disjoint、selectedV7148Within）での軌道別の識別、DependentOriginationEtaV187 の joint187、V154 の incidenceAllShapes を動機とした。参照した KuuOS main は 1a813cb3a696a298a53d73723d3a43f4a83f62dc。型が異なるため直接の import は行わない。Lean 上の依存元は BIW までの 4d-mass-gap と既存の mathlib。以下は p4Q2PZ37BIX_ に続く名前で示す。

## 六つの位置と交換

labels と orbit は BHZ_action の実配置上の作用を利用する。Fin 3 × Bool の位置に対する12個のラベルは置換として相異なる。各点の安定化ラベルは2個で各点間を生成子で移せる。任意のラベルは生成子二つの積で書けるため、全生成子に対する点ごとの不変性と全ラベルに対する不変性は同値。配置ごとの安定化群や、全平行移動を含む無限群の分類までは含まない。密度比が変わるため Gibbs 測度の不変性も仮定しない。

## 局所検出と降下

joint はすべての局所連続観測との内積で L² 元を一意に識別する。BIM_detect を差に適用する。これは交換残差のみでの識別とは区別する。

obstruction は非零の共通固定元 x が条件付き期待値の核にも入るなら、ある有限支持連続観測 f が、どの有限射影語を通しても可測部分空間から距離 ‖x‖/2 を超えて離れることを示す。BIG_local で x に近い f を選び、BIL_fixed で x との内積を保存する。距離の下界は同じ f で全語に通用する。

descent は BIE_family から実交換射影を取り出し、各射影が指定した可測部分空間を固定する場合に、中心化した共通固定核が零であることと各有限支持連続観測が有限語でこの部分空間に任意に接近できることの同値を示す。順方向は BIP_strong と BIC_L2、逆方向は obstruction。対象とする部分空間は非時間辺から生成される情報を想定するが、定理は一般の m で述べた。任意接近の実交換での導出は未完了。

## Haar 係数

row は BIS_same に必要な連続性を行列座標から構成し、第一行の同次単項式間の直交性を得る。BIW_unit と併用できる。全行列係数の完全性や次数間遷移は未証明。

## 射影語長と散逸率

word は初期値からの変位を二乗で評価する。直交射影 P について ‖x−Pz‖² = ‖x−Px‖² + ‖P(x−z)‖² が成立する。BIF_loss と帰納法によって、語長と各一段の残差二乗の上限 d の積が変位二乗を抑える。best は半減語の長さが M 以下なら、最大残差の二乗が ‖x‖²/(4M) 以上となることを示す（M 正）。move は各時刻の許容集合で最大残差を選ぶ。各段階の半減語の共通上限と不変部分空間があれば、支持数に依存せず二乗ノルムに exp(−na) が掛かる上界を得る。0 < a、4Ma ≤ 1。BIW の十分条件 4 |S| M² a ≤ 1 を改善した。平均更新の率にはそのまま適用できない。実格子での M の一様性は未証明。

## 相殺後のエントロピー

active は対合 σ で t を平均し、正の対和を持つ添字集合 A のみで元の総和を上から抑える。対を両側から数えるため平均の 1/2 が必要。saving は BIN_decode の六進復号が成立し、一つ以上の非正の対和があれば |A| < 6^k を示す。A が非空なら log |A| < k log 6。空なら上界は零であり log 0 は使わない。有限 k の厳密改善から漸近的な指数の改善は従わない。

spatial は |A| ≤ exp H を使い、正の対だけに N r ≥ H + δ と Wilson 積分に対する符号付き上界を要求する。BIW_gap、BIV_signed、BIU_exchange、BIU_entropy、BIL_spatial を接続。H は節点ごとに選べる。遠方混合・近方の残余予算・調整列での係数表示等を仮定した重み付き行和の一様 O(a) と零収束。ここで a は格子間隔。連続極限と非自明性・正の物理質量ギャップの同時証明は含まない。

bix.py は有限算術の検算。人工的な符号付き和は実 Wilson 係数の証拠には用いない。
