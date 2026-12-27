# PZ37BII　有限検出・平行移動不変元・正味流束

BIH R3 #8527 の811件に16定理を追加。BII での一般 Hilbert 空間の補題、μ ごとの L² の主張、連続実関数の反復と格子列の主張を分ける。

## 局所残差と共通不変核

BII_detect は自己共役かつ冪等な可算射影族 P と、共通固定点を含まないコンパクト集合 K に対し、有限個の射影と共通下限 ε>0 を構成する。BIF_loss から各射影の連続性を得る。各点で正になる残差を選び、その半分を超える開集合で被覆して有限部分被覆を取る。空集合も扱う。

BII_half は初期ベクトル x の全有限語を収めるコンパクト K を用い、K 中の固定元が目標集合 Y に入るとき、距離 ‖x‖/2 まで入る単一語を得る。全目標からの距離が半径以上の閉部分に BII_detect を適用して BIH_half の検出仮定を導出する。零元は空語で処理する。有限検出集合は観測量依存であり、全 L² の共通有限支持条件ではない。

BII_lift は BHE_map の密度表示から交換による零集合の逆像の零性を得る。連続代表があれば a.e. 不変性をその代表へ移し、全測度の閉集合が全空間という条件で各点不変性を得る。BII_space は六辺交換の全平行移動の被覆条件と BIC_classify で空間辺に関する可測性を導く。回転不変性は使わない。

BII_kernel は BIE_family の同一 DLR 測度上の射影と BIG_kernel にこれらを適用する。全測度の閉集合条件、指定交換の平行移動被覆、各局所試験の語軌道を含むコンパクト集合とその中の共通固定元の連続代表が必要。実族におけるこれらの全条件の同時導出は未完。BII_trap は逆に、非零核元 x があると単一の局所試験 f に対し、全残差を任意に小さくしても空間可測元との距離が ‖x‖/2 を超える有限語が常にあることを BIG_obstruction と BIH_small で示す。

## 高次成分

BII_tail は非負の次数別二乗量 eₗ について、高次の重みが N+1 以上かつ重み付き有限部分和が M 以下なら、収束する裾和 R に対し (N+1)R ≤ M を与える。BII_modes は窓近似誤差を相対精度で制御し、各窓で (N+1)‖wₙ−y‖² ≤ M‖uₙ‖² を共通有限次元空間で満たす場合に、N>M/ε² を選び BIH_modes で正規化列の相対コンパクト性を得る。M は窓に依存できる。実際の SU(2) Peter–Weyl 係数、Parseval 同定、DLR 重み下での次数モーメントの一様性は未証明。

## 移動と二段散逸

BII_moving・loss は QP=Q、‖Qx‖≤c‖x‖、‖(R−Q)Px‖≤d‖x‖、c+d≤1 のもとで、二つの残差二乗和を (1−c−d)²‖x‖²/2 で下から抑える。R を次の射影とした場合に更新残差になる。R が固定成分への射影の場合には別途、実際の更新での実現が必要。遠方 g を固定する共通成分の消失を仮定しない。

BII_balance・pairs は一段目の二乗平均が正で二段目の率が非負のときの重みの比較と、互いに重ならない二段ごとの下限から偶数長の累積下限への移送を与える。BII_spatial は各対の率の和が 24ma 以上という入力を使う。一方の段が零でも他方から補える。更新の選択・再生と条件の自動維持は未完。初回 DD の奇性を反復に持ち越さず、BIE_repeat・finite の障害を保つ。

## Wilson 費用と Yoshida 型評価

BII_net は BHI_incidence から正味費用 D = Σ_(q,u) |Σ_v (M_q(u,v)−M_q(v,u))| を厳密に同定する。BII_cycle は BHI_cut で、方向非対称でも循環成分が発散に寄与しないことを示す。BII_near は BID_flux と BID_budget を用い、時間面、β≥1、平行移動不変 DLR、ブロック表示誤差 ≤ A/2、512(4 CN)D ≤ β²A の場合に |X| ≤ A を与える。元の辺の逆辺を要しない。
 
BII_spatial は BHD_row、BIG_move、BIE_far、BHI_far、BGF_tail に接続し、近傍の正味費用と遠方の二段予算、ブロック孤立、距離、モーメント、格子独立定数等の条件下で RowX ≤ a C (A+4/m)³ とゼロ収束を得る。実調整列でのブロック表示、エネルギー抑制対経路エントロピー、遠方更新の実証は残る。一般 DLR、固定強結合、調整列、連続極限を区別。BHY_fixed・spatial、BGJ、BGU_tuned、BHD_obstruction、奇数項の非消失は維持。一次・指数・二乗モーメント、絶対値と平均の順序、CE と PE、各時間と空間距離を区別する。OS 完備化、転送作用素、Hamiltonian とスペクトル測度族の変更なし。

有限検算 bii.py では六方向中三方向に重みを置く15625例のうち11000例で従来の成分別上界から厳密に減少。うち200例は成分別上界が正で正味費用が零。二段予算3375例、裾評価28672例も確認。実調整列のデータではない。

## 証拠と次段階

[正本 #8529](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5d54765977833dee206f457b6ecd6e605c2e8274/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCompactDetectionNetFluxV1_PZ37BII.lean) ｜ [診断 #8528](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52066968068) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52067930668) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52068827919)

初回 R1 の追加16件。修復は発生せず。独立した runner 1000468788 と 1000468789。両アーカイブはそれぞれ30ファイル。ソースと公理集合を確認し、全16件が Classical.choice、Quot.sound、propext。今回の12項目は Governance の照合件数。正式PRの検証SHAは d2744ce7c9709566972285dc59770022719981ce、テスト統合は 4f322518f4d95a6e2ffc2c85eb28e335fad63f0e。公開には検証した差分8件を再利用。

BIJ の優先課題は、有限領域 DLR 核の正密度から全支持を導くこと、六辺交換の全平行移動を列挙して GoodV と平行移動被覆を構成すること、局所軌道の固定極限を連続代表の仮定なしで分類すること。BII_trap が与える反例候補を排除するには強収束だけで十分か、別途空間可測性を導く必要があるかを検査する。次数別の重み付き和、二段損失の実更新への接続、調整列の正味費用と近傍表示誤差を同一格子で評価する。
