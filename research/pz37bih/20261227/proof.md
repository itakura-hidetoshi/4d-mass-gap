# PZ37BIH　有限射影語と移動支持の評価

BIG R2（#8522）の16定理に続く10定理の拡張。対象の格子と測度を途中で変更しない。BIA〜BIG の121宣言は正本の文と継承資料の空白を正規化して照合。直接の利用は BIF_loss、BIE_family、BIG_kernel、BIG_window、BIG_budget、BIG_spatial。後者は BIG_move と近傍評価を通じて遠方混合と接続する。

## 1・2　単一語で達成できること

BIH_small は実内積空間で自己共役かつ冪等な可算射影族を扱う。正の ε に対し、全ての i で ‖W x − Pᵢ W x‖ < ε となる単一の有限語 W が存在する。各段で残差が ε 以上の i があれば左から Pᵢ を追加する。BIF_loss で二乗ノルムが少なくとも ε² 減る。これが ‖x‖²/ε² を超える回数続くことはできない。存在証明であり、無限族を有限時間に探索する実行手続きは未構成。

BIH_half は半径 ‖x‖/2 の目標を外れる全到達点で、ある射影の残差が同じ正の下限を持つ場合に半減語を与える。下限は初期 x に依存できる。BIH_actual は同一 μ の DLR と GoodV 対合族から BIE_family の L² 射影を取り、局所試験ごとのこの検出条件から BIG_kernel に接続する。全平行移動族での検出条件そのものは未証明。点ごとの連続関数の分類を a.e. の不変性へ無条件に移さない。

二直線 span(1,0), span(h,1) に対する (1,0) の最大残差は 1/√(1+h²) だが、共通固定空間への距離は1。族を動かした例であり、特定の Wilson 族への反例ではない。

## 3　正規化と高次成分

BIH_modes は uₙ ≠ 0 の列に対し、窓近似 w と共通有限次元空間内の y による二誤差が各 ε‖uₙ‖ 以下なら、正規化後の閉包がコンパクトであることを示す。三角不等式、スカラー倍、BIG_window を用いる。零点は範囲外。実際の SU(2) Peter–Weyl 切断係数と窓外誤差の一様評価は未導出。有限辺だけでは有限次元にならない。

## 4・5　移動と予算

BIH_floor と BIH_drift は QP=Q のときの固定成分 Qx から R(Px) への変化を (R−Q)Px で追う。Q,R はここでは一般の線形写像。実際の支持変更でこの差を小さく保つ証明は別途必要。遠方 g を全段で固定したとき共通成分を捨てると非零相関が失われうる。初回 DD の奇性を反復に使わず、BIE_finite と BIE_repeat を維持する。

BIH_reserve は V₀=B, Vⱼ₊₁=rⱼ+Vⱼ−α の列を構成し、終端の非負性と累積予算の同値を与える。BIH_store は一段不等式と V₀≤Vₖ から BIG_budget で累積率を得る。途中の負値排除、実観測からの率の生成、終端保証は未証明。

## 6・7　六方向と空間混合

BIH_skew では各面の集約行列と任意の対称比較行列 M の両向き誤差の和で絶対非対称費用を抑える。逆辺、回転不変性は不要。符号付き集約後に評価する。BIH_spatial はこれと BIH_store を BIG_spatial に渡し、近傍のブロック表現誤差、対称比較費用、遠方の許容更新、距離、孤立性、初期二乗平均等の仮定下で RowX ≤ a C (A+4/m)³ とゼロ収束を与える。対称比較行列の存在だけで費用が小さくなるとは限らない。エネルギー抑制と経路エントロピーの競合評価は実調整列で必要。

BHY_fixed・spatial、BGJ_obstruction、BGU_tuned、BHD_obstruction および低次奇数項の障害を維持。一次・指数・二乗モーメント、絶対値と平均の順序、CE の J と PE 残差を区別。反復段数、熱浴時間、空間距離、Euclidean 時間、物理実時間の同一視なし。固定強結合の結果から調整列の一様性を推論しない。Gibbs 測度、OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族の変更なし。無条件の調整列 O(a)、連続極限、非自明性と正の物理質量ギャップの同時実証は未完。

有限検算は bih.py に分離。射影648例、計13420更新、最大90更新、予算2187例、成分別比較15625例。Lean の対象範囲を拡張しない。

## 認証履歴

[正式統合 #8527](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8527) ｜ [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/4283f654fe22ff309c76656e67199374fe2e8741/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSimultaneousResidualMovingFloorV1_PZ37BIH.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52063024163) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52064217675) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52065029591)

R1 の局所インスタンス名重複と和の書換えを R2 で修正。R2 の両系統は成功したが #8525 で静的検査の30行制限に抵触。R3 で改行5箇所を詰め、全10定理を同じ仮定・結論で再認証。追加は801→811件の一度のみ。R3 の Sandbox に観測ログが1件多い。両アーカイブの全メンバーをそれぞれのダイジェストと照合し、ソースと公理集合の一致を確認した。公理は全10件で Classical.choice、Quot.sound、propext。Governance は12照合項目。旧PRは履歴を残してクローズ。
