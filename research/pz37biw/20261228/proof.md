# PZ37BIW R2　認証と証明解説

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8579) ｜ [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/9533bc38b3cd6720c52df558effb9f16418a1b90/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralDenseSectorsSignedDissipationV1_PZ37BIW.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52188571594) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52190800350)

R1 は親の局所インスタンス名との衝突で停止。R2 は名称のみ変更し、7/7 の定理文を保持。両 runner の Lean MCP と直接 Lean で警告・エラーなし。Governance 12/12。系列累計 1,009 → 1,016。

## PZ37BIW　閉不変部分空間と符号付き散逸

親は BIV R6（#8576）。以下の名前には p4Q2PZ37BIW_ を補う。量化と全仮定は冒頭の正本リンク先の Lean ソースを参照。

1. barrier　β ≠ 0 で BIV_local の六辺交換 A と配置 U を一度選ぶ。交換族に D i = SixZ, T i = A となる添字があれば BIU_barrier が適用できる。密度比を初期観測量とする費用反復について、任意の正の精度で近傍全体・全反復を一つの有限段階から上に抑える性質が破れる。すべての観測量についての否定にはならない。
2. hull　有限種 S を含む有限生成空間 span F で、各生成元の一段の像が span F に戻れば、線形性から span F 全体が不変になる。BIU_words の最小性で全語の包をそこへ埋め込む。可換性は不要。実交換に対し F を見つける問題が残る。
3. dense　稠密な線形包を作る各 z について個別の閉不変空間 E を許す。E 内の共通固定元が連続代表を持つとき、BIV_orthogonal が x と z の直交性を与える。連続線形汎関数の核に線形包とその閉包が含まれ、x 自身との内積が零になる。輸送費用の連続性を経由しない。格子の被覆、条件付き期待値が零という条件も維持する。
4. unit　第一行単項式の二乗積分に (i+j+1)!/(i!j!) の平方根の二乗を掛けた値は 1。BIV_norm を再利用した。全行列係数の直交完全系、次数遷移の証明は残る。
5. move　各時刻の非空な支持 S j で長さ N 以下の半減語が不変空間の各元に存在し、4 |S j| a N² ≤ 1、a > 0 なら、BIV_frame と BIU_greedy から二乗ノルムの指数上界 exp(−na) と累積相対散逸の下界 na（または消滅）を同じ軌道で得る。ここで a は散逸率。格子間の一様性には共通の正の率が必要。座標を一つずつ消す d 射影では、共通固定空間は零でも平均係数は 1/d。
6. gap　終点が非零なら吸収条件から途中のノルムで割れる。各段階の二乗残差が r 倍の二乗ノルム以上なら、N r ≥ k log 6 + δ から復号費用を引いた後に δ が残る。
7. spatial　対となる二係数に対して、対角積分 + c と負の交換積分 − c を別々の上界とする。加算で c が消え、BIV_signed により差は非負の二乗残差になる。gap と合わせて BIV_spatial に渡し、遠方混合、近方復号、残余予算などの仮定の下で重み付き行和の一様 O(a) と零収束を得る。ここで a は格子間隔。実 Wilson 列から上界や混合の仮定を導く作業が残る。

有限検算は biw.py。連続極限、非自明性、正の物理質量ギャップの同時実証は未完了。
