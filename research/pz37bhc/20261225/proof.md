# BHC　有限箱から局所Wilson平均へ

2026-12-25 JST ｜ [正式PR #8391](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8391) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6ae04e7295944a7048712c1560937183fb23aa57/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralBoxIncidenceLocalWilsonExchangeV5_PZ37BHC.lean) ｜ [認証記録](record.json)

Leanの15定理は wall, core, fiber, cards, total, box, ratio, mean, local, symmetry, Q, drop, gap, path, row。下記の並進のみの帰結、一般チャートへの移送、対数オーダーの定数表記は説明上の系。local は全ての面で期待値が等しいとの仮定を用いて、反証法で n>8/(w−r(β)) を選ぶ。symmetry は同じ測度を保ち面観測を移送する写像を入力とする。Q は標準根での主張。row は各格子での十分条件。

## 幾何と圧力

D は [0,n)⁴∩ℤ⁴ に始点を持つ全正方向リンク。面 (x,i<j) の四辺の始点は x, x+eᵢ, x+eⱼ, x。少なくとも一つが箱内となるのは箱内全体と座標 i または j だけが −1 の二層。全てが箱内となるのは i,j の二座標が [0,n−1) にある箱内点。従って n≥1 で |D|=4n⁴, |I|=6(n⁴+2n³), |I∖∂D|=6n²(n−1)², |∂D|=24n³−6n²。直接列挙でも n=1,…,8 を確認した。

同じ確率測度 μ が全有限領域のDLR式を満たし β≥1 とする。BHB_bulk の |I|≤6|D| による緩和を行う前の BHB_dlr を使う。K=log(2β(9β)⁴) として

    Eμ Σ_I W ≤ 8|I|/β² + 2|∂D| + |D| K/β.

並進で各方向の平均 wᵢⱼ が基点に依存しなければ左辺は (n⁴+2n³)Σ wᵢⱼ。固定βで n→∞ とすると Σ wᵢⱼ≤48/β²+4K/β。軸交換で全方向の平均が等しければ各面で

    w ≤ r(β) = 8/β² + 2K/(3β).

箱を大きくする間にμを取り替えていない。K=log 13122+5 log β より β≥e で r≤[8+2(log 13122+5)/3] log β/β。チャートを持つ任意リンクで BHA_wilson の左側から Eμ[6−rₑ]≤6r(β)。標準根の BHA_Q より Q≤128(6r(β)+(2+24e)/β)。異なる二面で r≤1 なら BGX_correct の二次補正も使える。対称性を欠く一般DLRに個別面の評価を移さない。

## 交換と重み

BGU_pairs の18/27段と BGT_geometry の72面によって、実交換支持で d=β(A(TU)−A(U)) とすると −d≤βA(U), |d|≤144β。従って max(log 27,144β)−log a=144β−log a は列の各格子で有効な十分閾値。BHC_row でこの値を選ぶと、群別重み f の振幅条件は全配置で 144β|f|≤a exp(−144β)J となる。熱浴費用の同スケール評価、残差・予算・遠方混合が別途必要。これは実際の重みがこの条件を満たすという主張を含まない。

## 追加の解析的帰結（以下は手計算）

GoodV の局所交換の密度比 R=exp(−d) は BGX_change に f=1 を代入すると Eμ R=1。B≥0, R≤exp B なら Eμ(1−R)²=EμR²−1≤exp B−1。従って終点単独の費用は ‖f‖∞²(exp B−1) 以下。始点の低作用から指数モーメントを推定する必要はない。ただしこの上界も弱結合で大きくなり得る。

別の十分条件を、実際の群別重み f に対して検査できる。D=DomV, N=|Inc D| と置き、Z(U)=exp(β(A(U)−2N)) とすれば 0<Z≤1 かつ Z(TU)R(U)=Z(U)。連続な T 不変関数 h に対し f=Zh+g と分解する。BGY_tilt で Zh の符号付き寄与は厳密に零。従って M=Eμ[fΔ]=Eμ[gΔ] であり、Cauchy–Schwarz から |M|≤√(Eμg² Q)。これは Eμ|fΔ| や Eμ(fΔ)² の消失を含意しない。例えば定数 h を選ぶ場合の最小二乗係数は Eμ[fZ]/Eμ[Z²]。この選択は同じμだけを使う。

各近傍ブロックの群別残差 g_q が √(Eμg_q² Q_q)≤a L_q exp(−mad) を満たし、ブロック残差絶対値≤a H exp(−mad), ΣL_q+H≤C なら BHB_block と BGX_pairs の後に三角不等式で近傍上界 aC exp(−mad)。遠方の単点条件と |F|≤C exp(−2mad), exp(−mad)≤a で同じ上界。実際に 0<a≤A, m>0 のとき行和は aC(A+4/m)³ 以下。三次元距離和は一次元等比級数の三乗で a(1+2/(exp(ma/2)−1))≤A+4/m を用いる。定数が列に一様な場合のみ O(a)。

BGJの反例、低次奇数項、BGU_tuned の粗い比較の障害は残る。特定の調整列での群別残差・実重み・遠方混合の一様性、連続極限、非自明性と正の物理質量ギャップの同時実証は未解決。固定強結合の推定を外挿せず、熱浴時間とOSのユークリッド時間、物理実時間を区別する。各格子のOS完備化、二格子転送作用素、複素Hamiltonian、スペクトル測度族は変更しない。
