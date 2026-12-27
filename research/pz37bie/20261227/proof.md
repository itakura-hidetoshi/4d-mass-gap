# PZ37BIE　実交換射影と有限残差、移動支持、純流束

親は BID R5 #8512、c37600f41cd9d441f68295c6a04900565be5879f。宣言の接頭辞は p4Q2PZ37BIE_。

[正式PR #8516](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8516) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/110f6b3a402b0d347fd4fe2f008110bb8fb2cd3b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralHilbertResidualAdaptiveFluxV1_PZ37BIE.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52047077398) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52048255894) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52049179459)

BIE R3 20定理追加、親記録749から769。検証版 442861dd66e6c535b279c73fa7639ef92eaa9c1c、正式PR先端 0e4a7d41cd66ddf468f3c38f95e9174a674ab4c6、正本 110f6b3a402b0d347fd4fe2f008110bb8fb2cd3b、Lean blob 624e6fd4b03840acf0efcc21f17a118e3dea4444。受領書 17951775342、runner 1000467754 と 1000467753。公理は各定理とも Classical.choice, Quot.sound, propext。

R1 #8513 は検査スクリプト内の系列名置換が親のログ照合文字列にも作用し Lean 実行前に停止。R2 #8514 で元の照合文字列を復元し同じ Lean ソースを検査。純流束の零項の書換えと絶対値直後の乗算記号の空白2か所で失敗。R3 #8515 は循環項だけを消去し、near と spatial の宣言文で絶対値と積の間に空白を追加。他18宣言文は同一。既存の比較規則を保ち、過去両版の両系統の証拠を照合し訂正後の初回認証 BIER1A1 とした。20件同文の修復とは区別する。

## 実交換の全 L² への持ち上げ

real は同一 DLR 確率測度 μ について、有限支持 D の GoodV 対合 T に対して実線形写像 P を構成する。代表元は

    P f(U) = (f(U) + ρ(U) f(TU)) / (1 + ρ(U)).

ρ は同じ D での Wilson 重み比。BHE_map による準不変性で零集合の引戻しを処理し、BHE_invariant で二乗可積分性、BHE_pair と BHE_change で ⟪f−Pf,Pg⟫=0 を得る。自己共役性、線形性、冪等性、固定元と T による μ ほとんど至る所での不変性の同値を証明する。Haar 保存と Gibbs 保存は異なる。旧腕交換の BHU_Hilbert と同じ平均を六時間辺に強制する必要はない。

approx, family の結論は、可算な実交換族の全共通不変元に直交する任意の x と ε>0 に対する有限集合 S と実係数 w の存在である。

    ‖x − Σ_{(i,g)∈S} w(i,g)(g−P_i g)‖ < ε.

残差の線形包の直交補に属する y は、任意の g に対して ⟪g−P_i g,y⟫=0 を満たす。自己共役性から P_i y=y。二重直交補が閉包と一致することを使い、近似元を有限台係数で取り出す。S は x, ε に依存し、個数・位置・係数の一様な上界を含まない。

## 空間辺と共通核

spacetime は時間辺を単位元に置換する写像 HideE の引戻し σ 代数 m を構成する。kernel は Q=condExpL2(m) の核にある x が、BIC_classify の全平行移動で不変な連続代表を持つ g で ‖x−g‖≤‖x‖/2 と近似できれば x=0 を示す。実際 f=f∘HideE となるため g は m 可測であり、x と直交する。特にそのような連続代表を持つ x 自身には g=x が使える。一般の L² 共通固定元に対してこの近似を示す課題が残る。全 L² での連続関数の稠密性だけでは不変性を伴う近似にならない。

finite は β≥1 の DLR 測度と任意の有限支持族に対する障害である。全支持外の時間辺 e を選び f=χ(U_e) とする。どの交換も f を固定し、任意の連続な空間辺関数 g について

    1 ≤ 194 exp(24) β² E[(f−g)²].

一辺更新で g は変化しないから、BIB_kernel の切片に −g(U) を用い、BGL_kernel と BBZ_integrate によって同じ μ に戻す。この有限族の例から無限の全平行移動族の不可能性は導かない。

## 定量的な角度と散逸

frame は固定された有限 S に対し、Q の核の各 x が Σ(g_i−P_i g_i) で誤差半分以内に近似でき、Σ‖g_i‖²≤C‖x‖² の場合、BID_floor を 2g_i で適用し

    ‖f−Qf‖² ≤ 4C Σ ‖f−P_i f‖²

を得る。angle は最大残差を取る i を選び、q が各 P_i の固定元でこの評価が f,q に成立するとき、BHY_angle により ‖P_i f−q‖²≤(1−1/(4C|S|))‖f−q‖² を与える。有限族での全空間に対する一様被覆を保証しない。近似コストと族の大きさの双方が効く。

## 更新後の選択

detect は連続な観測量に空間辺を保ったままの値の差があれば、BHZ_action と BIC_classify を用いて平行移動した対蹠交換による差を検出する配置の存在を示す。存在だけから二乗平均の一様な比は得られない。

max, choose, cont, area は有限候補の真の射影残差 Y_i=h−P_i h に対し、連続な X(U)=max_i Y_i(U)² と達成候補を与える。配置ごとの最大候補をそのまま Gibbs 更新には使わない。E X≤|S| max_i E Y_i² で積分後の単一候補に移す。area は E e²≤E h²/2 と各配置での検出条件から必要な面積下界を得るための十分条件。

adapt は各段の観測量に応じた有限候補、遠方 g の固定、E X≥|S|r E h²、最大選択後の許容条件 W の継続を仮定する。更新列を先に与える必要がなく、相関保存と exp(−rk) の二乗平均減衰を得る。restart は平行移動不変な β≥1 の DLR で BID_uniform により選んだ初回 T の後、この構成を k 回適用する。最終上界は exp(−rk)(1−δ) E DD²。初回 T も g を固定する必要がある。repeat は同じ T を再利用すると PE が冪等で、正の割合での再散逸には初回出力の二乗平均が零でなければならないことを証明する。初回 DD の奇性は後段に仮定しない。

## 非零流束と遠方混合

flux は任意の純流束ゼロの比較重み v を用い

    Σ_z |Flux(w,z)| ≤ 2 Σ_l |w_l−v_l|

を証明する。自己ループや重複を許す。near は実時間面を用いた表示の各項 y_l に対し

    |y_l−SideI_l(w_l)| + 2 |w_l−v_l| 256 M/β² ≤ A u_l,   Σ u_l ≤ 1

なら |Σ y_l|≤A とする。M は BID_moment の共通定数 4 CN。見積もりの中心は循環部分を除いた差であり、w 全体の大きさではない。

far, spatial は遠方における r=12ma の adapt と Cauchy–Schwarz を組み合わせ、BHI_far、BGF_tail、BHD_row に渡す。近傍は A=a C DecayX として near を使う。BID_spatial にあった全方向の面平均の等値を除去した。平行移動不変性から回転不変性を推論していない。残る仮定には実列での近傍表示・項別費用と、遠方の初期二乗平均・距離・再生成・散逸条件がある。これらの下で最終的に RowX≤a C(A₀+2/(m/2))³、RowX→0。実調整 Wilson 列に対する無条件の O(a) には達していない。

BHY_fixed, BHY_spatial、BGJ、低次奇数項、BGU_tuned、BHD_obstruction の制約を維持する。CE の J と PE 残差、交換反復数と熱浴・空間・物理時間を区別する。各格子の OS 完備化・二格子転送・複素 Hamiltonian・スペクトル測度族に変更なし。固定強結合から調整列への外挿、連続極限の構成、物理質量ギャップの主張は行わない。

bie.py は四点の有理重み付き射影と有限残差の625例、流束4096例を検算する。最初の探索範囲に基準自己ループ重み7がなく等号検査が失敗したため、範囲を保ったまま単辺摂動の独立例を追加し係数2の等号を確認した。Wilson 測度の数値実験ではない。
