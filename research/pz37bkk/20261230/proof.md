# PZ37BKK　巨視的成分の必要条件と連結帯の評価

## 1　固定した対象

BKJ R2 を親とする。zᵢ=2i e₃、pᵢ は zᵢ を基点とする (1,2) 面。方向1の基点辺を lᵢ とする。Xᵢ は一面の平均と標準偏差で規格化したトレース、F=Σ Xᵢ/N、EF=0、‖Xᵢ‖₂≤1、N>0。μ は使用する有限ブロックの Wilson 更新に不変な確率測度とする。D 内の Haar 保存対合を T、Wilson 密度比を R、0<R≤K、g=E[F∘T] とする。検討するのは BKJ の一対合による十分条件 4dK≤g。種集合上だけに費用上界を課す別方式や実相関の消失には直結しない。

## 2　巨視的成分

D 内で作用面を共有する二辺を隣接させる。ClosedK D C は C に接する作用面の D 内の辺がすべて C に属すること。任意の連結成分はこの条件を満たす。実際に同一面上なら一歩で到達する。Lean では互いに交わらないこのような閉ブロックの族を扱う。連結成分を列挙するアルゴリズムは使わない。

touch と cluster はブロックに触れる規格化観測の部分和 X_C が C と D 外だけに依存し、その L² ノルムが枚数 n_C 以下となることを示す。同一面は二成分に触れない。frozen は Wilson 更新 M_C=CK X_C の分子・分母をパッチで比較し、D 外が同じなら値が等しいことを示す。orth は BJA_refresh による直交性。components は異なる成分の残差の直交性と各成分のピタゴラス等式を合成し

    ‖Σ_C (X_C−M_C)‖² ≤ Σ_C n_C²

を得る。N² で割れば規格化された評価となる。

BHD_first から ER=1。price は R²≤KR により ‖R−1‖²≤K−1、drift は BGX_change と Cauchy–Schwarz により任意の連続観測 X について

    |E[X∘T]−EX|² ≤ ‖X‖²(K−1)

を示す。residual で変換不変な項を除く。D 外だけの対象面は利得に寄与しない。macro は変換前後の部分和の差が 4dKN 以上なら

    (4dKN)² ≤ (K−1)Σ_C n_C² ≤ (K²/4) N max_C n_C
    ∃ C, n_C ≥ 64d²N

を導く。定理の入力は部分和のノルム上限・総数上限・利得・幾何条件。各面の帰属は実際に触れる成分に取る。閉ブロックを複数まとめてから適用すると弱くなるため、必要性を読むときは最小の連結成分ごとに適用する。

## 3　帯の構成

BeltK N は高さ 0,…,2N−1 の方向1の辺を並べた有限集合。step は連続する二辺が (1,3) 面の第0辺と第2辺であることを示す。belt は相異なる辺を 2N 本数え、全対象面との接触、始点からの反射推移閉包による到達を証明する。N=0 では到達主張は空虚、評価には N>0 が必要。BKJ_block をこの集合に適用すれば、外側だけで決まる連続な中心からパッチ上の積 Haar 保存対合を得る。

## 4　SU(2) の一枝での一次項消失

square は 2×2 行列の Cayley–Hamilton 恒等式から χ(yx²)+χ(y)=2χ(x)χ(yx) を計算する。perp は BHA_frame と BHA_blend により任意の z について χ(w)=χ(zw)=0 となる軸を選ぶ。BHA_axis により六つのステープルのポテンシャル P(y)=Σχ(yvⱼ) は rχ(yu) と書ける。exact は中心 u⁻¹ の反射が Haar と P を両方保存することを示す。null は有限ブロックの作用を保存する変換では任意の連続観測の平均利得が零になることを示す。

tilt では z=(yu)⁻¹ とし、上の w と BKI_axis から c²+s²=1、χ(qt)=cχ(t)+sχ(tw) を満たす q を得る。中心 q u⁻¹ の反射 T は固定したパラメータで全空間の Haar 保存対合であり、指定点 y では

    P(y)−P(Ty)=2s²P(y).

従って作用差の絶対値は 12s² 以下。正負平均を取らず一次項が消える。軸は基準点 y に依存する。量化は各基準点に対する固定対合の存在で、入力ごとに軸を選び直した写像全体の Haar 保存は含まない。複数辺の同時更新では共有面の交差項も別途必要である。

固定軸を全入力に使った場合の反例（紙上）。r>0 で、同じ w に対し y*=w u⁻¹ を代入する。P(y*)=0、z*=(y*u)⁻¹=w⁻¹、χ(qz*)=s なので square から P(Ty*)=2rcs。符号を逆にしたいときは中心元 −1 を y* に掛ける。従って最悪作用差は少なくとも 2r|cs|。c→1 で同じ固定軸のまま全入力の一様二次費用を主張することはできない。同じ点 y* が基準点の直交条件を満たす必要はなく、tilt と整合する。

## 5　六ステープルとエネルギー・エントロピー競合

BKJ_six の一辺応答から M=Σ CJ Xᵢ/N を作る。response は BKJ_wilson と drift から、h=E[M∘T]−EM に対して

    |g−h|² ≤ (K−1)/N

を証明する。pair は P=(1−R)(M∘T−M) と置くと EP=2h が成り立つことを示す。作用差と応答差の符号を同時に調べられる。

entropy は正の確率重み wᵢ、費用 kᵢ、連続な局所寄与 Hᵢ と損失 B に対して
Σwᵢ(kᵢ+log wᵢ)≤L、EHᵢ≥exp(−kᵢ)、ΣHᵢ≤JP+B、EB≤bad を入力に BKA_entropy を再利用して exp(−L)≤2Jh+bad を得る。gain は J>0、err≥√((K−1)/N) のとき

    g/K ≥ (exp(−L)−bad)/(2JK) − err/K

に相当する閾値判定を与える。幅 d の十分条件は exp(−L)≥2J(4dK+err)+bad。これらは実測した g や F の分散を代入せずに検査できる。実際の変換に対する局所寄与を作り、負寄与を積分して初めて独立な導出になる。Hᵢ や B に結論を埋め込む構成は循環となる。joint は帯上の対合について BKJ_joint を再利用し、Gram 同定ほかの条件下で相関平均 v/2、有限帯 v/8、質量上下界を与える。0<v≤16d²。稠密試験の一様強圧性と尾部評価は仮定のままである。

## 6　追加の障害　幅1の帯はいつ不足するか（紙上証明、Lean未認証）

この節は上記の Lean 宣言と区別する。D=BeltK N とし、D 外の全辺を固定する。D 内の二辺を含む作用面は隣接高さ間の (1,3) 面一枚に限る。それ以外は一辺項または定数。従って有限条件付き分布は 2N サイトの非一様な一次元 Markov 鎖となる。対象 Xᵢ はサイト 2i のみの関数。隣接サイトを結ぶ因子は exp(βχ) で exp(−|β|) 以上 exp(|β|) 以下。片側を積分した前向き遷移では、共通の正測度にこの因子を掛けて正規化する。逆向きでも同様である。

異なる出発点に対する遷移確率の密度比 r は上限 M と下限 m の比が M/m≤exp(4|β|)。正規化定数はこの比から消える。Er=1、m≤1≤M より TV=E[(r−1)₊]≤(M−1)(1−m)/(M−m)。これは凸関数の割線評価で、M=m の場合は TV=0。M/m=t と固定すると最大値は m=1/√t のとき (√t−1)/(√t+1)。従って前後の遷移とも振幅を q=tanh|β| 倍以下に縮める。

条件付きの二つの隣接周辺分布の間で、前向き条件付き期待値を A、逆向きを A* とする。平均零の有界関数 f と S=A*A に対し osc(Sⁿf)≤q^(2n)osc(f)。Sⁿf も平均零なので L² ノルムはこの振幅以下。‖Sᵏf‖²≤‖f‖‖S²ᵏf‖ を繰り返すと、‖Sf‖≤‖f‖^(1−1/2^r) ‖S^(2^r)f‖^(1/2^r)。極限で ‖Sf‖≤q²‖f‖、従って ‖Af‖≤q‖f‖。q=0 は遷移が出発点に依存しない場合で直接従う。

条件付き標準偏差を sᵢ とすると、共分散の絶対値は q^(2|i−j|) sᵢ sⱼ 以下。2sᵢsⱼ≤sᵢ²+sⱼ²、各 E sᵢ²≤1、幾何級数の両側和から

    E Var(F | D外) ≤ (1+q²)/((1−q²)N) = cosh(2|β|)/N.

D 外の条件付き平均は T で不変である。従って Cauchy–Schwarz により

    |g|/K ≤ √(K−1)/K · √(cosh(2|β|)/N)
           ≤ (1/2)√(cosh(2|β|)/N).

固定の d>0 を得るためには cosh(2|β|)≥64d²N が必要。より直接には |β|≥(log N+log(64d²))/2 が必要。β=0 の積 Haar では R=1 で g=0。固定強結合および cosh(2|β|)=o(N) の列で、この幅1の帯と全域上限 K による一対合方式は一様な正下界を出せない。実調整列がこの範囲にあるとは仮定しない。帯外に由来する実相関の消失も意味しない。

## 7　残る作業

幅1の鎖の条件付き分解と収縮評価の Lean 化、断面を広げたときの切断をまたぐ相互作用数の評価、同一の帯写像での点別作用費用・積 Haar 保存・非零利得の共存、六ステープルの正負寄与の独立評価が必要。連続極限、非自明性、正の物理質量ギャップの同時証明は未完了。

## 認証と参照先

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8732) ｜ [Sandbox・独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52650879740) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52652462170) ｜ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52653326487)

- [p4Q2PZ37BKK_step](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L224)
- [p4Q2PZ37BKK_belt](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L236)
- [p4Q2PZ37BKK_touch](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L253)
- [p4Q2PZ37BKK_cluster](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L262)
- [p4Q2PZ37BKK_frozen](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L275)
- [p4Q2PZ37BKK_orth](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L300)
- [p4Q2PZ37BKK_components](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L308)
- [p4Q2PZ37BKK_price](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L335)
- [p4Q2PZ37BKK_drift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L352)
- [p4Q2PZ37BKK_residual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L371)
- [p4Q2PZ37BKK_macro](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L384)
- [p4Q2PZ37BKK_square](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L426)
- [p4Q2PZ37BKK_perp](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L445)
- [p4Q2PZ37BKK_exact](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L466)
- [p4Q2PZ37BKK_tilt](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L473)
- [p4Q2PZ37BKK_null](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L497)
- [p4Q2PZ37BKK_pair](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L507)
- [p4Q2PZ37BKK_response](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L531)
- [p4Q2PZ37BKK_entropy](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L557)
- [p4Q2PZ37BKK_gain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L575)
- [p4Q2PZ37BKK_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/69d739d7a3372b375e237d7418c0d10e3050a1f4/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK.lean#L585)
