# PZ37BIC　実DD下界、時間辺の輸送と非零流束

親は BIB R2 #8502、ff2440d6b06f5f85a55348f95d46af77b86b226c。宣言接頭辞 p4Q2PZ37BIC_。

[正式PR #8506](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8506) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e8425e1ab61d152a22000ae6f107f0497d6b29e3/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDDSpatialTransportFluxV1_PZ37BIC.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52030233187) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52031576316) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52032541997)

20定理を追加し、親の記録709から729へ。R1 #8503 の二系統の診断は同一。有限和の作用域、積分表示、辺と整数の型変換、絶対値の字句等を修復。L2 では局所の可測空間が既定のインスタンスを隠したため、部分σ代数と包含条件を Set.Iic で束ねた。R2 #8504 の両 Lean 検査は成功したが、宣言文が同一のものは19件であり、20件すべての同一性を要求する比較ジョブが失敗した。R3 #8505 は訂正した宣言群の初回認証 BICR1A1。R2 と同一の Lean blob acdc67ef3080d24c6a216629b7979a3024a907cd であり、過去二回分の両系統の証拠を照合した。比較規則の変更なし。受領書 17944975461、runner 1000467471 と 1000467472。20定理すべての公理は Classical.choice, Quot.sound, propext。

## 1　周期辺と星

edges は L>0 の全周期辺から Q=[0,L−1]⁴ の整数始点を持つ正辺の部分型への同値 E を構成する。interior では正の二方向に一歩進んでも Q に留まるとき、順序付き四辺が内部に属し、任意の外部配置・内部場に対して Wilson 作用が周期場と一致する。stars が L=2n, n≥2 の StarZ に具体化し、translate が平行移動した標準六面との一致を示す。これで BIB_box に必要な E と内部比較の局所部分を得る。境界 F,H と内部添字集合の一括構成、BIB_box 全引数の充足は未形式化。

## 2　実DDと条件付き二乗平均

root, labels, affine, kernel, mass を順に使う。S=SumL、v は六つの Staple。根辺を介して 0≤En(v_j,v_l)≤4S。空間辺ラベルは六時間辺の変更で不変なので、i≠j、時間辺 MidZ i の値を y としたとき DD=aχ(yg)+d となる。BHA_fold を使い、残り四添字の和 d=Σ(En(v_j,v_l)−1)≤16S−4 を得る。(d+4)²≥0 より d²≥16−128S。BIB の任意切片の下界を一辺核に適用し、選んだ係数を消去してから DLR を使う。中心化した分散と切片を含む二乗平均を区別する。

β≥1、E exp(βS/2)≤M、β≥32M なら E S≤2M/β≤1/16。mass の結論は

    β² E DD² ≥ 2/(15 exp(24)).

この結論は β に関する十分条件を伴う。DD の符号付き平均を下から評価するものではない。

## 3　局所散逸の量化

max, uniform は全36面の実最大値を構成する。根の指数モーメントおよび各入射面の E exp(βW_p/2) が同じ M 以下なら、全 β≥1、i≠j に対し、六時間辺交換で E (PE DD)²≤(1−δ)E DD²。使える定数は

    u=64M+4·16384·36M·15 exp(24), C=exp(270u),
    δ=(1−((C−1)/(1+C))²)/2 > 0.

β≥32M では mass と BIB_local の二乗重み付き裾評価、β<32M では βW≤2β≤u と BIB_ratio を使う。初回 DD の奇性だけを用いる。

手証明での接続は [BIB 第1節](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/32af906511f67ed028b153fd9424de44438c6950/research/pz37bib/20261227/proof.md) の境界分割と周期箱比較を使う。平行移動不変な無限体積 DLR では β ごとに十分大きい箱を選び M=4 CN を共通に取る。入射各面は時間辺を含み標準根の時間面の平行移動である。非負性から単面の指数は移動した根和の指数以下。従ってこの手証明を合わせると同じ δ が使える。Lean の uniform には指数モーメント入力が残る。一般 DLR への拡張や一次モーメントからの指数評価を主張しない。

## 4　差異の輸送と連続関数

flip は GenS (0,false) (0,true) の作用を実現する GoodV について、単独の時間辺差が対蹠辺以外に現れないことを示す。escape では中心を動かし、差が生じ得る位置の第1空間座標を任意に大きくできる。classify はこの一種類の作用の全平行移動に関する不変性と、空間辺が等しい二配置での値の一致が、連続実関数で同値であることを示す。BHZ_action が作用を与える。一方の配置列の収束部分列を取り、他方も各座標で最終的に一致する。連続性と有限変更の有向極限で全時間辺へ拡張する。有限支持族だけに対する主張ではない。

## 5　L²

L2 は m 可測部分空間を点ごとに固定する可算線形作用素族 P について、共通固定空間が condExpL2 の固定空間と一致する必要十分条件を与える。条件は共通固定空間と条件付き期待値の核との交わりが零であること。固定元からその条件付き期待値を引く。空間辺の生成する m への適用では実射影族の固定条件とこの核の自明性を確認する必要がある。連続共通固定元の分類だけでは L² 固定元の連続不変近似は得られない。BHU_Hilbert の全 L² と連続関数の反復を区別する。

## 6　更新後の候補

regenerate は段 j と更新後の h から有限非空の候補を取り直す。遠方 g の保存、平均スコア ≥4r E h²、最大元による更新後の W(j+1) を入力とする。各段で最大を選び相関保存と E h_k²≤exp(−rk)E h₀² を得る。正の散逸には r>0 が必要。交換回数 k を熱浴時間や物理時間と同一視しない。W の実現と平均下界は未解決。BIB_floor による下限と両立する必要がある。

## 7　流束と空間混合

DD, cost, flux は |DD|≤16S と二つの指数モーメントから |E[W_p DD]|≤256M/β² を得る。BlockI は節点の純流束絶対値の総和にこの費用を掛けて評価できる。個々の流束が β⁻² になるとは仮定しない。spatial は近傍でブロック表示の誤差とこの総費用の和が a C DecayX 以下、遠方で最大選択列と平均下界、距離・支持・初期二乗平均等の条件の下、BIA_spatial により最終的に RowX≤a C(A+2/(m/2))³ と零収束を得る。β⁻² 単独から O(a) は従わない。例えば β=log(1/a) では 1/(aβ²) は発散する。実調整 Wilson 列の近傍流束と遠方 Yoshida 型評価の一様化は未完了。

BHY_fixed, BHY_spatial, BGJ の整列反例、低次奇数項、BGU_tuned, BHD_obstruction の制約を保持する。各段は同じ μ を使用する。CE の J と PE の残差、腕交換と六時間辺交換を区別する。OS 完備化・転送作用素・複素 Hamiltonian・スペクトル測度族を変更しない。固定強結合の結論を調整列へ移していない。物理質量ギャップや連続極限の構成を主張しない。

bic.py は有理四元数840例、周期星、移動、非零流束の有限検算。認証の範囲は record.json と Lean 宣言による。
