# PZ37BID　周期箱、平行移動不変 DLR の局所散逸、更新後の散逸と流束

親正本は BIC R3 #8506、e8425e1ab61d152a22000ae6f107f0497d6b29e3。宣言の接頭辞は p4Q2PZ37BID_。β はソース中で b とも表す。対象は各固定格子で同一の無限体積 Wilson 仕様と確率測度 μ。stat は全整数平行移動による μ の保存を要求する。

[正式PR #8512](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8512) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c37600f41cd9d441f68295c6a04900565be5879f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPeriodicDLRUniformDissipationV1_PZ37BID.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52040076381) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52041294721) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52042070566)

BID R5 で20定理を追加し、親の記録729から749へ。検証版 dbda2bdb81857f0096c4287d4df15d55c9e593de、正式PR先端 d4f221824312001f42a2ba4daa06aada4f0a3aa9、正本 c37600f41cd9d441f68295c6a04900565be5879f。Lean blob c3a6c68ac91355eb49ee25c0c5798de077f7833d。受領書 17948577187、別runner 1000467615 と 1000467616。公理は20件とも Classical.choice, Quot.sound, propext。

R1 #8507 は局所記法の事前検査と入射の逆変換に失敗。R2 #8508 で方向対の有限判定、箱の範囲条件、フィルタの推論と警告が残った。R3 #8509 は実面の部分型の異なる三つの等式で失敗。R4 #8510 は Lean 検査でエラーも警告もなかったが、join の公理が Classical.choice と Quot.sound の二つであり、指定集合との完全一致で失敗した。R5 #8511 は方向対の全射性から面の所属条件を命題外延性で移送した。判定基準は不変。R1からR5までの各修復先について、前の候補ごとのソースと修復先の対応を照合。20件の宣言文はテキスト上同一。R1の未展開の局所記法はR2で修正した。各版は定理追加として加算していない。

## 1　実境界の構成

inc で実入射を四辺のどれかが D に属するという条件に変換する。planes は6個の方向対と i<j の同値。slice は各方向対を先頭二軸に移し、BHZ_rim で残余面の二つの集合を同定する。方向対を (i,j)、Q を 0≤x_d<L の箱とすると、入射面の始点は Q、Q−e_i、Q−e_j の和集合。内部面は Q のうち x_i+1<L かつ x_j+1<L のもの。負の二軸が同時に現れる角はない。

join, boundary は方向別の直和を実面に戻す。周期残余は 6(2L−1)L²、実入射残余はこれに12L³を加えたもの。glue は実入射を内部 s と残余 t に分割し、RimY≃t と (s⊕StripY)≃FX を同時に与える。内部では H の値を指定する必要があり、個数だけでは不十分。標準代表と剰余による逆写像を構成し BIC_interior の四辺一致を使う。外部配置は任意。

## 2　指数モーメントと β 一様局所散逸

pack は BHZ_stars の有限型を自然数で番号付け、異なる星の面の非重複、6面、内部性、体積比、BIC_translate による作用の一致を与える。moment で n≥2 を β に応じて選び L=2n とする。4|LN(32β)|≤L、36864β≤L exp(−6β) を同時に満たす箱を使う。BIC_edges、glue、pack、BHY_pull、BHX_pos で BIB_box の入力を構成する。BIB_box は BHY_edge と BHY_localZ を経て BHX_second に帰着する。有限箱の大きさは一様化しない。得られる定数 M は β と μ に依存しない。

    M = 4 exp(24(18(2+24 exp(1))+1))
    E exp(β SumL / 2) ≤ M.

time と face により六時間辺への実入射36面はすべて時間面で、任意の時間面は標準六面の一つの平行移動。エネルギーの非負性から E exp(β W_p/2)≤M。一次モーメントから指数モーメントへの推論を使わない。

uniform は BIC_uniform にこの二つの評価を適用する。β≥1、平行移動不変な DLR 確率測度、i≠j の下で六時間辺の GoodV 対合 T が存在し、E(PE DD)²≤(1−δ)E DD²。δ>0 は β、μ、i、j に先立って選べる。BIC の構成では u=64M+4·16384·36M·15 exp(24)、C=exp(270u)、δ=2C/(1+C)²。数値的に非常に小さい。mass の β² E DD²≥2/(15 exp(24)) は β≥32M での主張。小さい β の局所散逸にはこの分母下界を使わない。全 L² ベクトルに対する一様収縮を意味しない。

## 3　共通核と定量評価

kernel は m 可測部分を固定する自己共役線形族 P_i について、Q=condExpL2 とし、任意の x∈ker Q が有限和 Σ(g_i−P_i g_i) で誤差 ‖x‖/2 以内に近似できれば、共通固定空間は Q の固定空間と一致することを示す。共通固定元は各残差に直交するので、そのような近似が可能な共通固定元は零となる。BIC_L2 で結論を得る。閉線形包の稠密性はこの近似の十分条件。

floor は x=f−Qf について、有限 S と Σ‖g_i‖²≤C‖x‖²、‖x‖²≤Σ⟪x−P_i x,g_i⟫ を満たす証人から

    ‖f−Qf‖² ≤ C Σ ‖f−P_i f‖²

を導く。実際の空間辺 σ 代数と実交換射影について上記の近似や定量的証人は未構成。BIC_classify は連続関数に関する結果であり、L² の分類は別問題。有限個の時間辺のみを動かす族では、支持外の時間辺も残り得る。

## 4　更新後の再生成

score は連続な候補残差 Y_i、誤差 e に対し E e²≤E h²/2 と、各 U である i∈A について Y_i(U)²≥2r|A|(h(U)²−e(U)²) を要求する。i は配置依存でよい。非負和を積分して Σ E Y_i²≥r|A| E h²。可測な選択写像は不要。iterate は r を4rに置き換え、BIC_regenerate に接続する。実際の更新は二乗平均スコアが最大の一つの候補で行う。各段の W、非空有限候補、遠方 g の保存、検出条件、最大選択後の W の維持を入力とし、相関保存と E h_k²≤exp(−rk)E h₀² を得る。r>0 の維持には実際の更新後に検出条件を示す必要がある。初回 DD の奇性の反復は使わない。

## 5　非零流束と Yoshida 型混合

cost と flux は β≥1 の平行移動不変 DLR で時間面に対して |E[W_p DD]|≤256M/β² と |BlockI|≤(Σ|FluxH|)256M/β² を与える。純流束自体を β⁻² で抑える主張ではない。budget は近傍予算を表示誤差と流束費用に半分ずつ割り当てる十分条件。spatial は遠方で各更新の検出条件を score に渡し、近傍では時間面の条件からモーメント入力を除去する。BIC_spatial によって最終的な RowX≤a C(A+2/(m/2))³ と零収束に至る。全方向の面平均一致は平行移動だけから仮定なしには得られず、localData に残る。遠方の最大選択列・支持距離・初期二乗平均、近傍の表示誤差・総流束条件も残る。実調整 Wilson 列でこれらを一様に実現する証明は未完了。

BHY_fixed、BHY_spatial、BGJ、BGU_tuned、BHD_obstruction と低次奇数項の障害を維持する。腕交換と六時間辺交換、CE の J と PE 残差、交換回数と熱浴時間・空間距離・ユークリッド時間・物理時間を区別する。既存の OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族を変更しない。固定強結合の評価を調整列へ外挿せず、連続極限の構成・非自明性・正の物理質量ギャップは主張しない。

bid.py は L=2,3,4,6,8 の入射分割、偶数箱の星、配置依存検出の有限検算である。
