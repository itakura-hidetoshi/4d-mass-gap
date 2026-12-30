# PZ37BKJ　Wilson 直線の条件付き分解と二事象

## 1　適用範囲

BKI R2 からの追加。方向3、間隔2の基点 zᵢ=2i e₃、向き(1,2)の面 pᵢ、可動辺 lᵢ=(zᵢ,1) を使う。Xᵢ=(χ(Hol(pᵢ))−m)/σ とし、F=Σ Xᵢ/N。σ>0 は一面の標準偏差である。σ を F の分散から作らない。β は任意の実数で、μ は使用する有限ブロックの Wilson 更新に不変な確率測度とする。有限 β の Gibbs 測度の存在や調整列の選択を仮定から外す定理ではない。

## 2　局所性と六つのステープル

height、separate は作用面の各辺の基点高さが z または z+1 に限られることから、一つの作用面に異なる二本の lᵢ が入らないことを導く。local は BCO_face で実 Wilson ループを四辺の関数に戻す。six は BGL_chart と BGL_observe を適用し、チャートも対象面の番号 a も存在量化した。六つのステープル vⱼ は向きに合わせて逆元と順序を調整する。対象面の未規格化トレースの条件付き平均は

    ∫ χ(y vₐ) exp(β Σⱼ χ(y vⱼ)) dH(y) / ∫ exp(β Σⱼ χ(y vⱼ)) dH(y)

である。ここで H は正規化 Haar 測度。分母は連続な正値関数の積分。チャートの列挙順は左辺の更新値に影響しない。規格化には同じ m, σ でのアフィン変換を使う。

CJ は lᵢ の一辺更新作用素。frozen は BGL_kernel と BGL_face を再利用し、CJ Xᵢ が任意の選択辺 lⱼ の変更に不変なことを示す。自辺の場合は更新値で上書きされ、他辺の場合は separate を使う。test は BJA_refresh を外側の連続関数に適用する。product は有限積で一因子ずつ更新する帰納法により

    E[H ∏ Xᵢ] = E[H ∏ CJ Xᵢ]

を示す。H は対象の可動辺に依存しない任意の連続関数、各 Xᵢ は対象面上の任意の連続関数。Lean での条件付き独立性はこの積分恒等式として表した。任意の可測事象の σ 代数に関する CondIndepFun 宣言までは主張しない。

## 3　1/N の定数

orth は外側の連続試験と Rᵢ=Xᵢ−CJ Xᵢ の L² 直交性。diagonal は ‖Rᵢ‖²+‖CJ Xᵢ‖²=‖Xᵢ‖²。異なる i,j では Rᵢ 自身を lⱼ の外側の試験に使える。variance と wilson は N>0、各 ‖Xᵢ‖²≤1 の下で

    ‖F−M‖² ≤ 1/N,    M=Σ CJ Xᵢ/N

を示す。Gram 同定、混合率、相関下界を使わない。各 Xᵢ の分散が1で平均0なら単位条件は自動。β=0 の積 Haar で各面が独立な場合に定数は鋭い。

## 4　有限ブロックの対合と一次変分

block は任意の有限辺集合 D に対し外側にのみ依存する連続な bₑ から、D 内で yₑ↦bₑ yₑ⁻¹ bₑ、D 外では恒等の変換を構成する。BKI_reflect と measurePreserving_pi から更新座標の積 Haar 保存を得る。外側不変性により二度目も同じ bₑ が使える。pivot は bₑ=U(p(e))、p(e)∉D の実例。D に従来の基点辺以外の辺も含められる。GoodV はパッチの Haar 保存であり Wilson 測度の保存は別条件である。

stationary はトレース零の任意軸 u と c²+s²=1、c≥0 に対し、六つのステープルの一次項 Σχ(yvⱼu) が零なら、一つの枝で作用の増加が 6s² 以下となることを証明する。β≥0 で指数の費用は 6βs² 以下。配置ごとにそのような軸が選べても選択後の写像が Haar を保つとは限らない。block と stationary は別の変換である。

## 5　規格化二事象の十分条件

0≤Q≤1 に対し 4dtQ≤8d²+4d²t²+Gate(1,d,t)。t<2d と t≥2d に分け、後者で (2dt−1)²≥0 を用いる（gate）。dual では EF²≤1、E[sFQ]≥4d から E Gate(s,d,F)≥4d² を得る。0≤R≤K、EF=0、E[FR]≥4dK なら、正側を Q=R/K、負側を Q=1−R/K と選べる（both）。これにより一つの平均利得から正負を同時に導く。EF²≤1 は ‖Xᵢ‖₂≤1 と三角不等式で確保できる。

transport は BGX_change を F∘T に適用し、対合のとき R=Wilson 密度比で E[FR]=E[F∘T] を得る。K>0 を一様上界、g>0 を平均利得の一様下界とすれば d=g/(4K)。両ゲート下界は g²/(4K²)。BKI の全配置での到達条件と二つの別々の枝族は不要。K は全配置での上界であり BKI の種集合上だけの比の仮定からは出ない。

lower は Cauchy–Schwarz により EF²≥16d² を直接示す。joint は BKH_sum、BKG_prefix、BKH_joint を合成し、Gram 同定などの条件下で相関総和の平均 ≥v/2、有限帯 W≥v/8、物理質量の上下界を得る。0<v≤16d²。有限帯には短時間条件と尾部、下側の質量評価には稠密試験の強圧性が依然必要である。

## 6　紙上の追加結果と反例

T は有限ブロック上の対合、R はその密度比、0≤R≤K とする。BHD_first により ER=1 なので ‖R−1‖²≤K−1。test より E(F−M)=0 であり、BGX_change と wilson を合わせると

    |E[F∘T]−E[M∘T]| = |E[(F−M)(R−1)]| ≤ √((K−1)/N).

T が選択した基点辺だけを動かすと M∘T=M。EF=0 なら |E[F∘T]|≤√((K−1)/N)。従ってこの方法で得る幅 g/(4K) は K が発散しても 1/(8√N) 以下になる。これは 2√(K−1)≤K による。基点辺だけの任意の配置依存対合に及ぶ。相関の消失を意味しない。

一方、外側を動かす対合で E[M∘T]≥b>0、K≤K₀、N≥4(K₀−1)/b² なら、g≥b/2、d=b/(8K₀) を採れる。M は六ステープルの局所応答の和なので、次に検証すべき量は変換後の局所応答の平均。F の分散やゲート質量を使って b を設定してはならない。

さらに F の符号を見て R を自由に選ぶと E[FR] の最大値は K E|F|/2（EF=0）となる。従って単に R の存在を仮定するだけでは循環の懸念は解けない。具体的対合の応答から独立に証明する必要がある。β=0 では R=1 で利得は零。一般の Wilson 更新不変性だけから一様な正の幅と質量は導けない。

実調整列への一様な利得・密度比、点別の一次項消失と Haar 保存の同時実現、有限帯の尾部上界、真空直交空間の一様強圧性、非自明な連続極限は未解決。

## 7　外側を動かしても残る障害（紙上、Lean未認証）

D 内の二辺が同一の作用面に現れるときに隣接するとする。D の連結成分を C とし、対象面のうち C に触れる枚数を n_C とする。一つの対象面は二成分に触れられない。D 外の情報 B_D で条件付けると各作用面の Boltzmann 因子は高々一成分だけに依存する。積 Haar と有限ブロック DLR より条件付き分布も成分ごとに分解する。外側がランダムなため無条件の独立性は主張しない。

各対象面の規格化観測を Xᵢ とし ‖Xᵢ‖₂≤1。M_D=E[F|B_D] とすると、条件付き独立性、各成分内の Cauchy–Schwarz と全分散公式より

    ‖F−M_D‖² ≤ Σ_C n_C Σ_{i が C に触れる} E Var(Xᵢ|B_D) / N²
               ≤ Σ_C n_C²/N² ≤ max_C n_C/N.

空の D では右辺を0とする。従って D 内の任意の Haar 保存対合で R≤K なら、M_D は不変なので

    |E[F∘T]|/(4K) ≤ √(Σ_C n_C²)/(8N) ≤ √(max_C n_C/N)/8.

特に今回の手法で幅 d を一様に保証するには、少なくとも一成分が 64d²N 枚以上の対象面に触れる必要がある。離れた局所ブロックをいくら並べても、この条件を満たせない。全域の密度比上限を用いる一対合の判定に限る。種集合限定の費用評価や枝族を含む全方式を排除してはいない。

次の検討候補は対象面を結ぶ連結した帯である。単に連結するだけでも不足する。ゲージ変換では Wilson トレースが変わらず、作用保存変換では R=1 で利得が零になる。帯上の変換について Δ=F∘T−F と置けば、対合と変数変換から E[RΔ]=−EΔ となる。従って EF=0 の下で 2g=E[(1−R)Δ]。局所の作用差とトレース差の符号・大きさを比較する検査ができる。大域的な分散下界を仮定せず、負寄与も含めて評価する必要がある。

## 認証と参照先

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8729) ｜ [Sandbox・独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52644880952) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52646389887) ｜ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52647658131)

- [p4Q2PZ37BKJ_height](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L210)
- [p4Q2PZ37BKJ_separate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L222)
- [p4Q2PZ37BKJ_local](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L233)
- [p4Q2PZ37BKJ_six](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L244)
- [p4Q2PZ37BKJ_frozen](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L260)
- [p4Q2PZ37BKJ_test](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L292)
- [p4Q2PZ37BKJ_product](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L300)
- [p4Q2PZ37BKJ_orth](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L335)
- [p4Q2PZ37BKJ_diagonal](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L342)
- [p4Q2PZ37BKJ_variance](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L350)
- [p4Q2PZ37BKJ_wilson](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L378)
- [p4Q2PZ37BKJ_block](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L385)
- [p4Q2PZ37BKJ_pivot](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L420)
- [p4Q2PZ37BKJ_gate](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L427)
- [p4Q2PZ37BKJ_dual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L442)
- [p4Q2PZ37BKJ_both](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L467)
- [p4Q2PZ37BKJ_transport](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L493)
- [p4Q2PZ37BKJ_stationary](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L507)
- [p4Q2PZ37BKJ_lower](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L528)
- [p4Q2PZ37BKJ_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/de31fa2fa1dc09db0dc809441c5672ddf673c855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ.lean#L545)
