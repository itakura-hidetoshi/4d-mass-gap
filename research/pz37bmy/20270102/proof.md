# PZ37BMY　規格化した運動方向微分と段別の費用評価

BMX R3 の一辺の軸方向場と BMW の横方向場を使用する。Leanで証明した各補題と、球面上の場からその仮定を満たすまでの紙上の議論を分ける。実調整列の観測・補正場・段数を一組に固定した最終的な上界は未証明。

## 1　一次元の流束から六次モーメントまで

単位四元数 q=(u,y,z,w) の基準 Haar 確率を exp(κu) で傾け、κ≥0 とする。p=1−u²、ρ=√p exp(κu)、m=Eu、F(x)=∫_{−1}^x(m−v)ρ(v)dv、g=F/(pρ)、h=pg。BMX により (1−m)/3≤g≤(1+m)/3。ρ は内部で ρ′=(κ−u/p)ρ。F は中心化により両端で消える。

**tail** はこの導関数、端点値等を受け取り κF≤(1−u)ρ を示す。差の導関数は ρ[κ(m−1)+1+u/(1+u)]。括弧は単調増加だから BMX_barrier が使える。また括弧の右端極限が負なら区間全体で差が減少して両端が零にならない。従って κ(1−m)≤3/2。後者は紙上。

s=1−u、κ≥1、R=s+1/κ、T=κR とする。E[(u−m)φ]=E[hφ′] は F を使った部分積分で、φ=R^j のとき

E R^(j+1) = E R · E R^j + j E[h R^(j−1)].

j=0 の第2項は零。κh≤s≤R なので **step** で κ E R^(j+1)≤(5/2+j) E R^j。κ^j 倍し **six** に M(j)=E T^j を入れると E T⁶≤675675/64。ガンマ分布との比較も、求める微分上界の仮定も不要。Lean はモーメントの再帰計算を検証し、球面測度での部分積分は紙上。

## 2　同じ場による二階微分

e は外部場の軸、v は直交単位軸、u=q·e、y=q·v、r=p−y²。Z=g(e−uq)、Y=[pv−y(q−ue)]/2、O=a(u−m)+by、L=aZ+bY。σ²=Var O>0。D=h′=m−u+ug−κh、J=pg′=D+2ug。u≥0 では g≤1/[κ(1+u)]、u<0 では g≤2/3≤s なので g≤R。**drift** は |D|≤4R、|J|≤6R を与える。

LO=a²h−abguy+b²r/2 を微分すると

L²O=a³hD−a²b yg[uJ+g(p−u²)]−(3/2)ab²gur−b³yr/2.

この微分公式は紙上。t=√R として p≤2R、|y|≤2t、r≤2t²、h≤2t⁴。**motion** は四項の絶対値を 8(|a|t²+|b|t)³ で抑える。混合項を無視しない。

G=pρ の導関数を積分すると E p=3m/κ、角対称性から E y²=m/κ。Var u=E h≥(1−m)E p/3 と E p≤2(1−m) より **variance** が Var u≥(E p)²/6 を与える。m′=Var u、m(1)>0 なので c=m(1) とすれば

|a|/κ+|b|/√κ ≤ Cσ,   C=√6/(3c)+1/√c.

**normalize** はこのスケール条件と T≥1 のもと (L²O/σ³)²≤64 C⁶T⁶ を示す。**average** は可積分性と六次モーメント上界から E[(L²O/σ³)²]≤675675 C⁶、**absolute** は確率測度上の絶対値平均を (1+675675 C⁶)/2 以下に抑える。κ≤1 は密度比較で両分散が e^(−2)/4 以上。元の場の D,J は上式より有界。いずれも外部固定で微分した結果であり、外部変数による σ の微分を含まない。

## 3　共有面で現れる軸の不連続性と修正案（紙上）

外部場 H=κe が零に近づくと、元の場には一意な極限がない。q=e₁、観測方向 A=e₂ とする。e=e₂ で極限は A/3、e=e₃ なら A/2。零で値を指定するだけでは不連続。軸が動く微分にこのまま使えない。

A=ae+v と直交分解し、ここでは v の大きさを y と Y に含める。横方向の別解を

V=(∇y−κuY)/3

とする。負の重み付き発散は ∇y に対し 3y+κuy、Y に対し y、Yu=0 なので V に対し y。θ=clip(2−20κ,0,1) とし、新しい全場を aZ+(1−θ)Y+θV とする。切替係数は一辺の微分で一定。κ≤1/20 では g=1/3+O(κ) が BMX 比較と m′≤1 から従い、全場は ∇(q·A)/3+O(κ)|A| に一様収束する。H=0 で連続に定義でき、同時直交変換に共変。微分の存在を零や切替点で主張しない。

κ≤1/10 では |V|≤(1/3+κ/6)|v|≤0.35|v|、E y²≥exp(−0.2)|v|²/4 より E|V|²≤(2/3)E y²。凸性と反転 y↦−y による軸との平均直交性から料金上界は維持される。固定外部の二階微分はこの区間で追加分が多項式場。Z が V を微分する項は有界で、V が g を微分するとき Vu=−uy/3。例えば V が g(e−uq) を微分する項は |y|√p |g′|/3≤|v||J|/3 で抑えられる。

一つの作用面で二辺を固定して残りを q,s とすれば密度は exp(κ Re(qs))。q の軸は s の共役。check.py は二辺を動かす交差項が消えない例を球面接方向の数値差分で検出する。**coupled** は有限行ごとの絶対値総和から全交差項を評価する。行評価そのものは未導出。各行で高々 d 個の非零成分、各 |eᵢⱼ|≤Kσᵢ²σⱼ なら三重積の和は dK(Σσᵢ²)^(3/2) 以下。ただし全体分散を Σσᵢ² と比較する下界も必要。局所分散が正でも相殺があり得る。

## 4　段数と料金

Cᵢ=δᵢ²mᵢ、Wᵢ=2704 bᵢ/τᵢ とする。mᵢ は正の段階分散であり球面平均 m と別。**split** は最小値 Cᵢ−Cᵢ²/(Cᵢ+Wᵢ)≤min(Cᵢ,Wᵢ) を示す。**trial** は BMV_trial にこれを適用し、Σmin≤38 のとき同一の n、na=4、X(1−a/2)^(2n)=1、Σδ=X−1 で試行費用≤1/30 を得る。BMV の最適係数 tᵢ=−Cᵢ/(Cᵢ+Wᵢ) を使い、場を段ごとに後から取り替えない。BMX の速度料金条件は十分だが今回の仮定には含めない。BMV の正確な最小値判定より強い仮定であり、計算しやすい十分条件の追加である。

紙上の帰結として、例外集合 I 上で ΣWᵢ≤B<38、他の段で mᵢ≤M、max δᵢ≤K/n なら総額は B+MK(X−1)/n 以下。X→exp(4) なので十分大きい n で通る。ただし調整列でこの分割や定数が実現することは未証明。δ が均等でも mᵢ=n²、Wᵢ=n² なら失敗する。check.py の費用例は人工列で、実Wilson列の観測ではない。

## 5　未解決の接続

球面部分積分の形式化、実調整列への同定、外部微分と規格化分母の共通制御、試行費用から実端点 Fisher への同定、四方向同一状態の反射陽性、強圧性、非自明な連続極限と正の物理質量ギャップは未完了。検算は証明数に含めない。

## 認証記録

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8960) ・ [R14](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53206003881) ・ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53207289268) ・ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53208307703)

- [p4Q2PZ37BMY_tail](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L71)
- [p4Q2PZ37BMY_drift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L99)
- [p4Q2PZ37BMY_step](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L109)
- [p4Q2PZ37BMY_six](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L115)
- [p4Q2PZ37BMY_variance](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L127)
- [p4Q2PZ37BMY_motion](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L131)
- [p4Q2PZ37BMY_normalize](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L163)
- [p4Q2PZ37BMY_average](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L188)
- [p4Q2PZ37BMY_absolute](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L198)
- [p4Q2PZ37BMY_coupled](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L210)
- [p4Q2PZ37BMY_split](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L220)
- [p4Q2PZ37BMY_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2c2fa46313978684ff080c6da17f9748ca40a14/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY.lean#L227)
