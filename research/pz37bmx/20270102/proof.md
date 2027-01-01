# PZ37BMX — 一辺の軸方向流束と混合補正

## 前提とLeanの範囲

BMW の横方向場を再利用する。外部を固定した一辺の条件付き分布が単位四元数球面上の exp(κu) 倍の Haar 分布である場合を扱う。実格子作用からのこの同定、以下の球面上の部分積分、規格化一様評価は紙上。Lean は下記の一変数補題、点ごとの代数、条件付きの離散費用評価を扱う。実列での総和条件や連続極限は仮定から除去していない。

## 1. 退化端点と二つの比較

κ≥0, p=1−u², ρ=√p exp(κu), m=E u, F(x)=∫_{−1}^x(m−v)ρ(v)dv, G=pρ とする。対称な基準密度で ±u を対にすると 0≤m<1。F(1)=0 は中心化から従い、両関数は両端で消える。G′=(κp−3u)ρ。内部で g=F/G, h=pg とおく。A=(1+m)/3, B=(1−m)/3 に対して

- (F−AG)′=(1+u)ρ[m−κA(1−u)]
- (BG−F)′=(1−u)ρ[κB(1+u)−m]

ここで AG, BG は各係数と G の積である。角括弧はいずれも非減少。内部で差が正なら平均値定理で左に正、右に負の微分点が生じ矛盾。ゆえに B≤g≤A≤2/3。端で F′/G′ をとると左端 A、右端 B が極限であり鋭い。κ=0 は g=1/3。Lean の barrier, affine, flux, density, upper, lower, ratio はこの分解に対応する。比較定理には連続性、両端値、導関数と正値性が明示的に必要。

## 2. 条件付き部分積分と速度

q=(u,y,z,w), e=(1,0,0,0), r=z²+w²。Z=g(e−uq), Y=(0,r/2,−yz/2,−yw/2)。球面の緯度と角方向で積分し、Z は緯度のみを微分する。ρh=F なので滑らかな φ に E Zφ=E[(u−m)φ]。端の境界項は F=0。Y は (z∂y−y∂z) と (w∂y−y∂w) をそれぞれ z/2,w/2 倍した和で、各回転は重みを保つ。従って E Yφ=E[yφ]。Z は原始関数 ∫g の勾配だから同じ弱発散の任意の L² 場との差に直交する（連続な g を多項式で一様近似して原始関数を試験に使う）。これで軸方向の最小速度を得る。混合場全体の最小性は主張しない。

O=a(u−m)+by, L=aZ+bY とする。Z⊥Y, |Z|²=g²p, |Y|²=pr/4。Lean の square, orthogonal, mixed から |L|²≤(2/3)(a²h+b²r/2)。E h=Var u, E r/2=E y², E[uy]=0 より E|L|²≤(2/3)Var O。ゲージ変換の同時直交作用で e と横方向単位ベクトル v と q を動かせば Y=(pv−y(q−ue))/2, y=⟨q,v⟩ なので共変。κ=0 で軸が未定なら観測方向そのものの勾配の 1/3 を採る。κ→0 の際にこの規約と混合場の連続性は自動ではない。

## 3. 一辺の規格化後の方向微分（紙上）

さらに κF−(1−u)ρ の微分は ρ[κ(m−1)+1+u/(1+u)]。内部で括弧は増加し、両端で元の差はゼロ。従って κh≤s=1−u。D=h′=m−u+ug−κh, pg′=D+2ug。

κ≥1 とし R=s+1/κ。s の密度は [0,2] で形状 3/2、率 κ のガンマ密度を減少重み √(2−s)（外でゼロ）で傾けたもの。独立二標本の差の積を展開すれば増加関数との共分散は非正。よって E s^j≤(3/2)⋯(j+1/2)/κ^j、E R^j=O(κ^{-j})。u≥0 では g≤1/[κ(1+u)]、u<0 では g≤2/3≤s。ゆえに g≤R, |D|≤4R, |pg′|≤6R。G′ の積分から E p=3m/κ、m′(κ)=Var u で m≥m(1)>0。下側の比較により

Var u=E h≥(1−m)E p/3≥(E p)²/6,   E y²=m/κ.

LO=a²h−abguy+b²r/2 をもう一度微分すると

L²O=a³hD−a²b yg[u pg′+g(p−u²)]−(3/2)ab²gur−b³yr/2.

p≤2s から各係数の絶対値は順に定数倍の R³, R^(5/2), R², R^(3/2) 以下。六次までのモーメント評価と上の分散下界により、L² ノルムは C(Var O)^(3/2) 以下。0≤κ≤1 は密度比較で二分散が正の一様下界を持ち、D,pg′ も有界。従って σ²=Var O>0 なら (L/σ)²(O/σ) は一様 L² 有界で絶対値平均も有界。同様に LO の三係数は O(R²),O(R^(3/2)),O(R) なので LO/σ² も一様 L² 有界。点ごとに一様とは限らない。例として縦観測で u=−1+1/κ では ρ(v)/ρ(u) が v∈[−1+1/(2κ),u] 上で正定数以上、m−v も大きな κ で正定数以上。よって h≥c/κ, |Z|²=h²/p≥c′/κ、一方 Var u≤E s²=O(κ^{-2})。

## 4. 同一場・段数と限界

Lean の trial は BMW_trial で料金 b と時間係数 τ をともに 3/4 倍して比を不変にし、bᵢ≤(2/3)mᵢ, Σmᵢ/τᵢ≤57/2704 から同じ n, na=4 の試行費用≤1/30 を得る。ここで mᵢ は正の段階分散で上の平均 m と別物。2704×(2/3)×57/2704=38。試行費用が端点 Fisher を支配する同定と総和の実現が別に必要。例えば固定の正の mᵢ/τᵢ では段数に比例して発散する。局所上界だけからこの総和は出ない。

作用面を共有しない辺集合では外部固定後に条件付き積分布となる場合、中心化した各項の分散は加算、直積接空間の速度二乗も加算。混合二階微分の各辺の和には Σσᵢ³≤(Σσᵢ²)^(3/2) を使える。共有面、動く外部係数、外部平均残差にはこの推論を適用できない。条件付き中心化は全体の中心化と一般に違う。四方向共通状態、反射陽性の極限への移送、真空直交強圧性と物理質量ギャップは未解決。

check.py は8点での独立求積検算。証明の代替には用いない。

## 認証記録

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8956) ・ [R14](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53199919234) ・ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53201334890) ・ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53202301251)

- [p4Q2PZ37BMX_barrier](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L71)
- [p4Q2PZ37BMX_affine](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L88)
- [p4Q2PZ37BMX_flux](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L98)
- [p4Q2PZ37BMX_density](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L103)
- [p4Q2PZ37BMX_upper](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L118)
- [p4Q2PZ37BMX_lower](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L137)
- [p4Q2PZ37BMX_ratio](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L156)
- [p4Q2PZ37BMX_square](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L163)
- [p4Q2PZ37BMX_orthogonal](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L167)
- [p4Q2PZ37BMX_mixed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L171)
- [p4Q2PZ37BMX_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/0d0d7e5a1c96e4d8bda4766d40cd33d76631e3fb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX.lean#L184)
