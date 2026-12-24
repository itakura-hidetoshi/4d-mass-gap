# PZ37BGB　真空差引きした空間プラケットの平均と一段の相関損失

[正式PR #8282](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8282) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5126438c2aff3641db85f2029d7bb9e8ecae8136/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCenteredPlaquetteCovarianceV5_PZ37BGB.lean) ｜ [認証記録](record.json)

PZ37BGB R1 #8281 で11定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 5126438c2aff3641db85f2029d7bb9e8ecae8136、正式検証head 855813c2fe7ec95a17695dbbee11d893b35dfae5。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

各格子で実OS空間、単位真空 Ω、自己共役な一格子時間転送 U と UΩ=Ω を固定する。二格子転送は T=U²、k 段の物理Euclidean時間は 2ak。重み wᵢ=Za³φ(ai) で pᵢ の真空差引き平均 v=Σᵢ wᵢ(pᵢ−⟨Ω,pᵢ⟩Ω) を作る。φ は全格子で共通、Z は格子ごとに変更可。BGB_support は標本点で φ が零でない添字を有限集合 s が覆えば、全格子の和と有限和が一致することを示す。BGB_joint の sₙ は任意の有限切り取りで、固定物理台全体を扱う場合にこの被覆条件を別に確認する。

## 共分散と一段損失

BGB_kernel と BGB_average は BFO_average、BDG_even を再利用し、v⊥Ω と

Kⱼ(i,l)=⟨pᵢ,Tʲpₗ⟩−⟨Ω,pᵢ⟩⟨Ω,pₗ⟩、A(j)=⟨v,Tʲv⟩=‖Uʲv‖²=ΣᵢΣₗ wᵢwₗKⱼ(i,l)

を導く。BGB_wilson は同一の測度 μ、OS写像 j、行列要素の積分表示、定数1の真空像、二つの空間プラケットの表現を入力に、BDW_mean で真空項を処理する。結果は反射した一方のプラケットと 2k 格子移動した他方の積の期待値から、それぞれの期待値の積を引いたもの。ここでの方向は BDY と同じ 0 軸・2 軸の交換で選ぶ。正時間側の観測代数への所属と、行列要素の表示を調整列へ供給する条件は残る。

BGB_rows は次の行別評価を入力とする。

- Sᵢ=Σₗ wᵢwₗ K₀(i,l) に |Sᵢ−dᵢ|≤rᵢ、Σ(dᵢ−rᵢ)≥b>0、Σ(dᵢ+rᵢ)≤B。
- Dᵢ=Σₗ wᵢwₗ(K₀(i,l)−K₁(i,l)) に Dᵢ≤lossᵢ、Σlossᵢ≤aLb。

これで b≤A(0)≤B と A(0)−A(1)≤aLb。絶対値は各行の和を取った後の残差だけに課す。近接点の非対角寄与を dᵢ に含められ、損失の符号相殺も残る。一方 dᵢ=Sᵢ、rᵢ=0 という選択も許すため、実データに依存しない評価を得るには、別途一様に制御できる近似を選ぶ必要がある。

## 時間方向への移送

BGB_rate では a>0、L≥0、2aL≤1 のもと exp(2aL)≥1+2aL を使って aL≤1−exp(−2aL) を示す。従って A(1)≥exp(−2aL)A(0)>0。BGB_moments は BDH_square と Cauchy–Schwarz で A(j+1)²≤A(j)A(j+2) を導く。BDY の固定強結合のノルム上限を使わず、BGB_ratio で全時刻の正値性と比の単調性を得る。BGB_propagate と BGB_estimate が BFN_lower へつなぎ、全 k で A(k)≥b exp(−2aLk) となる。

BGB_joint は同じ f で τₙ=2aₙkₙ、Cₙ(f)=Aₙ(kₙ) を最終的に要求する。BGA_joint の稠密試験族の一正時間上界、収束、極限対称強連続収縮半群を併せ、‖Xf‖²≥b exp((m−L)t)>0 と、極限の右微分グラフの実スペクトル最小値 Δ≥m>0 を同時に導く。格子の実OS空間と極限の複素空間は相関の収束を介して比較する。

## 残る課題

調整Wilson列について dᵢ,rᵢ,lossᵢ の一様な供給、Zₙ の選択、試験族の収束と上界、極限半群の構成は未解決。固定強結合の有界な励起の消失障害は維持される。各格子で同じGibbs測度、OS完備化、二格子転送、複素Hamiltonian、スペクトル測度族の対応を保つ。エネルギー・エントロピー競合とYoshida型空間混合を用いる際、熱浴時間の評価を二格子のEuclidean時間や物理実時間へ直接代入しない。計画Fの粗視化には別途、形式領域の保存、捨てる側の下界と交差項の評価が必要。
