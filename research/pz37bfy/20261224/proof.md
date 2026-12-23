# PZ37BFY　対称収縮半群の生成子とギャップ移送

[正式PR #8273](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8273) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5b60e113766dd66ba3bea488e30a70371bdf0f6a/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSymmetricSemigroupGeneratorV5_PZ37BFY.lean) ｜ [認証記録](record.json)

R1 #8271 では右微分の一意性、実スカラー作用の型推論、直交補の補題名に失敗。両runnerの診断を保存。R2 #8272 は UniqueDiffWithinAt.eq_deriv、導関数の型を保持する congr、Submodule.bot_orthogonal_eq_top を使い、全9定理文を保持。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 5b60e113766dd66ba3bea488e30a70371bdf0f6a、正式検証head 1df1082c517a4d2d21a1e03b8ec7e542c122c8c1。

## 一般定理

複素Hilbert空間上、非負時間での半群則、T(0)=I、強連続性、収縮性、T(t)*=T(t) を用いる。生成子の符号は T'(0+)x=−Hx。負時間への延長に条件を課さない。

1. BFX_construct の同じ Rf=∫₀^∞ exp(−u)T(u)f du と ‖R‖≤1 を保持する。BFX_inverse は Rf=x と右微分 x−f の同値を与える。f=x+z として BFY_origin を得る。同一軌道の右微分の一意性で BFY_injective を得る。
2. Q=ker[(x,z)↦R(x+z)−x] は閉じている。単射性で単価、(Rf,f−Rf)∈Q により定義域は ran R。BFY_origin で全右微分グラフと一致する。
3. BFY_symmetric は ⟨T(t)y,x⟩=⟨y,T(t)x⟩ を右微分する。両辺の微分が一致するので (y,z),(x,w)∈Q なら ⟨z,x⟩=⟨y,w⟩。これで Q≤Q*。BFT_symmetric にこの包含と上記の全 f のグラフ点を渡して R*=R。Bochner積分の内積交換を追加せずに済む。
4. BFY_adjoint で (x,w)∈Q* を (Rf,f−Rf) で試す。任意の f で ⟨f,x⟩=⟨f,R(x+w)⟩ となり Q*≤Q。BFY_dense では (ker R)⊥=closure(ran R*) と単射性を使う。BFY_graph が一つの R,Q に全結論を集約する。
5. BFY_gap は構成した Q を BFX_gap に渡す。BFX_left に含まれる BFW の強微分、および BFW_gap 以下の既証明を再利用する。稠密試験空間の一正時間の収束と指数評価、同じ射影・測度族の整合条件、全正時間の対角Laplace表示は引き続き入力。スペクトル測度族の構成はここでは行わない。

## 計画E　同じ列で検証する量

各 a で同一Gibbs測度の下に正時間側の空間プラケット pᵢ をとる。反射面から固定物理距離 δ>0 のスライスを格子に合わせ、有限集合 Sₐ={i∈ℤ³ | ai∈supp φ}、実重み cᵢ=Zₐ a³φ(ai) とする。実規格化トレースを用い、uᵢ=j(pᵢ−Eₐpᵢ)、v=Σ cᵢuᵢ。真空との内積が期待値であるOS表現では v⊥Ω。これは各 a での構成案であり Zₐ の選択は残る。

同じOS完備化の二格子転送 U と Kᵢⱼ(k)=Re⟨uᵢ,Uᵏuⱼ⟩ を使い、A(k)=Re⟨v,Uᵏv⟩ とする。BFY_average の入力の候補は

- dᵢ=cᵢ²Kᵢᵢ(0)
- eᵢ=Σⱼ≠ᵢ cᵢcⱼKᵢⱼ(0)
- lossᵢ=Σⱼ cᵢcⱼ(Kᵢⱼ(0)−Kᵢⱼ(1))

である。有限和の双線形展開で Σ(dᵢ+eᵢ)=A(0)、Σlossᵢ=A(0)−A(1)。Σ|eᵢ| が対角和と b,B の両側の余裕以下、各行の損失が (1−exp(−2aL))(dᵢ+eᵢ) 以下なら、正値性と比の単調性の下で BFO_variance が全 k の下界 b exp(−2aLk) を与える。b>0 と有限 B,L は格子に依存させない。各行の条件は十分条件で、符号相殺が必要な場合は総和のまま BFO_variance に戻れる。

**規格化の障害**　固定台、φ 有界、Kᵢᵢ(0) 一様有界なら対角和は O(Zₐ²a³)。Zₐ 有界では対角優位による正の一様下界は失敗する。非対角の正の寄与を残すには Sₐ を固定物理幅の有限個のセルに分け、各セル内部の全相関を d に繰り込んで同じ補題を使える。単に Zₐ を増やしても A(1)/A(0) は変わらない。BFS_lattice の三次元和評価は指数包絡を別に得た場合の上界に使う。接触項と一段の差の制御を要する。

## 計画F　一段粗視化

空間方向の隣接二リンク積を粗リンクとする候補では、中間点のゲージ因子が相殺する。時間を変えず反射と可換な可測写像なら、押し出し測度の反射形式は引き戻しの反射形式に等しく、真空定数を保つ。粗観測の閉部分空間への直交射影が形式領域を保つこと、有効測度に対する混合評価は別課題。

BFY_block は X,Y を直交成分のノルム二乗、P,Q を非負の形式値、R を交差形式の実部として、R²≤η²PQ (0≤η<1) から 2R≥−η(P+Q) を導き BFN_block に接続する。捨てる側の下界 γ が 1/n に落ちる対角例、および P=Q=1, R=−η, η→1 では一様下界は残らない。粗視化後の多重ループ相互作用を一パラメータWilson作用に置き換えない。

## 適用範囲

固定強結合の既証明 b≥7/23040 は格子単位。正の固定物理時間での一様有界な励起の消失障害を維持する。調整Wilson列ではエネルギー・エントロピー競合とYoshida型空間混合から必要な一様評価を得る作業が残る。各格子で同一Gibbs測度、OS完備化、二格子転送、複素Hamiltonian、スペクトル測度族を維持する。熱浴の混合時間、Euclidean時間 2ak、物理実時間は区別する。極限理論の存在、非自明性と正の物理ギャップの同時実証は未完了。
