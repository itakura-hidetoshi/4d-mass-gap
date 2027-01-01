# BMJ　Wilson 条件付き最小化と同じ中央場の絶対値費用

[BMI R2](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/488417f80cdb55423ba96d798c92cd22f8d465b6/research/pz37bmi/20270101/proof.md) の定常可逆な有限空間箱を使う。SU(2) は単位四元数、単位球計量、正規化 Haar。各面内に同じ辺の重複はない。β≥0、時間リンクを残した核、正の滑らかな基底状態、平均零・二乗平均1の不変観測 f と −divπ V=f を用いる。以下は紙上の構成。Lean は各節の明示した含意を扱う。実格子の測度と連続極限の存在を Lean で証明したとは主張しない。

## 1　一歩の出力全体を使う

空間配置 x、次の空間配置と時間リンク ξ=(y,u)、遷移密度 pₓ(ξ) を取る。σ(z)=−∂z log pₓ、D=−div_{pₓ}、G=gradξ。σ と Dv はそれぞれ条件付き平均零。後者は積 Haar の各辺の左不変微分で ∫Dₑ(p vₑ)=0 を足す。右移動差商は固定箱のコンパクト性により微分の一様上界で支配される。前者は密度規格化の微分。BMI_haar と BMJ_center は微分公式、直交性からの合成部分を担う。

残り j 段、速度 z で開始し、過去と当該出力に依存できる滑らかな場 v(ξ) を選ぶ。次の空間速度は v の空間成分 Πv。将来の出力に依存させない。時間リンク速度も v の費用と発散に含む。端点の空間と最終時間リンクをともに固定するクラスを明示的に採用し、P₁,ₓ(z)=Sₓ(z)=Eₓσ(z)² とする。最終時間リンクを許せばさらに改善し得る。t>0 を固定し j≥2 で

    A(ξ)=I/t+Π* Pⱼ₋₁,y Π,
    Pⱼ,ₓ(z)=min_v Eₓ[(σ(z)+Dv)²+⟨v,A v⟩].

P が二次形式の場合はその対称作用素も同じ記号で書く。負の発散の積則で一段の増分は σ(z)+Dv。次の遷移密度の微分は次段の σ にだけ入る。v は出力に依存するので Dv の係数微分を省略できない。各増分は過去に対し平均零、従って残差の二乗期待値は加法的。後ろから条件付き最小化すると、この適合したクラスで正確な最小費用となる。全履歴を一度に参照する補正全体の最小性は主張しない。

### 構成と正則性

    r+D A⁻¹ G r=σ,    v*=−A⁻¹ G r,    Pⱼ,ₓ(z)=Eₓ σ r.

弱形式は ∫(rφ+⟨Gφ,A⁻¹Gr⟩)pₓ。固定 j の帰納で Pⱼ₋₁ は滑らかで有限、A≥I/t かつ有界、p は正で上下有界。従って H¹ 強圧性と楕円正則性により滑らかな解が一意。パラメータ x に関しては固定した積 Haar 上で左辺を H^{s+2}→H^s の同型として扱う。係数の滑らかさと逆作用素の微分公式により各 s で滑らか、従って同時可測。z に線形であり、解の一意性と群作用の等長性でゲージ共変。代入すると P は再び滑らかな非負二次形式。固定箱ごとの結果で、箱や β に対する強圧定数の一様性は使わない。

BMI の −σ を発散にもつ Poisson 速度 L と入力 w からの v=Lw は許容されるので、この再帰の値は BMI の同じ t の値以下。厳密差の有限次元例は D=(1,1), σ=1, A=diag(1,9)。最小ノルムの発散持ち上げの像では v=(−1/7,−1/7) で費用5/7。全体では v=(−9/19,−1/19) で9/19。これは Wilson 格子での厳密改善の証明ではない。

## 2　局所巡回との関係

固定順 m 色、Sᵢ は一巡前の残差二乗、Jᵢ はその時点の最大色減少とする。BMH_compare により Jᵢ≤m(Sᵢ−Sᵢ₊₁)。BMJ_count は各 Jᵢ≥δ、nδ≥m(S₀−1/30) なら Sₙ≤1/30 を示す。BMG の未到達面検査と併用する。δ を初回値で代用できない。一方 §1 は時間層を一段ずつ進み、必要な未来の情報は条件付き積分した P だけである。

## 3　誤差を残した変分公式

任意の試験 φ と場 v に対し L(φ)=2⟨σ,φ⟩−‖φ‖²−‖A⁻¹ᐟ²Gφ‖²。部分積分で

    E[(σ+Dv)²+⟨v,Av⟩]−L(φ)
      = ‖σ+Dv−φ‖²+‖A¹ᐟ²v+A⁻¹ᐟ²Gφ‖².

v=−A⁻¹Gφ とすれば

    L(φ) ≤ Pⱼ,ₓ(z) ≤ L(φ)+‖σ−D A⁻¹Gφ−φ‖².

BMJ_dual, enclose はこの平方完成。BMJ_solver は BMD_resolve を再利用し、全域線形写像と強圧形式がある場合の上下界を示す。非有界な実微分作用素を全域線形写像に同一視しない。実測度では滑らかな試験と上の弱形式を使う。近似した次段形式を代入する場合、上界には次段の上界、下界には次段の下界を使う。これは各 v で費用が次段形式に単調なため。両側を同じ未検証近似で置かない。

実行した場の段別の期待増分二乗を Jᵢ、速度料金を Wᵢ、残る評価値の期待を Qᵢ、局所誤差を εᵢ とする。Jᵢ+Wᵢ+Qᵢ₊₁≤Qᵢ+εᵢ なら BMJ_residual が

    ‖e‖²+Σ Wᵢ+Qₙ ≤ Q₀+Σ εᵢ

を導く。Qₙ≥0 かつ 30(Q₀+Σ εᵢ)≤1 なら、BMJ_trial と BMH_trial により同じ始点で全内部解 rₜ+tD_int G_int rₜ=σ₀(V) の ‖rₜ‖²≤1/30 と ‖tG_int rₜ‖²≤t/30 が成立。ここで e=σ₀(V)+D_int v_path、比較入力は −v_path。片側端点 Fisher 情報は射影でこれ以下。全内部の混合 Hessian は Bochner の符号を残し、B=‖D_int G_int rₜ‖², A=‖G_int rₜ‖², H=‖Hess_int rₜ‖², R=−E Hess log p_int(Grₜ,Grₜ) で H+2A=B−R。BMJ_mixed の −K≤R を 24βA で粗く取ると β 損失が残る。

## 4　低損失と同じ始点

B=(I−T)/a, a>0 とし、平均零の滑らかな不変 g≠0 を選ぶ。d=‖g+Bg‖, f=(g+Bg)/d とすれば M=a((1+a)I−T)⁻¹ f=g/d。mᵢ=⟨g,Bⁱg⟩ と置く。BMJ_reverse は自己共役性から

    1−⟨f,Tf⟩≤a  ⇔  m₂+m₃≤m₀+m₁

に必要な展開を証明する。低損失なら m₂≤m₀。実際 m₂>m₀ とすると Cauchy より m₁<m₂、かつ m₁m₃≥m₂² なので m₃>m₂ となり矛盾。BMJ_response より d≥‖g‖、⟨M,f⟩≥1/2。例えば単独の固有値 B=2 では逆算しても低損失に失敗する。n=floor(1/(5ka)), 5ka≤1, k>0 なら物理時間は 1/(5k)−a<na≤1/(5k)。始点 V はこの f の負の発散を満たすよう取り直す。単位係数への規格化の前に計算するなら初期二次形式の比較右辺も d²/30 とする。

## 5　Wilson の一歩からの両側検査

Y は時間リンクで x 側に整列した次の空間辺。固定 x で pₓ は exp(βΣ⟨xₑ,Yₑ⟩) に x に依存しない因子を掛けて正規化したもの。X=Σ⟨zₑ,Yₑ⟩ とおけば σ=−β(X−EₓX), S=β² Varₓ X。接方向 zₑ=aₑ xₑ に対し整列座標で Yₑ を aₑYₑ に動かす場 W を取る。aₑ は純虚四元数。時間リンク速度は零、左右移動は等長、‖W‖²=|z|²。偏微分の際 aₑ は固定する。実部内積と aₑ²=−|aₑ|² により W X=Σ|zₑ|²⟨xₑ,Yₑ⟩。ゆえに

    ⟨σ,DW⟩=−β R,    R=Σ |zₑ|² Eₓ⟨xₑ,Yₑ⟩,
    Pⱼ,ₓ(z) ≤ S−β²R²/(‖DW‖²+Eₓ⟨W,AW⟩)    (j≥2,z≠0).

これは BMJ_gain の係数最適化。DW には基底状態と空間作用の微分も入る。分母の次段には独立な上界を使える。R の正値は仮定しない。

一方 §3 の φ=cσ と A⁻¹≤tI より、S>0 なら

    Pⱼ,ₓ(z) ≥ S²/(S+13tβ²|z|²).

各 y 辺の勾配二乗和は β²|z|² 以下。各時間リンクには出入り最大6辺が寄与し、各空間辺は両端で2回出る。Cauchy から時間リンク分は 12β²|z|² 以下。S=0 なら P=0。初期で平均して再び Cauchy を使うと、s=Eπ S(V), U=Eπ|V|² に対し 30s²≤s+13tβ²U がこの再帰による合格の必要条件となる。この不等式に失敗しても一般の端点 Fisher 条件そのものは棄却しない。

## 6　中央の一階微分だけから加速度を評価する

中央の V=grad h は −divπ grad h=f を解く。BMJ_weak で同じ発散の場 W₀ があれば U≤E|W₀|²。F=E|∇V|² と置く。中央の角度は単位球、Ric=2g_metric。積分 Bochner により

    F=1−2U+E Hess log π(V,V).

対称な一歩移送核の空間作用の対数を片面全部で Φ と書く。正の基底状態 ψ の固有方程式から ψ(x)=const·exp(Φ(x)/2) Z(x)、Z は §5 の正規化積分、π∝ψ²。よって測地線に沿って二度微分すると

    F=1−2U+E Hess Φ(V,V)−2β E R(V)+2s.

時間面の二次微分と対数分配関数の分散をともに残した。これで F は基底状態の二階微分を直接取らず求められる。空間3次元の一辺は最大4面、各面の二階微分は β 倍の4速度ノルム和の二乗以下なので |Hess Φ(V,V)|≤16β|V|²。絶対値化の前に符号付き和を使う。

左右の全内部補正を中央に条件付けて独立に組み、共通係数15/16を掛けた場を X₀ と書く。BMH_field により X₀ M=(15/16)Vg/d、X₀²M=(15/16)²V(Vg)/d。L=‖dg‖∞, H=‖Hess g‖op,∞, U≤R₀², F≤D₀² なら

    d E|X₀²M| ≤ H U+L√(UF) ≤ H R₀²+L R₀D₀,
    d ‖X₀ M‖₂ ≤ L R₀.

実際 V(Vg)=Hess g(V,V)+dg(∇ᵥV)。BMJ_accel は Cauchy 後の積を評価する。両側残差の条件付き中心化と §3 より負の発散の二乗平均平方根は5/4以下。BLR の K に対し BMJ_cost から

    K ≤ [16(H R₀²+L R₀D₀)+(45/4)L R₀]/d.

この経路には交換子の一様評価も速度の四次モーメントも不要。代わりに同じ g の微分と V の符号付き Bochner 評価が要る。一様性を得るには右辺の実調整列上の制御が必要であり、固定箱の滑らかさだけでは足りない。

## 7　反射表示と極限

BMI_jensen で a≤1/4 の低損失と 31‖Tⁿ f‖²≤1 から G=C₂ₙ−C₄ₙ≥(30/31)(1−31a/30)²ⁿ。後者の予測上界は §3 の端点試験から取り、再帰の入力にしない。定常鎖の時間反射表示で u=Tⁿf, P=Tⁿ。BMJ_reflect より

    ‖u−P²u‖²≤G=⟨u,u−P²u⟩.

‖u‖≤1 と Cauchy から逆に G²≤‖u−P²u‖²。従って同じ反射空間に単一の差観測の正下界がある。BMJ_common は共通列の収束と誤差付き一様強圧性を入力して極限へ移す。全方向で同じ極限状態の存在、実調整列での仮定の成立、非自明な連続極限と正の物理質量ギャップの同時実証は未完了。

## 検算と次段階 BMK

check.py は二次形式の上下界15625例、逆算した観測の判定10000例、Gaussian 鎖5例と二つの制御制限の例を有理数で計算する。実 Wilson 測定値は含まない。

1. 一歩の弱形式を実測度上で閉じ、ゲージ共変なパラメータ族を形式化する。
2. 局所巡回の実効減少と終端時間リンク解放の改善を評価する。
3. 符号付き空間作用・時間面・分散の相殺を β 一様に評価する。
4. 同一の不変観測で三次モーメント判定と物理時間を閉じる。
5. 適合した補正の再帰上界を実 Wilson 核で計算し、誤差込みで1/30を導く。
6. 中央の U,F と観測の微分から絶対値費用を一様に抑える。
7. 差観測の反射ノルム下界を全方向共通の状態と強圧性へ運ぶ。

## Lean と認証

- [p4Q2PZ37BMJ_center](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L71)
- [p4Q2PZ37BMJ_count](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L76)
- [p4Q2PZ37BMJ_dual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L88)
- [p4Q2PZ37BMJ_enclose](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L97)
- [p4Q2PZ37BMJ_solver](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L111)
- [p4Q2PZ37BMJ_residual](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L129)
- [p4Q2PZ37BMJ_mixed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L140)
- [p4Q2PZ37BMJ_reverse](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L145)
- [p4Q2PZ37BMJ_response](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L154)
- [p4Q2PZ37BMJ_weak](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L160)
- [p4Q2PZ37BMJ_accel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L168)
- [p4Q2PZ37BMJ_cost](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L180)
- [p4Q2PZ37BMJ_trial](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L187)
- [p4Q2PZ37BMJ_gain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L202)
- [p4Q2PZ37BMJ_reflect](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L210)
- [p4Q2PZ37BMJ_common](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6cb2bd59acf037e7f831dcc9d2d146d7249e3fd2/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ.lean#L219)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8907) の[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53094949170) で Lean MCP と直接 Lean が成功。公理は Classical.choice, Quot.sound, propext の範囲。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8908) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53096547272) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53097290142) は同じ成果物を再利用し、再ビルドなし。
