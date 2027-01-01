# BME　始点を保持した条件付き速度と逆数和

[前段 BMD](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/812d5a85cc3603ecd30b86aa66859daa508196b5/research/pz37bmd/20270101/proof.md) の有限周期箱、単位四元数、正の滑らかな基底状態と規格化を使う。実核上の解析は紙上。Lean の対象は末尾に示す。

## 1　ゲージと試験空間

空間配置群を SU(2) の辺積、ゲージ群を頂点積とする。時間リンクを終点に吸収した核 q の対数密度は βΣ⟨xₑ,yₑ⟩+log b₀(y)−log Z(x)。b₀ は不変である。Haar による反転と積の変数変換からゲージ平均 P は自己随伴な冪等作用素で T_p=T_qP=PT_q。p は元の時間リンク積分後の核。Bₓv=−∂ᵥlog qₓ、Fₓ=Bₓ*Bₓ。q 上では

    Bₓv=−β Σ⟨vₑ,Yₑ−EₓYₑ⟩.

p 上ではこれを始点とゲージ変換後の終点で条件付ける。積分の微分は固定箱のコンパクト性と滑らかさによる。pₓ は始点のゲージ変換に不変なので、垂直方向は Bᵖ の核。p のみで更新する場合は点ごとの垂直成分を落とせる。安定化群が変わる点で水平射影の滑らかさまでは主張しない。以下、途中は q で計算し最後に独立な Haar 変換で Z を作る。ゲージ不変 f の一歩損失は p と一致する。p の縮小を q の全方向に流用しない。

平均零・分散1の滑らかな不変 f を一つ固定し、−divπ V=f。始点 X₀ と現在 Xᵢ を保持する。端点スコア h=−∂_{V(X₀)}log pⁿ(X₀,Z)。条件付きの微分では X₀ に依存する試験関数の引数のうち、パラメータとしての始点は凍結する。

## 2　非有界発散と圧縮

Dₓ=−div_{qₓ} とし、DₓUₓv=−Bₓv を解く。符号は BMD の実速度 −w に合わせた。平均零 H¹ を勾配ノルムで完備化する。qₓ は固定箱で Haar と上下比較できるので Poincaré 不等式から連続汎関数 l(φ)=−Eₓ[(Bₓv)φ] を得る。Riesz 代表 ψ に対し Uₓv=grad ψ とすれば、すべての滑らかな試験に対する弱等式から grad ψ は発散の最大 L² 定義域に入り、指定した発散を持つ。勾配の閉包と零発散場の直交性が最小性を与える。これは BME_weak の適用箇所。D を L² 全域で有界とはしない。固定箱で定数の自由度を平均零で除くと、BMD の楕円正則性と共変性を再利用できる。

    u₀=V(X₀),   wᵢ₊₁=U_{Xᵢ}(Xᵢ₊₁)uᵢ,
    uᵢ₊₁=E[wᵢ₊₁ | X₀,Xᵢ₊₁],   zᵢ=B_{Xᵢ}uᵢ(Xᵢ₊₁).

左自明化で同じ終点の接空間内を平均する。初期の流束の作用を保存する理由は任意の凍結試験 φ に対し

    E[uᵢ₊₁·grad φ(Xᵢ₊₁)|X₀]
      = −E[zᵢ φ(Xᵢ₊₁)|X₀]
      = E[uᵢ·grad T_q φ(Xᵢ)|X₀].

最初の等式は条件付き平均と弱発散、次は核の微分。未来の試験を T_q で順に戻すと、すべての i<n で E[zᵢ|X₀,Z]=h。最終試験では P を作用させる。異なる zᵢ はマルチンゲール差で直交。この導出に pⁿ のスコアの大きさは不要。圧縮後は個別の経路上で Dₓuᵢ₊₁=−Bₓuᵢ とは言えず、BMD の経路発散公式をそのまま使わない。

**反例。** 実定常 Gaussian AR(1)、0<ρ<1 で V(x)=x/√2, f=(x²−1)/√2。w₁=ρX₀/√2 を X₁ だけで平均すると ρ²X₁/√2。φ(y)=y に対し始点を固定した勾配試験の値は ρX₀/√2 から ρ³X₀/√2 に変わる。無条件平均では差が消える。X₀ を保持する必要がある。

## 3　到達する方向だけの増幅率

Jᵢ=E‖uᵢ‖²_{F(Xᵢ)}, Sᵢ=E|uᵢ|²。次の独立な遷移を使って B を適用すると B uᵢ₊₁ は B wᵢ₊₁ の (X₀,Xᵢ₊₁,Xᵢ₊₂) 条件付き平均。従って

    Jᵢ₊₁ = E⟨uᵢ,(ℒF)_{Xᵢ}uᵢ⟩ − E‖wᵢ₊₁−uᵢ₊₁‖²_{F(Xᵢ₊₁)},
    Sᵢ₊₁ = E⟨uᵢ,G_{Xᵢ}uᵢ⟩ − E|wᵢ₊₁−uᵢ₊₁|².

ここで ℒF=Eₓ U*F(Y)U、G=EₓU*U。Jᵢ>0 では第一式の右辺を Jᵢ で割ったものが実際の一段増幅率。二つ目の負項は同じ (X₀,Xᵢ₊₁) の下で独立に引いた二本の過去から得た w,w' の差の二乗平均の半分でもある。改善幅はこの条件付き分散であり、一律の正の改善を仮定しない。Jᵢ=0 なら zᵢ=0 a.s. より h=0。直交方向だけが膨張する行列 diag(1,10) と初期速度 (1,0) では二乗最悪値100に対し実増幅は1。逆に到達分布が膨張軸に乗れば最悪値が実現する。

上界 gᵢ を得る際は正項の上界と分散の下界が必要。条件付き平均の近似値を差し引いた二乗は通常分散の上界なので、そのまま減算するのは誤り。任意の平均零の条件付き対照 d に対して E‖w−u‖²_F≥2E⟨w,Fd⟩−E‖d‖²_F を用いれば下界が得られる。二本の過去を用いる等式も同様に長時間相関の結論を要しない。

## 4　端点・一歩損失・整数時間を同じ観測で検査する

Rₙ=Σ_{i<n} 1/Jᵢ とし正の段のみの場合を先に扱う。S=Σ zᵢ/Jᵢ は ‖S‖²=Rₙ, ⟨S,h⟩=Rₙ‖h‖² なので

    Rₙ² Iₙ + ‖S−Rₙh‖² = Rₙ.

Rₙ≥30 で十分。零段があると h=0 であり、逆数を無限大と定義する必要はない。逆数和が小さいときは上界が不足するだけである。BMB_resistance の最適配分を圧縮スコアに適用した。C₀≥J₀, Cᵢ₊₁=gᵢCᵢ とすれば Σ 1/Cᵢ で下から評価できる。BME_joint の型では最終使用段の一つ先も評価するため、必要なら最後の倍率だけは任意の有限上界を置く。和には使わない。

**時間の選択。** k,a>0。5ka≤1 なら n=floor(1/(5ka))≥1 は予算内最大の整数。始点・更新を全段で固定すると逆数和は増加するのでこの n を検査すればよい。丸めで十分条件を強めすぎない。BLV_window の半幅選択と両立する。Cᵢ≤M/a なら 30M≤na が十分。より柔軟には C₀≤M/a, gᵢ>0 で累積対数利得の平均 L=Σ_{i<n}Σ_{j<i}log(gⱼ)/n と置くと Jensen により Rₙ≥na exp(−L)/M。30M exp(L)≤na が十分で、最悪の一段を全段に掛けなくてよい。

**一歩の流束検査。** 始点の発散により ⟨f,Tf⟩=−E[z₀ f(X₁)]。従って E[z₀ f(X₁)]≤a−1 は低損失と同値。これを単に仮定して低損失の独立導出とはしない。以下の群論的な十分検査でこの仮定を置き換えられる。

長さ ℓ の閉路 γ の正規化指標 W=Re ∏ xₑ^{±1} とし、σ²=Varπ W>0、f=(W−πW)/σ。SU(2) の左右乗算と反転は実4次元の単位球上の等長写像。積の差の望遠展開と Cauchy–Schwarz により

    1−⟨f,Tf⟩ ≤ ℓ Σ_{e∈γ} E[1−Re(Xₑ Yₑ⁻¹)] / σ².

辺は重複度付きで数える。Y は時間リンクを吸収した配置なので右辺は時間プラケット欠損。p による無整列な単辺差を使わない。右辺≤a は一歩損失を仮定しない判定。σ² が小さいと破綻する。共通の f に対し始点 Poisson 解を固定し、上の Rₙ でも同じ f を使用する。

**共通係数を選ぶ方法。** 中心化不変観測の正規直交族 fⱼ と同じ線形解作用素による Vⱼ を選ぶ。§2 の平均は観測に依存しない経路測度で行うので uᵢ,zᵢ は初速度に線形。Aⱼₖ=⟨fⱼ,(I−T)fₖ⟩, Hᵢⱼₖ=E[zᵢⱼ zᵢₖ] を作る。A は可逆性により対称。Δₙ を確率単体とすると、この族での圧縮試行の同時達成条件は

    min_{d∈Δₙ} min_{X≥0, tr X=1, tr AX≤a} tr((Σ dᵢ² Hᵢ) X) ≤ 1/30.

空集合なら不成立。固定 d の内側には実対称の階数1最適解がある。階数 r≥2 なら像上の対称摂動は r(r+1)/2≥3 次元、tr と tr A の二条件を保つ非零摂動の両符号で正半定値性が局所的に保たれ極点に反する。X=ccᵀ を戻し BMB の最適配分または零段を用いる。逆向きはその c,d を代入すればよい。全体が凸とは主張しない。内側の A を時間プラケット由来の二次形式上界に置き換えると十分条件となる。異なる i で別の c を選ぶことはできない。例えば diag(0,1),diag(1,0) の両方で 1/4 以下にできる単位ベクトルはない。

実計算で長時間スコアを入力する必要はない。始点 x を固定し、密度 pᵢ とベクトル密度 mᵢ=pᵢuᵢ を q 上で前進させる。

    pᵢ₊₁(y)=∫pᵢ(s)qₛ(y)ds,
    mᵢ₊₁(y)=∫qₛ(y)Uₛ(y)mᵢ(s)ds.

初期は点質量と V(x) 倍の点質量。Jᵢ は i≥1 で ∫ mᵢ*F mᵢ/pᵢ を始点でも平均したもの。この式は正の分母の検証を要する。粗い離散化や有限標本での条件付き平均は厳密な上界を保証しない。各箱で一層核から定まる判定式を得たが、実調整列全体で σ²・Hᵢ・時間プラケット欠損の同時評価は未証明。

## 5　モーメント・微分費用・反射比較

同じ始点を保持した条件付き平均は凸性から E|u|ᵖ≤E|w|ᵖ（p=2,3,4）。四次は 3u⁴+w⁴−4u³w=(w−u)²((w+u)²+2u²) と条件付き試験で証明できる。BME_moment はスカラー版。符号付き三次モーメントの単調性を主張しない。

次の配置 y での条件付き分布を ν(ds)=pᵢ(s)qₛ(y)ds/pᵢ₊₁(y) と書く。終点変数 y について左自明化成分の方向微分は

    ∂uᵢ₊₁ = Eν ∂w + Eν[(w−uᵢ₊₁)(∂log qₛ(y)−Eν ∂log qₛ(y))].

q の終点対数微分のうち b₀(y) 項は中心化で消える。固定の単位方向 d なら二項目の二乗は Varν(w) β² Varν(Σ⟨sₑ,dₑ⟩) 以下。d が y に依存する場合も各 y で評価できる。d が過去履歴に依存するときは行列として微分してから作用させる。始点 x の微分では ∂log pᵢ(s) が残り、これを欠落させない。分散利得が大きくても微分費用が小さいとは限らない。さらに圧縮した増分は弱試験で同じ端点に射影されるだけなので、経路の実発散を要する加速度・絶対値費用には別途内部発散の復元が必要。

具体的には増分の加重和 S/Rₙ と同じ始点での未圧縮な BMB 試行スコアとの差は端点条件付き平均零。内部経路の条件付き密度で §2 の平均零 Poisson 問題を解けば任意の固定箱と有限 n でこの差を発散として補正できる。始点と終端の速度は変わらない。両側は始点を条件に別々に補正する。弱解の存在から一様な内部微分費用は得られない。n=1 は差零。速度の最適化と復元後の加速度費用を同一視しない。

BME_overlap は BMD_compare を二つの同じ Hilbert 表示上の比較に適用し、m‖u‖²≤‖w‖² から m‖v‖²≤‖z‖²+2mCδ+2Dε を導く。固定 j でこの誤差が消えれば BMC_transfer の比較仮定となる。共通反射状態の構成と稠密部分の全方向で同一の m を取る課題が残る。非自明な連続極限と正の物理質量ギャップの同時証明は未完了。

## 6　密度の小さな領域での上界証明

pᵢ の一律な正下界を使うと体積依存が生じやすい。密度の比を計算せずに、任意の有限個の過去の対照を使って上界を得る方法がある。未圧縮の経路速度 vᵢ=Uᵢ₋₁…U₀V を取り、rᵢ=B_{Xᵢ}vᵢ(Xᵢ₊₁) とする。Markov 性と U の線形性により逐次圧縮と最後の一回の圧縮は一致し、zᵢ=E[rᵢ|X₀,Xᵢ,Xᵢ₊₁]。内部時刻 0<j<i で局所二段の条件付き密度

    q_{Xⱼ₋₁}(s) qₛ(Xⱼ₊₁) / ∫q_{Xⱼ₋₁}(t)qₜ(Xⱼ₊₁)dt

を使う。任意の過去関数 aⱼ からこの一変数条件付き平均を引いた dⱼ は、当該中間時刻以外をすべて固定した条件で平均零。さらに部分的な条件 (X₀,Xᵢ,Xᵢ₊₁) でも平均零。従って

    Jᵢ ≤ E(rᵢ−Σ cⱼ dⱼ)².

二乗上界を最小化すると Γⱼₖ=E dⱼdₖ, bⱼ=E rᵢdⱼ に対し E rᵢ²−bᵀΓ⁺b を得る。Γ の核は対照の線形結合が零になる方向なので b は像に属する。逆の厳密な計算は不要で、固定係数で十分。異なる j の交差項を省かない。dⱼ を始点ごとの共通係数で全観測成分に線形に適用すれば、§4 の Hᵢ を残差の Gram 上界行列で置き換えられる。aⱼ=rᵢ の単一対照で係数1なら改善は E Var(rᵢ | 他の全時刻)。時間方向の局所更新を使うので長時間混合の仮定を含まない。i=0,1 では内部時刻がなく、補正は空。

この検査は到達分布に沿う一つの具体的な上界であって、全スコアがすでに両端で決まる例では改善は零。対照で修正した各 rᵢ を時刻間で独立や直交と仮定せず、得た上界だけを圧縮済み zᵢ の費用判定に用いる。実 Wilson 列で必要な量の一様評価が残る。

## 7　Lean と独立検算

weak は完備内積空間の連続汎関数の代表。project と reach は自己随伴射影・可換条件のもとでの作用保存と二乗利得。chain, weight, information, budget は凍結試験の継承、直交増分と逆数和。envelope と joint は段別上界の伝播と流束試験・時間条件からの同時評価。order と inverse は BMD の Bellman 作用素に適用する順序帰納と一段の逆数評価。moment はスカラー四次、overlap は反射比較の誤差。群と実測度上で各仮定を満たすこと、変分問題の全域での解、実調整列上の定数はこれらの Lean 宣言に含めていない。

- [p4Q2PZ37BME_weak](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L71)
- [p4Q2PZ37BME_project](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L81)
- [p4Q2PZ37BME_reach](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L87)
- [p4Q2PZ37BME_chain](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L99)
- [p4Q2PZ37BME_weight](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L110)
- [p4Q2PZ37BME_information](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L121)
- [p4Q2PZ37BME_budget](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L140)
- [p4Q2PZ37BME_envelope](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L162)
- [p4Q2PZ37BME_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L174)
- [p4Q2PZ37BME_order](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L196)
- [p4Q2PZ37BME_inverse](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L208)
- [p4Q2PZ37BME_moment](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L215)
- [p4Q2PZ37BME_overlap](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/bedd97bbf858387f02e59c81153981c2e9bb4181/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME.lean#L229)

[診断PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8892) では BMD R1 の参照先を修正。修正前はキャンセル。Lean ソースは不変。[ペア認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53069953561) で Lean MCP と直接 Lean が成功。13宣言の公理は Classical.choice, Quot.sound, propext の範囲。警告・エラー0。[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8893) の[検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53071018241) と統合前12項目に成功。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53071700947) は同じ成果物を再利用し、再ビルドなし。

check.py で SU(2) のゲージ不変性と閉路比較、有限状態の経路総和と前進式・分散、Gaussian 鎖の厳密有理数比較を検算した。有限状態の行列例は実群の弱発散を検証するものではない。

## 8　BMF で独立に閉じるべき箇所

1. 時間リンク吸収と閉路の一歩損失を積 Haar 上で形式化する。
2. 条件付き平均と弱発散の試験関数を結び、始点を保持した速度更新を構成する。
3. 一変数二段橋の対照から始め、複数対照の交差項と残差 Gram 上界を検証する。
4. 同じ不変観測係数で一歩損失と逆数和を同時に評価する。
5. 実調整列のプラケット欠損・閉路分散・時間幅の定数を独立に導出する。
6. 経路スコア復元後の内部 Poisson 場の一様微分費用を比較する。
7. 共通反射表現で全方向の強圧性と非自明な連続極限を検査する。
