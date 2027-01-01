# BMN　同一観測の途中応答、低損失の障害と空間作用の累積和

[BMM の記法と証拠](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c6a0be66aadb4463589a9d00d07b022a3f035843/research/pz37bmm/20270101/proof.md) を引き継ぐ。時間格子幅 a、速度料金 1/t、正方向を区別する空間周期≥2 の有限箱を用いる。定常可逆な Wilson 鎖 T、滑らかな正の基底状態と積分可能な試験場を前提とする。BMN_ は MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_ の略。Lean が検査するのは各宣言に明記した部分であり、格子からの測度・微分の同定は紙上で扱う。

## 1　二段条件付き測度

BMM_bridge の二段密度で中間の基底状態が消える。同じ頂点の同軸二辺を選び、それら以外の変数を固定する。周期2でも別の正方向辺であり同じ面に入らない。一辺を含む各面は単位四元数の左乗・右乗・共役でその辺の実線形汎関数になる。中間の空間四面と時間二面から、二辺の条件付き密度は Haar 積に関して定数倍の

    a(u)b(v) = exp〈d,u〉 exp〈e,v〉,    |d|,|e|≤6β

となる。連続正密度のコンパクト群積分なので分母は有限正。BMN_normalize と BMN_center は積試験の規格化と片側中心化による交差消失を証明する。四元数の成分ごとに適用すると、残り s と二つの中心化寄与 u,v が直交し、BMN_parallel から両辺の二乗寄与を加えられる。BMM_incidence, BMM_gain と合わせると、BML の一辺射影評価、三色逆評価、速度料金条件の下で 4/1575 の利得を使える。未来を用いるのは平均の計算だけである。固定した出力配置では BML の平行辺の相殺例が残る。

## 2　具体的な観測の除外と必要支持数（紙上）

g₀ は一つの空間プラケットの規格化実トレースから定常平均を引いたものとする。局所ゲージ変換の下でループ積が共役で変わるためトレースは不変。四辺が異なるので単位球の積計量で勾配ノルム≤2、Hessian 作用素ノルム≤4。後者は積測地線の二階微分が四辺の速さの和の二乗以下であることによる。

傾斜軸成分を X とし、横の一成分の分散 z、軸分散 v とする。球面 S³ の Haar に指数傾斜 exp(κX) を掛ける。球面上の部分積分を横座標の二乗に適用すると 1=4z+κ E[X Y²]≤(4+κ)z。X の傾斜付き生成作用素は −3X+κ(1−X²)。従って 3z=E(1−X²)=Cov(X,3X−κ(1−X²))≤(3+2κ)v。最後は独立コピーを使った差積と Lipschitz 評価。BMG_axis より全単位方向の分散は

    v* = 3/((4+6β)(3+12β))

以上。次時刻の一辺を残し、その外の配置と時間リンク、さらに次の層を条件付ける。面観測はその辺の単位線形汎関数なので Var(g₀(X₁)|X₀) の期待値も v* 以上。定常性から

    v* ≤ E Var(g₀(X₁)|X₀) = ‖g₀‖²−‖Tg₀‖²
       ≤ 2〈g₀,(I−T)g₀〉 ≤ 2a‖g₀‖² ≤ 2a.

最後の低損失は B=(I−T)/a と BMM_same の収縮入力から得る。より一般に BML の低損失モーメント条件からも m₂≤m₀ と Cauchy で m₁≤m₀。従って 2a(4+6β)(3+12β)<3 ではこの未平滑化観測は不合格である。

各面に他の選択面に属さない一辺があり、選んだ辺同士がいかなる作用面も共有しない族では同じ条件付けで独立になる。g=Σ c_j g_j に対し

    v* Σ c_j² ≤ 2a Var(g) ≤ 2a (Σ |c_j|)².

非零係数に必要な有効支持数は (Σ|c_j|)²/Σc_j² ≥ v*/(2a)。例えば a=10⁻⁴、β=3 では少なくとも18面。さらに共分散行列の最大固有値自体が v*/(2a) 以上でなければならない。面数の増加だけでは解決しない。選択辺が同じ作用面に入る場合や T で平滑化した後に一辺線形性を失う場合はこの除外を流用しない。

## 3　平滑化と同一観測の試験

次候補は g=T^ℓ g₀。T がゲージ不変部分空間を保存する場合、この g は不変で平均零。BMN_filter は同一 g の一次・二次有限差分

    ‖g−Tg‖≤a‖g‖,    ‖g−2Tg+T²g‖≤a‖g−Tg‖

を BMM_same へ移し、低損失・応答・微分予算を得る。規格化 d=‖g+Bg‖、f=(g+Bg)/d、M=g/d。d>0 には g≠0 が必要。自己共役性で各ノルム二乗は g₀ の 2ℓ から 2ℓ+4 までの相関で評価可能。微分予算は同じ ℓ で検査する。固有値 λ<1−a の単一固有モードは平滑化で規格化後の損失を改善できない。適切な ℓ の存在は未証明。

### 負のスペクトルを含む場合の観測構成（紙上）

T^ℓ では −1 付近の成分が残るので、S=(I+T)/2、g=S^ℓ g₀ も選択できる。‖g₀‖=1 に規格化し、B のスペクトル変数 x∈[0,2/a] に対して 0<δ<θ<1 の帯域 [δ,θ] に重み w>0 がある場合を考える。0<a≤1、σ=a+2 log(1−aθ/2)>0 とし

    ℓ a≥4,    ℓ σ≥log(1/(w δ²(1−θ²)))

とすれば、BMN_filter の両差分条件が成り立つ。実際、x≥1 の領域では x⁴(1−ax/2)^{2ℓ} ≤ x⁴ exp(−ℓ a x) ≤ exp(−ℓ a)。最後は単調減少から従う。x²−1 と x²(x²−1) の正部分はともに x⁴ 以下。帯域内では負側の寄与の絶対値がいずれも w δ²(1−θ²)(1−aθ/2)^{2ℓ} 以上となる。規格化前ノルムも √w(1−aθ/2)^ℓ 以上。σ>0 は固定 θ<1 で十分小さい a に対して成立する。

帯域仮定の独立な有限検査には、例えば r≥0 に対して

    b_r=〈g₀,(B−δI)(θI−B) S^{2r} g₀〉

を使える。帯域外で被積分関数は非正、帯域内で (θ−δ)²/4 以下。従って b_r>0 なら w≥4 b_r/(θ−δ)²。この量は次数 2r+2 までの有限相関の線形結合である。実調整列における b_r の正値は未証明。目的の長時間 Gram 下界を仮定して b_r を供給しない。ℓ の選択後に同じ g の微分評価と料金制約を再計算する必要がある。

検算では a=1/10、帯域 [1/4,3/4]、x=1/2,2,20 に重み 1/4,1/2,1/4 の三点例を使った。b₂₀<0 で検出できず、b₅₀>0 で検出する。ℓ=400 の S 平滑化は両差分条件を満たす。T のみでは −1 成分が残る。この例は負の判定を帯域不存在と解釈できないことも示す。Wilson 実測ではない。

## 4　全層速度仮定を外す必要条件

同じ勾配場 V、片側の実行場 z_j、全片側残差 e を固定する。部分積分の符号を

    c_j=E[f(X₀)M(X_j)]=E〈z_j,∇M(X_j)〉−E[e M(X_j)]

と取る。実際、初期分布を除いた経路条件付き密度の負の対数微分と未来変数の負の重み付き発散を加えた e は始点条件付き平均零。初期の −divπ V=f と各場の部分積分で上式が出る。料金を加えた同じ実行費用が 1/30 以下の場合を検討する。端点 Fisher の上界だけからこの入力は得られない。

M−TM=a(f−M)、‖M‖²≤〈f,M〉、〈f,M〉≥1/2、‖f‖=1 より ‖M‖≤1、‖f−M‖≤1。BMN_drift, BMN_average で c_j≥1/2−ja と平均 c≥1/2−(m+1)a/2 を得る。1≤m≤n−1、(m+1)a≤1/5 とし、独立一様な J∈{1,…,m} を導入する。J は検査用で制御場を変更しない。

    Y=M(X_J)−c f(X₀),   z=√(m/t) z_J,   G=√(t/m) ∇M(X_J).

BMN_variance より ‖Y‖²≤1−c²。共通の L² 内積を用いれば c=〈z,G〉−〈e,Y〉、30(‖e‖²+‖z‖²)≤1。BMN_test は ‖30b e+Y‖² と ‖30b z−G‖² の和から 62bc−31b²−1≤‖G‖² を得る。b=2/5、Λ=‖dg‖∞/d で BMN_fee により

    t Λ² ≥ 99m/25.

BMN_speed をスケール前の速度に使えば Λ² E|z_J|²≥1/25。前回の全層一様速度の仮定は不要。a→0 で BMM の物理時間下限により m=⌊1/(5a)⌋−1 がやがて選べる。従って liminf a t Λ²≥99/125。Λ が発散する場合には t 単独の下界に置き換えない。これは棄却検査専用で、以降の十分条件への入力に使わない。

### スペクトル測度を用いた強化（紙上のみ）

G のノルム計算では定常性だけで ‖G‖²=(t/m)Λ₂²、Λ₂²=Eπ|∇M|² とできる。さらに f の確率スペクトル測度において x=(1−λ)/a≥0、E x≤1、M の乗数は 1/(1+x)。j≥1、0<a<1 で関数

    φ_j(x)=max(1−ax,0)^j/(1+x)

は非負、減少、凸である。積の二階微分の各項が非負、切断点で右微分は左微分以上だからである。λ<0 の寄与は負でも −a/(1+a) 以上。従って T の正値性を追加せず

    c_j ≥ E φ_j(x)−a/(1+a) ≥ (1−a)^j/2−a/(1+a).

時刻平均を取って BMN_test で b=c とすれば tΛ₂²≥m(31c²−1)。m=⌊τ/a⌋、0<τ<log(31)/2 と取れる列では c の下極限は (1−exp(−τ))/(2τ) 以上。特に τ=4/5 で

    liminf a t Λ₂² ≥ 155(1−exp(−4/5))²/16−4/5 ≈ 2.13762.

この紙上強化には低損失とスペクトル表示を使う。有限 a で小さい格子幅の極限定数をそのまま使わない。上限 Λ₂≤L₀ が独立に分かっていれば、t を小さくして近似残差の費用を抑える方策には下限が生じる。十分条件側では t|ρ|² の見積もりを改善するか、全 n 段の平均残差二乗を a² に比べて小さくすることが課題となる。

## 5　独立な上界を与える直線減衰

同じ中央速度を各層で時間リンクの共役で運ぶ。共役と左右乗法が等長なので、振幅をまだ掛けない速度二乗平均は全段 U。α_i=1−i/n とし α₀=1、α_n=0 とする。h_i は log Z の方向 Hessian、p_i は空間対数作用の方向 Hessian、c_i は整列した時間項の方向曲率、いずれも振幅を掛ける前の期待値。s_i を始点スコア、w_i を整列出力場の負の発散とし、J_i=‖α_i s_i+α_{i+1} w_i‖²。条件付き平均零と過去への適合性により異なる段の交差は消える。BMK_cancel と同じ Ward 等式を使う。

    H_i=h₀−Σ_{j=1}^i p_j,    V_i=α_i²(h_i−H_i).
    J_i+V_{i+1}=V_i+c_i/n²+(α_i²−α_{i+1}²)H_i.

BMN_transport, BMN_abel で V₀=V_n=0 を使うと、試行費用 P は次の形になる。

    A=Σ (α_i²−α_{i+1}²) H_i,  D=Σ [c_i/n²+(U/t)α_{i+1}²],  P=A+D.

A は符号を保持した累積値の凸結合。各 p_i の絶対値和を要求しない。BMN_taper, BMN_tariff, BMN_envelope で c_i≤βU、Σα_{i+1}²=(n−1)(2n−1)/(6n) より D≤βU/n+Un/(3t)。D≥0 は別条件であり c_i の符号を仮定なく固定しない。一般には D≥−βU/n として次節の Δ に βU/n を加算すればよい。

## 6　実行費用の両側と絶対値費用

直線試行の終端直前の速度二乗平均は Z=U/n²。最後だけ BMM_gain で補正する場合、旧終端の費用 S_{n−1}/n² を超えて減らせない。ここで S_{n−1} は振幅1の無補正スコア二乗。従って厳密な終端のみの変更では

    4Z/1575 ≤ P−Q ≤ S_{n−1}/n².

特にこの利得だけでは U が有界で n→∞ のとき固定された超過を消せない。一般の近似行列制御では BMN_matrix が試行に対する一段超過を真の残差二乗/強圧定数以下にする。各段で新しい後続価値を共通にして旧入力分布上で望遠和を取ると、始点に戻す誤差 ε はその和と保証付き積分誤差で抑えられる。逆側の差の上界 Δ は別途必要である。新旧を交換し旧後続価値で新入力分布上の旧試行残差を使うと、同一の二次制御クラスでは逆側にも BMN_matrix が使える。終端のクラス変更分は別計上する。

BMN_joint の十分条件は

    A+βU/n+Un/(3t)+ε ≤ 1/30+4Z/1575,
    p₀+2(h₀−A)+2Δ ≤ K,   P−Q≤Δ,   D≥0.

このとき射影 I≤Q により 30I≤1、30Q≤1、p₀−2(Q−h₀)≤K。BMK_cost に同じ Q と q=Q−h₀ を渡せる。D の下界が −βU/n の場合には A を A−βU/n、D を D+βU/n に移し上側予算もその分調整する。前節と異なる制御で得た q を代入してはならない。真の ε、Δ、A と微分定数の一様性は未解決。

## 7　四方向の共通空間

同一反射 Hilbert 空間で四方向の差観測 x_i が一つの y に対し ‖x_i−y‖²≤r、‖x_i‖²≥g を満たせば BMN_orbit と BMM_axes により ‖Σx_i‖²≥16g−24r。r<2g/3 なら正。四方向が別々の空間にある場合や符号を無視して近さを定義した場合には適用できない。例えば x,−x,x,−x は同じノルムで和が零。BMM_limit の適用には同一実現、一様強圧性、極限の存在がなお必要である。

独立検算 check.py は有理数の恒等式と境界例。Wilson 調整列の実測ではない。次は一次・二次有限差分と傾斜の同時評価、A の上側と空間作用の重み付き和の上側、同じ後続価値での両方向残差、共通反射状態を構成する。

## Lean 宣言と証拠

- [p4Q2PZ37BMN_normalize](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L71)
- [p4Q2PZ37BMN_center](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L80)
- [p4Q2PZ37BMN_parallel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L86)
- [p4Q2PZ37BMN_drift](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L99)
- [p4Q2PZ37BMN_average](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L123)
- [p4Q2PZ37BMN_variance](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L132)
- [p4Q2PZ37BMN_test](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L140)
- [p4Q2PZ37BMN_fee](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L153)
- [p4Q2PZ37BMN_speed](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L160)
- [p4Q2PZ37BMN_transport](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L174)
- [p4Q2PZ37BMN_abel](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L182)
- [p4Q2PZ37BMN_taper](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L192)
- [p4Q2PZ37BMN_tariff](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L206)
- [p4Q2PZ37BMN_envelope](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L223)
- [p4Q2PZ37BMN_joint](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L239)
- [p4Q2PZ37BMN_matrix](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L250)
- [p4Q2PZ37BMN_orbit](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L260)
- [p4Q2PZ37BMN_filter](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/90c51cf7232b4d4132895decfd1cb044a3f5e6d7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN.lean#L275)

[二つの独立実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53115440090) ・ [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8921) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/53117177693)
