# PZ37BIG R2　局所試験関数、累積散逸、六方向の集約流束

[正式PR #8522](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8522) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/6aad2ab07904e85a2044cd9922232a69f3872bef/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLocalWordMovingDivergenceV1_PZ37BIG.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52056931506) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52058208032) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52058881545)

BIF R2 #8519 の記録785に16定理追加、累計801。親 f40ada3ce71a2886d8cb2d0df11519c9991a9cd5、検証 2780c20672163ab110375ca1df9ad0ce065493ad、正式先端 5bd3968a1fe912faf6849f26d6e35d06dd7bd65e、正本 6aad2ab07904e85a2044cd9922232a69f3872bef、Lean blob 8c038699d20773ce78eaf3c58ad1f92e5ee9cf54。比較受領書 17955820237、runner 1000467897 と 1000467898。全16定理で Classical.choice、Quot.sound、propext のみ。

R1 #8520 は両runnerで同一の診断。compact の未使用の内積空間インスタンスと reverse の未展開の関数適用で停止。R2 #8521 では omit で不要なセクション仮定を除き、change で転置成分を展開した。修復受領書の16/16は theorem から始まる宣言文の比較。compact はセクション由来の仮定を一つ減らしたため、精緻化後の完全な型の同一性までは主張しない。親からの追加と同数修復を区別して記録した。正式PRの適用対象検査と完了ステータス、両親と統合予定ツリー、8件の差分、認証版との一致を確認して統合。公開は再ビルドを伴わない受領書を確認した。

## 局所試験関数と共通不変核

定理名の接頭辞は p4Q2PZ37BIG_。local は BBW_uniform と ContinuousMap.toLp_denseRange を合成する。任意の確率測度 μ と x∈L²(μ)、ε>0 に対し有限辺集合に依存する連続 f を ‖x−f‖<ε となるように取れる。強結合仮定を使わない。

word は任意の有限語 L の射影合成 W に対し f−Wf を、語長と同数の実際の中間残差の和に展開する。List.foldr なので右端を先に作用させる。pair と distance によれば全射影の共通固定元 x と x に直交する y について

    ⟪x,Wf⟫=⟪x,f⟫,    ‖x‖ ≤ ‖x−f‖ + ‖Wf−y‖.

obstruction は Q=condExpL2 の核に非零の共通固定元 x があれば、一つの局所 f を選んで全有限語 W と全空間可測 y に対し ‖Wf−y‖>‖x‖−ε とできることを示す。kernel はその対偶を定量化した。各局所 f である有限語と空間可測 y が ‖Wf−y‖≤‖f‖/2 を満たせば共通不変核は零。語長や支持は f に依存してよい。actual は BIE_family によって同一 DLR 測度に対する GoodV 対合族の Wilson 重み付き射影と a.e. 不変性に戻す。空間辺 σ 代数には BIE_spacetime が使える。全平行移動交換族について半減する語の構成は残る。BIE_finite と両立し、全 L² の無条件の自明性は主張しない。

## 正規化軌道の一様化

compact は各精度で全項を一つのコンパクト集合に近づけられるとき、全有界性と完備性から軌道閉包のコンパクト性を導く。window は単位ノルム列の場合に各精度で有限次元の共通近似部分空間を与えればよいことを半径2の閉球で証明。逆に相対コンパクトな集合の有限ネットの線形包がそのような部分空間になる。ここで Lean 化したのは十分性。有限個の辺に依存するだけでは群値変数の関数空間は有限次元にならない。

rate は正規化軌道が共通固定空間に直交し相対コンパクトなら、閉包にも単位性・直交性が移り、BIF_rate により有限候補 D と全段共通 C>0 が存在し、各 n に i∈D で 1≤2C‖xₙ−Pᵢxₙ‖ となることを示す。実軌道での近似部分空間の構成や格子一様の定数は別課題。

## 移動支持での累積散逸

move は各段の許容状態から遠方 g を固定する交換を選び、BHZ_pairing の相関保存と二乗ノルム分解から

    E[fₖg]=E[f₀g],    E[fₖ²]≤exp(−Σ_{j<k} rⱼ) E[f₀²]

を証明する。rⱼ はその段の射影残差二乗平均の相対下界。各段共通の正の下界は不要。budget は α+V(j+1)≤rⱼ+V(j) なら αk+V(k)≤Σrⱼ+V(0) と示す。V(k)≥V(0) なら平均率 α が確保できる。実調整列での生成・許容性と累積下界は仮定。g 自身を共通固定元にしたまま直交性を課すと初期相関は零になるため、rate を非零相関へ無条件には適用していない。

## 逆辺を持たない入力と実 Wilson 評価

reverse は六方向の全順序対に (u,v)↦(v,u) を取り、行列とその転置の平均の発散が零であることを示す。flux では BHI_incidence を使い面 q ごとの MatrixI に適用。重複は加算し欠けた逆辺は空の寄与として扱う。元の添字に逆辺対合を仮定しない。元の有限集合上の対合が存在するという結論でもない。

    Σ_z |Flux(z)| ≤ D,    D = Σ_{(q,u)∈Nodes} Σ_v |M_q(u,v)−M_q(v,u)|.

near は平行移動不変 DLR、β≥1、時間面に対する BID_flux と BID_budget を使う。実ブロックと目標 X の差の絶対値が A/2 以下、512(4 CN)D≤β² A なら |X|≤A。これは総和後の符号付き表示誤差で、各項の絶対値の和とは異なる。

spatial は近傍で A=a C DecayX、遠方で Σrⱼ≥12ma k とし、BIE_far、BHI_far、BGF_tail、BHD_row に戻して最終的に RowX≤a C (A₀+2/(m/2))³ および RowX→0 を得る。実列での近傍表示・費用、遠方の距離・初期二乗平均・支持生成・累積下界等が残る。一般 DLR と固定強結合と調整列を区別し、OS 完備化、転送作用素、Hamiltonian、スペクトル測度族を変更していない。交換段数を物理時間とは解釈しない。無条件の O(a)、連続極限、非自明性、物理質量ギャップは未証明。

## 有限検算

big.py は有理数の有限射影列 2,592 件、6方向に重複辺・片向き辺・自己ループを含む符号付き重み 19,683 件を検査。発散上界の正の等号は4,230件、粗い 2Σ|w| より行列差の費用が小さいものは16,038件。実 Wilson 列の実験には数えない。
