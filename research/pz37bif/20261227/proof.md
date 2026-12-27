# PZ37BIF R2　有限残差の一様化、適応的な射影反復、逆辺による循環構成

[正式PR #8519](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8519) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/f40ada3ce71a2886d8cb2d0df11519c9991a9cd5/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCompactResidualOrbitCirculationV1_PZ37BIF.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52052411883) ｜ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52053562959) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52054296256)

BIE R3 の記録 769 に16定理を追加し累計785。親 110f6b3a402b0d347fd4fe2f008110bb8fb2cd3b、検証 787ddcaf49ad78ebfe41c6e07c9525e66d8654d8、正式PR先端 f0c0698b0d73af473d06d6c0d98fbb3af6e4a7e4、統合 f40ada3ce71a2886d8cb2d0df11519c9991a9cd5、Lean blob c4175868da975c900d95d631bbdcd182405cceb5。両runner 1000467823 と 1000467822 の比較受領書 17952754511。全16定理で Classical.choice、Quot.sound、propext のみ。

R1 #8517 は両runnerで同一の診断2件。親の局所インスタンス名の重複、三角不等式への引数過多を検出した。R2 #8518 で bifProbability に改名し、dist_triangle からノルム表示へ変換。両方の失敗証拠と16/16同文の修復受領書を確認した。親からの定理拡張は別に記録した。正式PRは Lean 1件のみ。PR検査と完了ステータス、統合予定ツリーと両親、8ファイルの認証差分を照合して統合した。公開は既存成果物の再利用。

## Hilbert 空間での共通核判定

以下の定理名には p4Q2PZ37BIF_ を付ける。親は BIE R3 #8516。P_i は自己共役な実線形射影、K は全 P_i の共通固定空間とする。dense は完備な実 Hilbert 空間で自己共役 Q を用い、次の同値を証明した。

    K ∩ ker Q = {0}  ⇔  ran Q と全 ran(I−P_i) の線形包が稠密

A₀=I−Q, A_{i+1}=P_i として BIE_approx を再利用する。逆向きは cancel により全有限残差と共通固定元の内積が零であることから従う。Q はこの同値に限れば冪等性すら不要。weak は内積で試験した片側の近似で十分なことを示す。kernel は実際の condExpL2 の核で空間可測項を消去し、この条件を適用する。m に BIE_spacetime の σ 代数を使える。共通固定元自身に対する弱い近似の仮定は自明性と同程度に強い。これを無条件の自明性の根拠に使えない。次の課題は局所試験関数を空間可測項と残差で近似する具体的構成。

## 更新後の直交性と散逸

preserve は x∈K⊥ ならどの i でも P_i x∈K⊥ を示す。loss の直交分解と strict により非零なら厳密な減少を与える i が存在する。orbit は各状態に対する選択関数を作り、自然数上の再帰で無限列を得る。actual は同一の DLR 確率測度で BIE_family を使い、可算な GoodV 対合族について実 Wilson 重み比の射影代表と a.e. 不変性に戻す。初回の DD 奇性を再仮定しない。選択は存在証明で、計算可能な探索時間を与えない。観測量の初期直交性が必要。遠方 g を固定する族では g 自身も K に入るので actual の直交性をそのまま非零相関の減衰に使うことはできない。

## 一様化の範囲

cost は K⊥ 内の任意のコンパクト集合 E と ε>0 に対し、BIE_approx の ε/2 近似を有限部分被覆で共通化する。有限辞書 F と C>0 を E 全体に使え、各 x には F の部分集合 S と係数 w が存在して

    ‖x−Σ w_j(g_j−P_{i_j}g_j)‖ < ε,    Σ |w_j| ‖g_j‖ ≤ C.

rate は E が単位球面上の場合、ε=1/2 とし有限個の候補で最大残差が 1/(2C) 以上となることを証明した。従って loss と合わせて二乗ノルムの相対減少は 1/(4C²) 以上。正規化した更新軌道がこの集合内に留まる保証と、格子をまたぐ共通定数の導出は残る。BIE_finite の有限支持障害と両立する。

## 逆向き辺の比較重みと Yoshida 型評価

cycle では同一面で端点を逆転する添字対合 R を仮定し、v_l=(w_l+w_{R l})/2 と構成する。有限和の添字変換で全節点の純流束が零。flux は BIE_flux から

    Σ_z |Flux(w,z)| ≤ Σ_l |w_l−w_{R l}|

を得る。near は β≥1、平行移動不変 DLR、時間面の条件で BID_flux を使う。表示誤差の絶対値総和と逆辺差総和 × 256(4 CN)/β² の合計だけを上から抑えればよい。既知の項別配分や予め選んだ循環解は不要。

adapt は遠方 g を固定する有効な一候補で、各段 r 倍の残差二乗平均と次段の許容性を仮定し、BHZ_pairing により相関保存と exp(−rk) 減衰を得る。spatial は r=12ma と BIE_far、BHI_far、BGF_tail、BHD_row を再利用し、上の近傍総予算の下で最終的に RowX ≤ a C (A+2/(m/2))³ と RowX→0 を示す。実列での逆辺対合を伴う表示、総予算、遠方の許容性・検出率・距離等の仮定を解消する必要がある。一般 DLR や固定強結合から調整列へ外挿していない。OS 構成、転送作用素、Hamiltonian、スペクトル測度族を変更していない。交換回数は熱浴時間・物理時間と異なる。連続極限と物理質量ギャップは未証明。

## 有限検算

bif.py は有理数4点モデルで14,516回の非零更新、逆辺・自己ループ付きグラフで2,187通りの符号付き重みを検査。正の上界で等号972通り。実 Wilson 列への数値的証拠には含めない。
