# PZ37BIR — 最小輸送費用、移動支持の反復、Wilson閉路の反転

親は BIQ R3 #8556。追加宣言は MGAP4D.MathlibAnalytic.p4Q2PZ37BIR_ に下記接尾辞を付ける。Gibbs測度は反復中に変えない。OS完備化、二格子転送作用素、複素Hamiltonian、スペクトル測度族に変更はない。格子ごとの結果から連続極限の存在、非自明性、正の物理質量ギャップを推論しない。

## 1. cost — 実密度比からの最小費用

固定した連続観測 f に対し、|f(U)−f(V)| を支配して BIL_uniform の輸送不等式を全交換で満たす実数値関数を集める。対角では0、その他では2‖f‖とする関数が候補となる。理由は同一入力で交差係数が消え、三つの非負係数の和が右辺の係数に一致することにある。各点対での下限を取ると観測差による下界が残る。左辺の費用を各々下限に下げ、正の右辺係数で割って全候補について下限を取ると、新たな費用も輸送不等式を満たす。これで最小費用の存在と対角零が得られる。距離の公理や連続性は結論に含めない。

## 2. rate — 正規化後の方向

共通固定元を含まないコンパクトな方向集合 K を使う。非零の射影像を正規化して K に戻せると仮定する。BII_detect の有限検出集合と閾値 ε を用い、BIF_loss により選んだ一射影で二乗ノルムを exp(−ε²) 倍以下にできる。像が零なら正規化しない。BIQ_directions の障害があるため全格子でこの K が存在するとは主張しない。段数と射影語の長さを同一視しない。

## 3. kernel — 連続代表と共通核

局所観測ごとに、各配置 U の十分近くの V に対し、その点対で小さい許容費用を一つずつ与えられればよい。許容性は全交換・全配置対で要求する。費用自体は V や精度に依存してよい。最小費用がすべての上からの評価を引き継ぐので BIQ_transport へ渡せる。BIL_uniform、BIQ_kernel、BIQ_limit、BIP_kernel の経路で共通固定かつ HideE 条件付き期待値零なら零。局所条件は単一の共通費用条件からも従うため、検証方法の変更である。対角零から近傍での小ささは出ない。実交換族で局所条件の実証が残る。直交性や非零相関の消失を付加しない。

## 4. modes — 混合単項式

BIQ_phase の左乗法位相を第一行成分の有限積に適用する。次数 a+n と a（n>0）の列添字を独立に選べる。片方を複素共役にした積の連続性の下で Haar 積分は零。偶数差も含む。同次数の全成分、規格化、完全性、実更新の次数別評価は残る。

## 5. log と orbit — 可変支持での反復

M=∫h²、I=∫ρ(h−h∘T)²/(1+ρ)。BIP_balance と BIO_residual より 0≤I≤2M。M>0 で d=−log(1−I/(4M)) とすると d≥I/(4M)、2(1−exp(−d))M≤I。I>0 なら d>0。M=0 のスカラー版は d=0。軌道版は零時に任意の所定の θ>0 を使える。

許容クラス W の各連続元に対して I≥4θM を与え W に戻る二段更新が一つでもあれば、選択と反復で無限軌道の存在を導く。BIQ_logChain により M(h_N)≤exp(−Nθ)M(h₀)。一段は二射影。選択は非計算的で、実格子でその W と一様 θ を作る問題は残る。正の M では θ≤1/2 なので符号長と同数の段で常に log 6 を賄えるわけではない。

## 6. reverse と budget — 閉路の相殺と残余

長さ k の閉路 U を向きビットで U(j) と U(k−j) に分け、Bool の否定を対合とする。BIP_loop により実 Wilson 重み比の積は双方1。係数を c と −c に取った寄与が厳密に相殺する。符号は係数に由来する。正の Wilson 重み自体は符号反転しない。

初期 M≤1 と上記の更新条件の下、N=⌈(k log 6+δ)/θ⌉₊ を選ぶ。終点作用差が零でも Σd≥k log 6+δ。残余が許容軌道の第 N 段の M で支配されるという仮定から BIQ_signed の費用証人を構成する。実際の展開における符号付け、対合への分解、残余支配は独立の入力である。

## 7. spatial — Yoshida型混合

BIQ_competition に閉路の費用証人を渡す。六方向の決定的復号、有限集合を保つ対合、節点・遠方・近方の評価、並進不変性等の定理文の条件の下で、最終的に RowX≤a C(A+4/m)³ かつ RowX→0。調整Wilson列の無条件評価は残る。

## 証拠

R1 の局所インスタンス名の重複と M>0 の証明を修正した。第9定理で重複した名前と局所測度の誤った添字を修正した。先頭8定理の文は一致し、9件目は訂正を個別に検査した。訂正前の9件を同文認証済みとは扱わない。補助検査 bir.py は二点模型9,801例、閉じた正重み列5,460例、段数108例を確認する。実Wilson配置の標本検査ではない。

- [両runnerと比較](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52119345349)
- [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8559)
- [正式検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52121254253)
- [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52122405254)
- [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/8cf808cf99ca8ac0a71ceee43a33ea8ce4ca66e3/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLeastTransportReversedWilsonLoopsV1_PZ37BIR.lean)
