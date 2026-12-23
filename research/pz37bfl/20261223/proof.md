# PZ37BFL　物理時間の換算と強結合域での相関消失

## 位置づけ

連続極限研究計画（2026年12月23日）のAとDの規約確認。対象は無限体積先行の SU(2) Wilson 系。既存の BFK_joint に含まれるエントロピー判定は条件付きのまま保持し、非零絶対連続成分や実時間相関の二乗可積分性を仮定しない。

## 一般定理

**scale**　$r>0, a>0$。二格子ステップの物理時間は $2a$ なので
$$\Delta_a=-\log(r)/(2a)=\operatorname{MassY}(r)/a,\qquad
m\le\Delta_a\iff r\le e^{-2am}.$$
$r\le e^{-7/11520}$ なら $\Delta_a\ge(7/23040)/a$。時間の係数2は一度だけ適用する。

**bound**　実内積空間上の正作用素 $T$ のノルムが $e^{-7/11520}$ 以下なら
$$0\le\langle x,T^k x\rangle\le\|x\|^2 e^{-7k/11520}.$$
二段帰納法で両辺から $T$ を一つずつ移して非負性を得る。上限には作用素をベクトルに逐次適用する評価と Cauchy–Schwarz を使う。

**clock・vanish**　$a_n>0$、$a_n\to0$、$2a_n k_n\to t>0$ なら $k_n\to\infty$。固定した自然数 $N$ について $2a_nN\to0$ と比較する。$q_n\le B$ と $0\le c_n\le q_ne^{-7k_n/11520}$ から $c_n\to0$。従ってある $\varepsilon>0$ による最終的な一様下界は存在しない。

## 固定強結合への適用

**joint・sequence**　各 $n$ で $0<|\beta_n|\le1/6912$ を許す。BFK_joint の同じ Gibbs 測度、OS 完備化、真空直交空間上の $B_n$、$T_n=B_n^2|_{(\ker B_n^2)^\perp}$、複素 Hamiltonian、局所測度族を保持する。$r_n=\|T_n\|$ とし、同じ証人の励起空間で
$$R_n(q,c)\iff \exists x,\ q=\|x\|^2,\ c=\langle x,T_n^{k_n}x\rangle.$$
この関係の列を構成してから全ての有界な二乗ノルムの列に相関消失を適用する。異なる格子のHilbert空間を同一視する必要はない。物理単位のギャップは正の無限大に発散する。真空項を含む全相関、熱浴時間、物理実時間にはこの結論を適用しない。

## D　規約の照合

固定した親コミットの [エネルギー](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/176b3d93d33dc587017b7e3a84efe433e4782209/MGAP4D/MathlibAnalytic/SpecialUnitaryWilsonPlaquetteEnergy.lean) は $1-\operatorname{Re}\operatorname{Tr}(U)/N$。[AYE](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/176b3d93d33dc587017b7e3a84efe433e4782209/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineIntegerLocalWilsonActionTransportV5_PZ37AYE.lean) は $N=2$ でプラケット和をとり、[AYF](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/176b3d93d33dc587017b7e3a84efe433e4782209/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineIntegerConditionalHaarTransportV5_PZ37AYF.lean) は更新領域に接するプラケット集合の作用に $\exp(-\beta S)$ を用いる。[AYY](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/176b3d93d33dc587017b7e3a84efe433e4782209/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFiniteUpdateInvarianceV5_PZ37AYY.lean) の有限更新核に対する不変性が Law である。係数とトレース規約はソース読解による確認。全宣言の網羅的検索や旧有限体積系列との同一性の認証は未実施。

## 調整したWilson列と極限理論

独立な物理尺度から $a_n$ と $\beta_n$ を同時に決める条件、強結合域を出る列での一様な物理ギャップ、繰り込み済み局所観測量の正時間下界、極限OS空間と生成子の構成は未証明。計画Bの非消滅を目指す場合、ここで扱った強結合域・時間換算・有界ノルムの条件の下では達成できない。全ての連続極限の不可能性は主張しない。

## 修復

R1 は両runnerで3件の診断。対称性の型変換を明示し、作用素の冪の評価をベクトル上の帰納法へ変更し、正の下界との矛盾を同一の添字で示した。R2は6定理文と局所記法を保持。

R2は両runnerのLean MCPに成功した。独立側の直接Leanは3600秒で時間切れとなり、Sandbox側の直接Leanは終了コード0で補題推薦機能にPANICを記録した。R3は同一のLeanソースを保持し直接Leanの制限を5700秒に変更。両runnerの直接Leanは終了コード0で終了し、R1・R2のZIPを修復受領書に照合した。

**未解消のログ事象**　R3の両方のdirect.logと正式lean-fast.logにそれぞれ1回、Lean.LibrarySuggestions.SymbolFrequency の whnf が200000 heartbeatsに達したPANICがある。直接ログでは6件の公理表示後に出力された。標準CIは成功し、ソース・公理・ビルド出力を照合した。補題推薦用の索引生成の正常完了は主張しない。制限の無効化、監査条件の緩和は行っていない。証拠には各修正版の対象実行を収録し、同じPRで重複起動した旧版の実行を含めない。

## 認証記録

[診断PR #8236](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8236) の [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51285633907) で両runnerの Lean MCP、直接Lean、比較検査に成功。6宣言の公理集合は Classical.choice、Quot.sound、propext。

[正式PR #8237](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8237) の [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51301035115) と [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51309017059) が成功。正本 f9b2d0b5ada72e6565cb081ce587c918de2de638 で同一のLeanソースを確認。verify.py は証拠パック内のファイルの SHA-256 とZIPのCRCを確認する。Lean再実行は含まない。
