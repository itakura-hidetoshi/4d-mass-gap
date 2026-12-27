# PZ37BIQ — 有限標本による強極限の連続代表と符号付きWilson和

BIP R2 #8552 を親とする。宣言名は MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_ に以下の各接尾辞を付ける。追加は15定理。既存の同一Gibbs測度、OS完備化、二格子転送作用素、複素Hamiltonian、スペクトル測度族の構成と適用範囲を変更しない。固定格子での評価から連続極限の非自明性や正の物理質量ギャップは推論しない。

## 1. net と limit
各精度 ε/5 で全語に共通の有限個の配置を取れるとする。配置ごとに有界値を有限近似し、同じ符号をもつ語から一つを選ぶ。任意の配置で二つの語の差を標本への往復と値の近似誤差で抑える。これで得た一様有限網を BIG_compact に渡す。連続関数空間のコンパクト閉包を L² に写すと閉じており、強極限がその像に入る。代表の存在までが結論で、列全体の一様収束や代表の標準性を要求しない。

## 2. directions
共通固定空間の直交補にある非零列で、任意に小さい相対残差を全射影について同時に達成できるなら、正規化像の閉包はコンパクトでない。単位ノルムと直交性は閉包に残り、コンパクトなら BII_detect の有限検出と矛盾する。零に向かうことだけからこの障害は出ない。全格子でのコンパクト性には相対残差と方向の別の制御が要る。

## 3. kernel と transport
BIJ_step による連続代表の逐次移送と BIM_bound の有界性を使い、任意の順序の有限語に limit を適用する。BIP_kernel が要求した固定強極限の連続代表をここで供給する。さらに BIL_uniform により、局所観測ごとの初期振動支配、密度比に関する輸送不等式、対角での局所消失から有限標本条件を得る。指定の六面交換と並進被覆、DLR、HideE の条件の下で共通固定かつ条件付き期待値零の元は零となる。実交換族全体への輸送費用の構成が残る。直交性を核消失の前提に加えず、非零相関を持つ観測に散逸を強制することもできない。

## 4. phase と haar
正の次数差 n に対して z=exp(iπ/n) と対角元 diag(z,conj z) を構成する。左乗法で第一行の成分は z 倍される。次数 a+n の冪と次数 a の冪の共役との積は符号が反転し、Haar 不変性から積分は零になる。偶数差にも有効。積の連続性を仮定する。全対称冪の正規化、同次数の全成分、完全性、実更新行列の評価は残る。

## 5. lower、chain、logChain
M(h)=∫h²、ρ は実交換密度比、Δ=h−h∘T とする。BIP_balance の積分 I=∫ρΔ²/(1+ρ) は第一射影残差の二乗積分の2倍。BIO_residual により第二射影後も少なくとも I/2 の減少が残る。min(1,ρ)≤2ρ/(1+ρ) より、4dM≤∫min(1,ρ)Δ² なら次の M は exp(−d)M 以下。さらに 2(1−exp(−d))M≤I から直接同じ評価を得る。各段で支持・対合を変更でき、同一測度の下で exp(−Σd) が得られる。二射影を一段と数える。正の率を全段で自律生成する部分は未解決。

## 6. pair、flux、signed
有限集合を保つ対合 σ によって t の和を (tᵢ+tσᵢ)/2 の和に移す。BIN_decode の決定的復号による経路数上界は 6^k。BIP_path で Wilson 重み比の積は端点作用差の指数となり、閉路では1になる。flux は k 段の線形散逸を使う。M>0 ならこの率は高々1で、閉路の k log 6 を一般に超えられない。signed では非正の対を費用条件から外し、残りの対に対して射影段数 N と符号長 k を独立にした。初期 M≤1、対平均が最終 M と重み比の積以下、βΔS+Σd≥k log 6+δ なら、各対平均は exp(−k log 6−δ) 以下。実際の対の構成、正の残余の支配と余裕 δ の確保は独立の課題。

## 7. spatial と competition
BIL_spatial の遠方では観測 g を保つ更新と次段の許容性、重み付き変位予算から二射影の散逸を渡す。近方では符号付き和の評価で節点の発散を抑える。competition は対数版を使う。並進不変性、ブロック近似、節点予算、遠方条件等を満たす列に対し、最終的に RowX≤a C(A+4/m)³ かつ RowX→0。調整Wilson列でこれらの入力を無条件に得る証明は残る。

## 検査記録
二点模型の有理数検査は biq.py に分離した。R1 の両系統で star と starRingEnd の簡約表示が一致しなかった。R2 では証明内の等式の表示を合わせた。最初の12定理文の一致を確認し、対数版3件を加えた拡張として記録する。

R2 では両 runner の Lean は成功したが、通算 R2 を同数版の R2 として扱ったため、照合器が同数修復受領書を要求して失敗した。R3 は15件版の第2版 BIQFULLR2A0 として同一ソースを再検査した。biq-r1-extension.json は通算 R1 の12件からの拡張、biq-r1-repair.json は通算 R2 からの15件同数修復。両者を区別し、照合器を変更していない。

- [両runnerと照合](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52114167707)
- [正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8556)
- [正式検証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52115715523)
- [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52116567682)
- [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/cb56d4fbc5311b57c962fc689bec64aeae9f909e/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSampledLimitsSignedWilsonDissipationV1_PZ37BIQ.lean)
