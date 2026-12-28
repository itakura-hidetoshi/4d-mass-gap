# PZ37BIY R3　認証と証明解説

[正式PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8585) ｜ [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/77b9db1a71ac71ef57c7a4e99158e5d67f714816/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTranslatedHaarDescentWilsonCodingV1_PZ37BIY.lean) ｜ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52198368920) ｜ [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52200773579)

R1の型推論・書換えエラーを修正。R2の履歴照合で件数欄の取り違えを確認。R3で照合を修正し、R2のLeanソースをそのまま認証。全13定理の宣言を保持。両 runner の Lean MCP と直接 Lean で警告・エラーなし。Governance 12/12。系列累計 1,028 → 1,041。

# BIY　平行移動した六辺交換とゼロ結合での降下

## 対象と量化

根は BIX R1（#8581）。μ は無限格子の配置空間上の確率測度。ゼロ結合の結果は全有限領域 S について SK 0 S ∘ₘ μ = μ を満たす任意の μ が対象。非時間辺の情報は HideE が生成する σ 代数 m で表す。以下の名前には p4Q2PZ37BIY_ を補う。

## 共通固定核と観測の降下

1. haar と left。BIJ_map に現れる Wilson 密度比は β=0 で恒等的に 1 になる。配位変換と一辺への SU(2) 左乗法が測度を保存する。
2. route。BIC_flip の対向する六辺の入れ替えを平行移動して反復する。単一時間辺だけ異なる任意の二配置に同じ変換 R を作用させると、差異を任意の有限範囲より遠方に移せる。共通固定元 x について x ∘ R = x がほとんど至る所で成り立つ。
3. rotate。BIG_local で x に近い局所連続関数 f を選び、差異を f の支持外に運ぶ。f ∘ R は元の一辺への任意の左乗法で不変。R と左乗法の L² 等長性から x 自身の左不変性が従う。零集合は固定した変換ごとに許され、非可算個の零集合の合併は行わない。
4. average と reduce。局所観測 f に左乗法を作用させて Haar 平均をとる。右不変性でその時間辺への依存が消える。x との内積は等長性および連続線形汎関数と積分の交換から保たれる。有限帰納法で全時間辺を除く。
5. kernel と actual。条件付き期待値が零なら、除去後の観測との内積が零になる。BIX_joint が x = 0 を与える。BIJ_family が全平行移動を列挙し、BIE_spacetime が m を与える。連続代表や稠密な不変近似族を x に要求しない。
6. hidden と words。非時間辺可測な L² 元が全交換で固定されることを検査し、BIC_L2 で逆包含を含む同定を得る。BIP_strong と直交性で有限射影語の極限を条件付き期待値と同定する。有限個の観測に共通の半減長は BIM_half の証人の長さの最大値。全格子・全観測に共通の上限は未証明。

点ごとの全軌道の分類と測度零を除く不変情報の同定は区別する。非零結合では BIV_ratio の密度比が変化する。長い交換語の引き戻しで近似誤差を一様に制御することが残る。

## SU(2)

polynomial は基本表現の全行列要素の実部・虚部が点を分離することを使う。実 Stone–Weierstrass と連続関数の L² 稠密性により、これらが生成する実代数が Haar L² で稠密になる。既約表現への分解、次数別の直交関係と遷移評価は未完了。

## 相殺と混合

five は六進符号で数字 5 を一度でも含む添字が、逆向きの Wilson 閉路と符号を反転した係数で対を作る場合を扱う。BIR_reverse の密度比の積の相殺と BIN_decode により、正の対和をもつ添字は五進語に単射で写る。長さ k で最大 5^k 個。spatial は BIX_spatial に H = k log 5 を代入する。改善量 k log(6/5) は仮定を満たす符号化についての値。一般の実展開で該当する経路の存在・網羅性、近方予算、調整列の遠方混合は未証明。ゼロ結合の定理を β が大きい列へ外挿しない。

biy.py は有限算術検算。連続極限の構成、非自明性、正の物理質量ギャップの同時実証は未完了。
