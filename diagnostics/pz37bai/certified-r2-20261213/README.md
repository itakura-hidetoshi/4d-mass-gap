# BAI R2 — 正式統合・正本公開成果ログ

状態: MERGED / PUBLISHED

正式マージ日時: 2026-12-13T01:20:44+09:00

この記録は取得したソース・実ログ・成果物を結び付ける追記用の観測記録であり、新たな証明権威ではない。形式成果物は固定コミットのLeanファイル。

## 固定対象

| 対象 | 値 |
|---|---|
| 正式PR | [#7748](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/7748) |
| 正本SHA | af3f19c4b8074895bff61d6563e87a2179aef29f |
| 正式候補HEAD | 0a7a8b4446e15d254ad69eae5ef4417cda002d15 |
| 独立CIのtest-merge | 6342eb832154862fd11d65e5a5a8e1edf6a84478 |
| 3者共通root tree | b144c5ff6f895484fd7401eea9252b51005a529a |
| 3者共通MGAP4D tree | d79fb9d97245ba1a69cb3559eacedf18983541c4 |
| ソースblob | 0b3e611bfba334aa79c7df3219be6c39cb6e68f8 |
| ソースSHA-256 | e106687574ef7af296c27962d65fa91136ceaddb8b0565a3d5106b252b33a9ff |
| ソース行数・宣言数 | 263 / 10 |

[認証済みLeanソース](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/af3f19c4b8074895bff61d6563e87a2179aef29f/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalRefreshEntropyTransportV5_PZ37BAI.lean)

## 修復と認証

R1は全263行・10宣言の実Lean MCP評価でエラー2件、警告5件を観測した。R2は証明本体の5箇所を修復した。定理文、import、計算予算を保持し、R1で確認された8宣言の標準公理集合を保存した。

| 工程 | 結果 |
|---|---|
| [R2 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/48995295530) | SUCCESS |
| 実Lean MCP | 30.247秒、1呼出し |
| 直接Lean | 11.757秒 |
| 全宣言の公理集合 | 10 / 10、標準3公理 |
| エラー / 警告 / sorryAx | 0 / 0 / 0 |
| Full / compactの実バイト一致 | 59 / 59ファイル |
| 歴史的replay受領書 | 40件 |
| [別runner独立CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/48996188661) | SUCCESS |
| Sandbox / 独立runner | 1000449237 / 1000449240 |
| 独立出力のmanifest照合 | 8 / 8ファイル |
| 独立.olean | 1,068,880 bytes |
| 正式統合 | merge方式 |
| [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/48996942513) | SUCCESS、exact_no_build_imports_success |

Sandboxと正式モジュールではコンパイル時のモジュール識別子が異なる。.oleanのバイト同一性を昇格条件とはせず、ソース実バイトと10宣言の公理集合の一致を確認した。公開時には、独立認証済みdeltaの実バイトをそのまま検査して用いた。

## 数学的到達点

固定有限領域の外部条件が同じで、1辺以外で一致する配置U,Vを扱う。正の下界を持つ連続観測量gについて、実Wilson熱浴更新の平均値の差を、観測量変化と条件付き法則変化に分解する。法則変化の寄与を、実密度比係数Alphaと条件付きエントロピーで制御する。

| 定理の接尾辞 | 実観測された公理集合 |
|---|---|
| density_cont | Classical.choice / Quot.sound / propext |
| fiber_pinsker | Classical.choice / Quot.sound / propext |
| law_mean_difference | Classical.choice / Quot.sound / propext |
| law_transport | Classical.choice / Quot.sound / propext |
| ratio_center_bound | Classical.choice / Quot.sound / propext |
| ratio_cont | Classical.choice / Quot.sound / propext |
| refresh_decompose | Classical.choice / Quot.sound / propext |
| refresh_difference_bound | Classical.choice / Quot.sound / propext |
| refresh_fiber | Classical.choice / Quot.sound / propext |
| scaled_kl | Classical.choice / Quot.sound / propext |

一般の二回更新後のエントロピー伝播、密度上下界比に依存しない近似テンソル化、一般の体積一様MLSI、連続体Yang–Mills質量ギャップは今回の定理からは認定していない。

次の未検証候補は、同一ファイバー観測量の法則変更による平均値差をContrastで評価する補題。観測量変更のエントロピーと交差項の制御が残る。

## 保存証拠

[evidence.json](evidence.json) は各段階の監査値、artifactのID・サイズ・SHA-256、元のMCP応答・直接Leanログ・受領書をUTF-8文字列として含む。raw_text_evidence各項目をUTF-8へ戻してSHA-256とサイズを照合できる。独立CIの全ログは3,515,444 bytesで、保存する抜粋はBAIの10公理行に限定し、その範囲を明示した。
