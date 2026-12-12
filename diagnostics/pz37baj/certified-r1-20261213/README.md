# BAJ R1 — 正式統合・正本公開成果ログ

状態: MERGED / PUBLISHED

正式マージ日時: 2026-12-13T02:00:01+09:00

この文書は実ソース・実ログ・実成果物を結び付ける追記用観測記録。形式成果物は固定コミットのLeanソースであり、この文書自体は新たな証明ではない。

## 固定対象

| 対象 | 値 |
|---|---|
| 正式PR | [#7750](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/7750) |
| 正本SHA | b84f459b3727951d83052b608a4383e6b7b415eb |
| 正式候補HEAD | 188a9ec779134fc51938d75b024d9c31dea55c7d |
| 独立CI test-merge | e3041ec6065632d5986810e1faaa67a568edac91 |
| 共通root tree | f7afbde29e4b080a1b15104df281bde15b1430f9 |
| 共通MGAP4D tree | 2b40c9df65e742fdbcb02ec6d4ac291b53b803ff |
| ソースblob | 89225ec8aa70079a771f214b65f4171c07ca379b |
| ソースSHA-256 | 215e5f82a70cb4eef3b6f09ec98dafddabc0741568956710d90348fa5302d039 |
| ソース行数 / 宣言数 | 127 / 6 |

[認証済みLeanソース](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b84f459b3727951d83052b608a4383e6b7b415eb/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalMeanEntropyContrastV5_PZ37BAJ.lean)

## 認証

| 工程 | 結果 |
|---|---|
| [Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/48998582857) | SUCCESS |
| 実Lean MCP / 直接Lean | 26.694秒 / 10.039秒 |
| 全ソース終端評価 | 127行、6宣言 |
| エラー / 警告 / sorryAx | 0 / 0 / 0 |
| full / compact実バイト照合 | 56 / 56ファイル |
| 固定歴史受領書 | 40件一致、親replayを含む継承41件 |
| [別runner独立CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/48999682862) | SUCCESS |
| Sandbox / 独立runner | 1000449247 / 1000449248 |
| 独立delta manifest | 8 / 8実ファイル一致 |
| 独立.olean | 892,504 bytes |
| 正式統合 | merge方式、formal / test-merge / merged tree一致 |
| [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/49000967014) | SUCCESS、exact_no_build_imports_success |

Sandboxと正式出力ではコンパイル時のモジュール識別子が異なる。.oleanのバイト同一性は昇格条件とせず、ソース実バイトと全6宣言の公理集合の一致を確認した。公開時は独立認証済みdeltaを実バイト照合して使用し、無再計算importを検証した。

## 数学的到達点

Phi(x)=x log(x)のcontrast D(x,m)=Phi(x)-Phi(m)-(1+log(m))(x-m)を扱う。正の連続ファイバー観測量gと、その条件付き平均m_U,m_Vについて、固定外部条件・1辺変化の下で次を証明した。

- D(m_U,m_V) <= 2*(Alpha-1)^2*Ent_LawV(g)。係数は観測量の上下界比を含まない。
- Ent_LawU(g)+D(m_U,m_V) <= Alpha*Ent_LawV(g)。平均差のcontrastを残した法則輸送予算。
- 厳密な三点恒等式と密度比によるentropy輸送恒等式。

| 定理の接尾辞 | 実観測された公理集合 |
|---|---|
| contrast_quadratic_upper | Classical.choice / Quot.sound / propext |
| contrast_three_point | Classical.choice / Quot.sound / propext |
| fiber_entropy_nonneg | Classical.choice / Quot.sound / propext |
| law_entropy_budget | Classical.choice / Quot.sound / propext |
| law_entropy_exact | Classical.choice / Quot.sound / propext |
| law_mean_contrast | Classical.choice / Quot.sound / propext |

一般の二回更新後のエントロピー伝播、密度上下界比に依存しない近似テンソル化、一般の体積一様MLSI、連続体質量ギャップは未証明。次のBAKでは観測量変化と三点恒等式の交差項を制御する。

## 保存証拠

[evidence.json](evidence.json)に各段階の監査、artifact ID・サイズ・SHA-256、元のMCP応答・直接Leanログ・受領書のUTF-8実内容を保存した。raw_text_evidenceの各項目はサイズとSHA-256を再照合できる。独立CI全ログの保存抜粋はBAJの6公理行に限定し、全ログのサイズ・SHA-256と抜粋範囲を明示した。
