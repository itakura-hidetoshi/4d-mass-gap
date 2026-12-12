# BAK R2 — 正式統合・正本公開成果ログ

状態: MERGED / PUBLISHED

正式マージ日時: 2026-12-13T02:41:56+09:00

この文書は実ソース・実ログ・実成果物を結び付ける追記用観測記録。形式成果物は固定コミットのLeanソースであり、この文書自体は新たな証明ではない。

## 固定対象

| 対象 | 値 |
|---|---|
| 正式PR | [#7753](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/7753) |
| 正本SHA | a80e5b976d059cfb7262b330238980ba05c0f456 |
| 正式候補HEAD | d2ca266dfc29bb3b47ea498a16eec79e70384f60 |
| 独立CI test-merge | b5f9cd54891a3de44084c012a0fe1c88168ee895 |
| 共通root tree | 9d489ee81160c06b4c193b9b9c03f3a1ce4b80f4 |
| 共通MGAP4D tree | 41188dad2f68850c8977515e414a96769e9a062c |
| ソースblob | a81bf8dcfbdb1e923d83e2f6041d21d07a904cc7 |
| ソースSHA-256 | 863c713739ed7ae45fb17bd9304284b50806e99b0c2850682cb7f3beb0e85595 |
| ソース行数 / 宣言数 | 206 / 9 |

[認証済みLeanソース](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a80e5b976d059cfb7262b330238980ba05c0f456/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRefreshEntropyCrossTermV5_PZ37BAK.lean)

## R1失敗と限定修復

[R1 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/49001814815)では、全203行・9宣言の実MCP終端観測で3エラー・0警告が確認された。
2宣言の公理集合は標準3公理で、残る7宣言には直接または依存先からの障害が残った。失敗したMCPの後に直接Leanへ進んでいない。

R2は2箇所のlambda式を明示的に簡約し、三点評価の加法と積の向きを限定的に修正した。
修復は実診断に対応する3箇所で、全9定理の仮定・結論・imports・options・公理監査宣言を保持した。
R1で正常だった2宣言の公理集合を、R2の実MCPと直接Leanでも確認した。R1の失敗証拠は削除・上書きしていない。

## 認証

| 工程 | 結果 |
|---|---|
| [R2 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/49003398846) | SUCCESS |
| 実Lean MCP / 直接Lean | 22.404秒 / 8.463秒 |
| 全ソース終端評価 | 206行、9宣言 |
| エラー / 警告 / sorryAx | 0 / 0 / 0 |
| full / compact実バイト照合 | 58 / 58ファイル |
| R1修復再評価 | 3 proof-only修復、42履歴受領書一致、正常2宣言の公理集合保持 |
| [別runner独立CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/49004592114) | SUCCESS |
| Sandbox / 独立runner | 1000449278 / 1000449279 |
| 独立delta manifest | 8 / 8実ファイル一致 |
| 独立.olean | 1,145,184 bytes |
| 正式統合 | merge方式、formal / test-merge / merged tree一致 |
| [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/49005352065) | SUCCESS、exact_no_build_imports_success |

.oleanのバイト同一性は昇格条件とせず、ソース実バイトと全9宣言の公理集合の一致を確認した。
公開時には別runnerで認証されたdeltaを実バイト照合して使用し、無再計算importを検証した。

## 数学的到達点

Phi(x)=x log(x) と D(x,y)=Phi(x)-Phi(y)-(1+log(y))(x-y) を用いる。
正の引数に対するYoung型評価、三点contrast評価、確率測度による二つの平均のjoint Jensen評価を証明した。

- (x-y)t <= D(x,y)+y(exp(t)-1-t)。正のlambdaを伴うscaled版も含む。
- D(x,z) <= 2 D(x,y)+(y-z)^2/z。
- D(integral g, integral h) <= integral D(g,h)。連続性・共通の正下界・確率測度の条件を保持する。

実Wilson条件付き法則に対して、固定外部条件を共有し、配置U,Vが辺f以外で一致する範囲で、正の一様下界をもつ連続観測量gの実refreshについて次を証明した。

    D(R_e g(U), R_e g(V))
      <= 2 * integral D(g(Patch_e(U,x)), g(Patch_e(V,x))) dLaw_e(U)(x)
         + 2 * (Alpha_ef-1)^2 * BE_e(g)(V).

観測量のファイバー変化を表すcontrast積分を明示的に保持している。
法則変化項の係数2*(Alpha_ef-1)^2は観測量の上下界比を含まない。
先頭係数2を伴うこの評価から、一般の二回更新後エントロピー伝播を直ちに結論することはできない。

| 定理の接尾辞 | 実観測された公理集合 |
|---|---|
| contrast_young | Classical.choice / Quot.sound / propext |
| contrast_scaled_young | Classical.choice / Quot.sound / propext |
| contrast_triangle_quadratic | Classical.choice / Quot.sound / propext |
| contrast_support | Classical.choice / Quot.sound / propext |
| contrast_pair_cont | Classical.choice / Quot.sound / propext |
| contrast_joint_mean | Classical.choice / Quot.sound / propext |
| law_mean_square | Classical.choice / Quot.sound / propext |
| law_two_observable_contrast | Classical.choice / Quot.sound / propext |
| refresh_contrast_bound | Classical.choice / Quot.sound / propext |

一般の二回更新後のエントロピー伝播、密度上下界比に依存しない近似テンソル化、一般の体積一様MLSI、連続体質量ギャップは未証明。

## 保存証拠

[evidence.json](evidence.json)に各段階の監査、artifact ID・サイズ・SHA-256、R1とR2の元のMCP応答・全ソースcoverage・直接Leanログ・受領書のUTF-8実内容を保存した。
R1のinternal obstructionとR2のfailure replayを併記している。各raw_text_evidence項目は実バイト数とSHA-256を再照合できる。
独立CI全ログの抜粋はBAKの9公理行に限定し、元の全ログのサイズ・SHA-256と抜粋範囲を明示した。

[next_obstruction.md](next_obstruction.md)は**UNVERIFIED**の研究メモ。BAK R2の認証範囲には含まれない。
