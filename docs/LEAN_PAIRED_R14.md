# R14 の二つの独立検査

同じリポジトリの診断 PR で、従来の Sandbox と後続の独立検査の起動を次の呼出しにまとめる。診断用の pack、候補、run_codeai.py、verify_parents.py は同じ固定コミットへ追加する。各 runner の検査順序、親履歴、R14 のピン、全宣言と公理の監査を保つ。BES 型の pack を1組だけ扱う。

```yaml
name: R14 paired candidate
on:
  pull_request:
    paths: ['diagnostics/pz37example/path-r1-v1/**']
permissions:
  contents: read
  actions: read
jobs:
  proof:
    if: github.event.pull_request.head.repo.full_name == github.repository
    uses: ./.github/workflows/lean-paired-r14.yml
    with:
      pack: diagnostics/pz37example/path-r1-v1/pack-r1.json
```

起動用のパスは対象版に置き換える。親が公開後の CI 専用コミットであれば、数学的な親の認証済み SHA を pack に固定し、数学 tree、依存ピン、親ソースの一致を確認する。先行の正式マージと公開受領書を別の SHA に読み替えない。

2台で同じ候補を個別に検査する。各台で実 MCP の後に直接 Lean を実行する。片側だけの成功では認証されない。最後のジョブが実行番号、試行番号、runner ID と名前、ZIP のサイズ・SHA-256・CRC、候補ソース、履歴と公理を検査する。失敗時は各台の証拠を保存する。再実行は同じ試行で両台をそろえるため全ジョブを対象とする。同時実行枠が不足すると待ち時間が発生する。失敗候補でも2台分を消費する。

BES R4 の再計測は CI 改修ブランチ専用。記録の benchmark が true であり、新しい数学的な独立認証には使わない。正式 PR は引き続き別に Lean ファイルだけを追加し、Lake で再検査する。公開はマージ tree と検証済み差分を照合する。

同一 runner 内のキャッシュは順に復元する。BES R4 の初回再計測では、3本の同時復元が約195秒を要し、先行する逐次復元の122〜127秒より遅かった。検査自体は別 runner 同士で並行に進める。成功した PR の再試行用キャッシュ保存を省略し、失敗した PR の保存は維持する。正式差分とマージ時の正本キャッシュ保存・読戻しを継続する。公開時は最大8世代のキャッシュ探索に対し12世代を取得する。履歴が足りなければ従来どおり完全検査に移る。プロジェクトキャッシュの圧縮レベルは1。保存容量と転送量が増えることがある。
