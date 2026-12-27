# PZ37BIN R5 | 2026年12月27日 JST

[正式PR #8546](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8546) ・ [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/fcb7945a121c096826102a4fb25e983a348c72b0/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralQuantitativeProjectionLengthWilsonDecoderV1_PZ37BIN.lean) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52097874706) ・ [認証記録](record.json)

BIM R1 の891定理に11件を追加し、系列累計902件。R1〜R4は加算しない。親宣言はBIH〜BIM全90件を継承索引と照合し、直接依存する旧定理の型・仮定・結論と照らした。全旧系列の定理を手作業で再検証したという意味ではない。

## 数学的内容

1. BIN_stop は長さ n とエネルギー帳簿を同時に帰納する。停止前ならある残差が ε 以上なので BIF_loss により二乗ノルムは ε² 以上減る。BIM_charge で停止候補との内積評価も保存する。したがって停止時の y=Wx に対し |W| ε² ≤ ‖x‖²−‖y‖²。任意の語についての主張ではない。
2. BIN_contract は x が共通固定空間と直交するとき、BIF_cost の有限近似の費用 C と語を同時に返す。誤差 ‖x‖/4、ε=‖x‖²/(4C) として |W| ‖x‖² ≤ 16 C²、‖Wx‖² ≤ 3 ‖x‖²/4。零元は空語。C は選択した近似に依存し最小費用とは限らない。BIM_half の5段に適用するなら各非零中間点 xᵢ ごとの 16 Cᵢ²/‖xᵢ‖² を加える必要がある。
3. BIN_rate では到達する各 y に残差二乗が r ‖y‖² 以上の射影があれば、ちょうど n 回で (1−min(r,1))ⁿ 倍以下にできる。減衰には r>0 が必要。選択した PE 一回と、交換の提案数・受理数・熱浴時間は別である。
4. BIN_diagonal は BIL_words の密度比付き輸送費を満たす局所的に小さい上界から、BIM_envelope の最小上界の各対角点での片変数連続性と有限 ε 網を導く。全ての局所観測に対する輸送費条件の内在的な実現は残る。
5. BIN_kernel は BIJ_smooth により、実族の共通固定核の各元 x が零であることと、連続代表をもつ共通固定元 y で ‖x−y‖ ≤ ‖x‖/2 が実現できることの同値を示す。直交分解から非零 x にはこの近似は不可能。BIM_defect の識別器だけで固定性は出ない。
6. BIN_transition と BIN_modes は Haar 係数の差の上界を次数重み付き二乗へ移す。二変数の単項式基底で二つの線形形式の冪を展開した有限和を使い、実部・虚部を選択できる。正規直交化、Peter–Weyl 完全性、実更新における差の上界は別途必要。
7. BIN_endpoint は補助関数 u を経由して 4v+2 E[(q−u)²] ≤ E[(h−u)²] から 2v ≤ E[(h−q)²] を得る。支持更新後にも補助関数と許容性を確保する問題は残る。
8. BIN_decode は共通初期状態・時刻と方向に関する決定的更新・終状態からの識別子復元から単射を導く。BIN_energy は各段の費用下界 e から k e を得る。実 Wilson 経路の始点と補助情報を捨てることはできない。
9. BIN_spatial は以上の終点・復号・費用条件を BIM_spatial に渡す。近傍では経路エントロピー k log 6 に対する費用超過と節点数の制御、遠方では 24ma の混合入力などを必要とする。結論は条件付きの RowX ≤ a C(A+4/m)³ と零収束。

## 適用範囲

BIM の同一 Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian、スペクトル測度族を変更しない。固定強結合と調整列、非零相関の維持と上界による消失を区別する。BIE_finite、BIE_repeat、BHY_fixed、BHY_spatial、BGJ、BGU_tuned、BHD_obstruction の適用制約を継承する。無条件の一様 O(a)、連続極限、非自明性と物理質量ギャップの同時実証は未完了。

有限検査は4座標の隣接平均射影で625初期値、18,725更新、2,578区間、最長9回。六進復号は長さ0〜5で9,331語。無限体積に対する証拠とは区別する。

## 認証経過

R1 の明示ビルド対象に BIL が残り、R2 の検査で要求する過去のアーカイブ件数が更新されていなかった。いずれも候補検査前に停止。R3 は局所インスタンス名の重複、冪の書き換え対象、連鎖タクティクの警告を修復。R4 は両検査とも11宣言にエラー・警告なし。BIN_decode の公理集合が propext と Quot.sound のみで完全一致検査に失敗。R5 は像上の復号写像を Classical.choose で構成し、各符号に対する復元を証明。定理文は全て保存。R4 の構成的な証明も診断ブランチに保持。検査条件は変更していない。

正式統合前に今回の12項目を確認。公理集合は各定理で Classical.choice、Quot.sound、propext。公開は認証済み出力を再利用した。
