# PZ37BIO R2 | 2026年12月27日 JST

[正式PR #8549](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8549) ・ [正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/1a07926f883d98b3d53eac0d8fa83bf183696bea/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralNormalizedOrbitStoppedKernelWilsonEntropyV1_PZ37BIO.lean) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/52102993185) ・ [認証記録](record.json)

BIN R5 の系列記録902件に新規13定理を追加。累計915件。R1 は再加算しない。

## 13定理の適用範囲

- BIO_cost は共通固定空間に直交するコンパクト集合 K に BIF_cost を誤差 1/4 で適用する。x = ‖x‖ u, u ∈ K と書ける各点で重みを ‖x‖ 倍し、近似誤差 ≤ ‖x‖/4、費用 ≤ A‖x‖ の有限表示を構成。A は K に依存する。
- BIO_rate は K が単位球面に含まれる場合、BIF_rate の定数 C から r = (1/(2C))² を得る。各有限語の到達状態が零または K の方向を持つという条件の下、BIN_rate により、任意の n で長さ n の語を選び二乗ノルムを (1−min(r,1))ⁿ 倍以下にできる。C と上記 A は別々の存在量。BIM_half の五段と実際の射影回数を混同しない。
- BIO_stopped は固定元 x と近似元 f に対する停止点の抽出。任意の ε>0 に対し全残差が ε 未満となる語の終点を一つ同じコンパクト集合 K 内に取れるとする。BIK_contract から各終点は閉球 B(x,‖x−f‖) に入る。K とこの閉球の交わりに固定元がなければ BII_detect の有限検出下界に矛盾する。BIM_stop が保証するのは停止語の存在まで。
- BIO_kernel は BIE_family と BIG_local、BIO_stopped、BIN_kernel を合成。各局所観測について上の K が存在し、その固定点だけが連続代表を持てば、相対誤差半分以内の連続固定元が得られ、実交換族で K_fix ∩ ker Q = {0}。必要な停止点のコンパクト性と正則性は未導出。BIM_defect の識別と固定性の差異を保持する。
- BIO_single は実交換の単一対合に対して任意長の語の最小振動上界を max(|f(U)−f(V)|, |Pf(U)−Pf(V)|) と同定し、積空間での連続性を証明。P は実密度比による PE。BIE_repeat の冪等性を再利用。異なる交換を混ぜる場合には一般化していない。
- BIO_normalize、BIO_orthogonal、BIO_update、BIO_complete は SU(2) の正規化 Haar 測度に対し、正の二乗積分による規格化、積を反転させる左移動による直交性、単位規格化した試験関数への係数射影の二乗上界、有限線形結合で近似可能な元に対する全係数零判定を証明。BIO_update の h を更新差に選べる。BIN_modes 全体のノルム計算、全直交関係、稠密性、実更新差の次数別減衰は残る。
- BIO_witness は任意の連続な h,q に対し u=2q−h を内在的に構成。M(g)=∫g²dμ として M(h−u)−2M(q−u)=2M(h−q)。BIN_endpoint の逆が成立する。各段で再生成できるが、変位下界の持続自体は保証しない。
- BIO_residual は実密度比 ρ と任意の二段目の許容交換から M(q)+M((ρ/(1+ρ))(h−h∘T)) ≤ M(h) を BIL_drop で証明。二段目に交差項の符号条件を置かず、一段目の減少量を保持する。
- BIO_entropy は δ ≤ k(e−log 6) から 6ᵏ exp(−ke) ≤ exp(−δ) を得る。BIO_spatial は BIN_decode、BIN_energy、BIM_paths、BIL_spatial を合成し、節点別の経路長 k と費用下界 e から H=k log 6, E=ke を生成。遠方で一段目の密度比付き残差に対する候補平均下界を使用。近傍ブロック誤差、初期状態と決定的な復号過程、終状態の経路識別、費用差、節点数予算、反復後の許容性、距離・混合入力などを仮定すると、最終的に RowX ≤ a C(A+4/m)³ および零収束を得る。実調整列での無条件の一様 O(a) は未証明。

## 有限検査と限界

4座標、4通りの正の重み、625入力、隣接交換二段9通りで計22,500件を有理数で検査。別に n 点の等重みで xᵢ=2i+1−n を使うと隣接平均射影の一段の損失は各辺で2、全二乗ノルムは n(n²−1)/3。最大相対散逸 6/(n(n²−1)) は n=4 で 1/10、n=128 で 1/349504 になる。これは一般の有限射影族の比較で、Wilson 系自体の反例ではない。Lean と有限例の証拠は分離する。

同一 Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian とスペクトル測度族は変更なし。有限支持の障害、冪等性、非零相関の消失、固定強結合と調整列の違いを保持。連続極限の構成と非自明性・正の物理質量ギャップの同時実証は残る。

## 認証経過

R1 は単一対合での不要な rfl、Haar 積分の点ごとの非負性と積分分解の型照合で両 runner に同じ診断が出た。R2 は証明項のみを修正。R1 の両アーカイブと13定理の宣言保持を照合した。標準公理3種のみで全13件に一致。今回の12項目を統合前に確認。公開は正式CIの出力を再利用。
