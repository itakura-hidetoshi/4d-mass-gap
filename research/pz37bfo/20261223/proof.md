# PZ37BFO　スペクトル射影からの局所化と有限空間平均

親は [BFN R2](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/0470a22bc2bf492e5eccac1b637e4af37048fb4d)。計画 C と E を扱う。時刻 t は物理単位のユークリッド時間で、熱浴の時間とユニタリ群の実時間を区別する。

## 計画 C

H は極限の指定真空に直交する複素空間として使う。P(A) はボレル集合 A に対する有界線形作用素、μₓ は同じ x の実直線上の正測度である。定理の入力は以下の等式に限った射影の性質と、BFN の収束条件である。

* μₓ(A) = ‖P(A)x‖²、P(ℝ) = I、P(∅) = 0。
* P(A)P(B) = P(A∩B)、P((−∞,0)) = 0。
* Re ⟨x,S(t)x⟩ = ∫ exp(−yt) dμₓ(y)。全 x について同じ P と μ を使う。
* D の各有限線形結合について指定真空差引き後のノルムと対角相関が収束し、共通の m と τₙ→t>0 で格子の指数上界が最終的に成立する。極限の線形像 X(D) は稠密。

**cut**　BEK の測度族と同じく、台の合併の閉包を取る。z がこの閉包に入り b>z のとき、P((−∞,b)) が全観測ベクトルを消すなら、各測度は [b,∞) に集中する。右辺は閉なので z≥b となり矛盾する。単一の観測量の台が全体を覆う必要はない。

**unit、law**　非零の射影像を正規化し、冪等性でその像に留める。単位ベクトルの総質量は 1。上側の射影との積が零なので y≤b がほとんど至る所で成立し、負側の射影も零なので y≥0 となる。BFM_bound でラプラス積分の可積分性を得る。

**transfer**　BFN_dense で対象を全 H へ広げ、cut を H 上の恒等写像に適用する。unit、law とラプラス表示が BFN_gap の局所化入力を与え、
  
    closure (⋃ x : H, (μ x).support) ⊆ [m,∞)

を得る。m>0 なら指定真空直交部分で 0 も排除する。BFN_band は非自明性を別途判定する。

**適用範囲**　非負自己共役生成子のスペクトルが上記閉包に含まれると分かれば、同じ結論がそのスペクトルに移る。BEK の固定格子での正のスペクトル同定を極限に流用していない。極限生成子と射影値測度の構成、レゾルベントを介したスペクトルとの同定、半群の存在や格子相関の収束は今回の結論に含めない。

## 計画 E

**average**　固定物理時刻に近い正時間側の面に、固定コンパクト台の実試験関数を置く。各格子の同じ Gibbs 測度に関する空間プラケットの期待値を差し引き、同じ OS 写像で得た真空直交ベクトルを pᵢ とする。必要な物理部分への射影も各項で共通にする。wᵢ = Zₙ aₙ³ f(aₙi) を実重みとするのが一つの適用法。任意の有限和 v = Σ wᵢ pᵢ の真空直交性と A(j) = ⟨v,Tʲv⟩ の共分散二重和表示を実 Hilbert 空間の内積で証明する。T はこの格子の二格子転送作用素として使う。j=0 は OS ノルム二乗である。

**variance**　D を j=0 の対角和、R を非対角和の絶対値の上界に取る。|A(0)−D|≤R、D−R≥b、D+R≤B および
     
    A(0)−A(1) ≤ (1−exp(−2aL)) A(0)

を仮定する。正値性と隣接比の単調性の下で BFN_lower に接続し、b≤A(0)≤B と全 k で b exp(−2aLk)≤A(k) を得る。BDY_shape の適用にはその仮定を確認する必要がある。一般の調整列に固定強結合の上界は課さない。

**残る解析**　エネルギー・エントロピー競合と Yoshida 型空間混合を用いる際は、R を抑える空間和の定数と物理尺度を追い、対角寄与との相殺も調べる。OS の時間差は別途評価する。実際の調整 Wilson 列での一様定数、適切な Zₙ、相関収束、粗視化後の混合性は未検証である。

## 診断と修復

[R1 #8242](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8242) の [両実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51327328200) は cut の行 68 で ae_iff の書換えに失敗した。Ici b ∈ ae (μ (X f)) を定義的に同じ ∀ᵐ y ∂μ (X f), y ∈ Ici b と明示した。変更はこの一行の挿入に限る。6定理文はバイト単位で保存した。旧診断の再起動を避けるため、同じ正本から [R2 #8243](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8243) を作成。record.json に失敗アーカイブの識別子、診断、修復受領書を記録した。

[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51328806574) は Sandbox 1000459730 と独立 runner 1000459729 で成功。比較受領書と両アーカイブを照合し、全6宣言で Classical.choice、Quot.sound、propext の一致を確認した。

[正式PR #8244](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8244) の [Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51330748315) は head 9c517d950baa584bf498ce53d32a30aa2d95d802、テスト統合 3dcec685c11b62c531a4ef8bcd9375fc28b81f0c。[正本](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/b86fc55370a1532af10856f58d03982c97c0a125) の Lean ソースは認証した blob a23590a9d714b4e66da584bf09e19f68266af6db と一致した。
[公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51332082071) は正式CIの8ファイルを再利用して成功。再ビルドなしのインポート確認、検証・公開受領書、テスト統合と正本の tree の一致を照合した。
