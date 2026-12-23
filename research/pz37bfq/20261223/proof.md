# PZ37BFQ　エネルギー帯の関数計算から定義域と第二モーメントを導く

親は [BFP R2](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/53d1a90a002d26efda15b996e789ffe9a20fe343)。BFP_gap の dom と moment を、可算個の帯での計算とグラフの閉性から導く。

## 入力

複素 Hilbert 空間上の閉自己共役グラフ Q と各 x の正測度 μₓ を固定する。実直線を互いに素な可測集合 Bₙ で覆い、各帯で実連続関数 f を有界複素線形作用素 Fₙ(f) に送る実線形写像を用いる。典型例は有界な半開区間の分割である。定理は区間の有界性自体を要求せず、以下の性質を明示的な入力とする。

* 自己共役性、同じ帯での乗法性、異なる帯の積が零。
* 各 f が Bₙ 上で μₓ に関し可積分で、帯積分が Re⟨x,Fₙ(f)x⟩ に等しい。
* Pₙ=Fₙ(1)、Aₙ=Fₙ(id) と書くと、Σₙ Pₙx=x がノルム収束し、全 n,x で (Pₙx,Aₙx)∈Q。

最後の条件は一つの帯への射影像のグラフ所属であり、無限和の定義域判定は含まない。全空間上で座標関数に対応する作用素が有界とは仮定しない。

## 論証

**parseval**　直交有限和のノルム二乗を各項のノルム二乗の和に展開する。二乗和の収束は、有限部分和の尾部評価と完備性によりベクトル級数の収束を与える。逆にベクトル和が y なら、ノルムの連続性から二乗和は ‖y‖² へ収束する。

**integral**　BFH と同じ可算分割の積分定理を使う。非負関数 |s−a|² の帯積分の総和可能性と全域での可積分性を往復する。可積分性を確かめる前の Bochner 積分の値だけからは結論しない。

**calculus**　実数 a を固定し、uₙ=Aₙx−aPₙx とする。BEK の二乗計算を複素内積の実部に適用する。異なる帯は直交し、同一帯では

    ∫_{Bₙ} |s−a|² dμₓ(s) = ‖uₙ‖².

**domain**　(x,y)∈Q と帯上の任意の (Pₙv,Aₙv) をグラフ随伴の定義で比較し、Aₙx=Pₙy を得る。従って Σₙ uₙ=y−ax。直交級数と帯積分の結果により全域で可積分となり、積分は ‖y−ax‖² である。

逆に可積分なら Σₙ ‖uₙ‖² が収束し、Σₙ uₙ も収束する。この和に ax を加えたものを y とすると、Σₙ Aₙx=y。有限部分和の対は Q に属し、Q の閉性で (x,y)∈Q。任意の a に対して次の二つが成立する。

    (∃ y, (x,y)∈Q) ↔ Integrable (s ↦ |s−a|²) μₓ
    (x,y)∈Q → ∫ |s−a|² dμₓ(s) = ‖y−ax‖²

特に a=0 が通常の定義域判定である。

## 計画 C と E

**gap**　上の判定と公式を同じ Q、μ について BFP_gap に渡す。極限の指定真空直交空間において、BFO・BFN 以来のテスト像の稠密性、一時刻の収束と指数上界、射影の法則、ラプラス表示等の下で、複素グラフスペクトルは [m,∞) の複素埋め込みに含まれる。a はエネルギーのシフトである。格子間隔、熱浴時間、物理ユークリッド時間、実時間はそれぞれ別の量である。

**decay**　BFP_rows を用い、非対角成分に |Kᵢⱼ|≤C exp(−c dᵢⱼ) があり、その重み付き行和が Rᵢ 以下なら、共分散二次形式と対角寄与の差の絶対値は Σᵢ |wᵢ|Rᵢ 以下となる。距離と減衰の解釈には dᵢⱼ≥0、c>0 が必要で、式を比較する Lean 補題自体はこれらの符号を使わない。

## 未解決の条件

全ての帯に共通する射影値測度から Fₙ を構成して上記法則を満たすこと、極限の半群とグラフの構成、調整 Wilson 列での一様評価は残る。特に、エネルギー・エントロピー競合と Yoshida 型空間混合から、固定物理台での有効な C,c と行和上界が得られることは仮定のままである。極限励起の非自明性には別途 BFN_band 等の正時間下界が要る。

## 診断と修復

[R1 #8248](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8248) の [両実行](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51341766764) は calculus で SMulCommClass ℂ ℝ H と IsScalarTower ℝ ℂ H の合成に失敗した。[R2 #8249](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8249) では実線形性を先に作用素の等式として使い、評価写像を適用した。6定理文と記法は同一。失敗アーカイブの識別子、診断と修復受領書は record.json に記録。

[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51343692014) は Sandbox 1000459884 と独立 runner 1000459883 で成功。両アーカイブと比較受領書を照合した。6宣言の公理は全て Classical.choice、Quot.sound、propext のみ。

[正式PR #8250](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8250) の [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51345472658) は head b38d7f3da07dcabce1f99a18892796e3838ec94c、テスト統合 8f6edd9d11e0a9bb1f76fb39432b6ffdc5429e71。[正本](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/a99e3fb1064b7e08118abaf6b81afa9c3f040996) のソースは認証済み blob 79d918ea9f3b5b179a2d781e8205c61f54d42d78 と一致した。
[公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51346975770) は正式CIの8ファイルを再利用して成功。再ビルドなしのインポート確認、検証・公開受領書、テスト統合と正本の tree の一致を照合した。
