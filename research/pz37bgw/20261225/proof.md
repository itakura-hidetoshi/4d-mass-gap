# PZ37BGW　交換反対称性と二面和の分散下限

2026年12月25日 JST

## 測度と交換

BGV R3の六面 Fan と交換 T = SwapV i k を固定する。Δ は BGN_split の二つの SideE の差である。BGV_symmetry による同じ置換を BGO_reindex に正順と逆順で適用すると、消去集合の順番を交換でき、Δ(TU) = −Δ(U) が従う。これは配置ごとの恒等式で、測度を必要としない。

T が同じ確率測度 μ を保存し、w が連続なら、変数変換により 2M = E[(w−w∘T)Δ]。ここで M = E[wΔ], V = E[(w−w∘T)²], Q = E[Δ²]。BGW_cs は二乗の非負性から零ノルムの場合も含めて 4M² ≤ VQ を与える。交換対称な重みの符号付き平均は零になる。E|wΔ| や Q が零になるとは限らない。BGW_odd は BGV_odd の対称な重みの低次項に限り積分で除去する。BGJ の整列反例と BGU の奇数項判定はそのまま残る。

## 熱浴と経路

|β| ≤ 1/6912 では BDB_invariant が T 自体の不変性を保証する。BGW_heat は BGP_heat の同一の測度・局所代数・半群から V ≤ (384/95) E_HB(w,w), M² ≤ (96/95) E_HB(w,w) Q を得る。熱浴パラメータはユークリッド時間や物理実時間から区別する。OS完備化、二格子転送、複素Hamiltonian、スペクトル測度族への変更はない。これらへの新たな極限移送は主張しない。

BGW_paths は局所重みについて BGV_path と BGV_exchange をそれぞれ V と Q に適用する。一般DLRの経路比較だけでは交換不変性は出ない。両因子を同時に経路で評価すると、密度比も二つ入る。BGW_two は M ≠ 0、r > 0、Q ≤ q の下、従来の BGV_average → BGV_exponent と −log(Vq/4) の強い側を採用する。BGW_entropy は正値条件の下で BGU_entropy に VQ ≤ 4q を接続する。対象は β²(4L²R)M² の上界である。

## 一リンク下界

BGW_link では、他のリンクを固定し、Haar 確率に対して E[(c−χ(yg))²] = c²+1/4 を BGG_haar と BGH_diagonal から導く。六つの項の絶対値がそれぞれ1以下なので、分子の密度下限と分母の上限を合わせると e^(−12|β|)/4 が残る。

BGW_variance は相異なる Fan i, Fan k のうち Fan i の境界辺番号1が Fan k の四辺のどれにも属さないことを有限場合分けで検査する。この辺を更新しても Fan k は固定される。BGL_kernel と DLR で積分し、X,Y を両面の Wilson エネルギーとして任意の c で E[(X+Y−c)²] ≥ e^(−12|β|)/4。c = E[X+Y] なら分散の下限となる。BGW_floor は共通中心 ε で交差項の下限を与える。中心が各平均と異なるときは中心のずれを含む。一般に Cov(X,Y) ≥ (e^(−12|β|)/4 − Var X − Var Y)/2 で、正の共分散を主張しない。BGW_cov は別途、試験関数の相関による下限 L を BGV_cov の補正 −16L に移送する。

BGW_wilson は一般DLRで e^(−12|β|) ≤ E[W] ≤ e^(6|β|)。BGW_limit は β → 0 で各格子の面と測度を変えても E[W] → 1 を示す。BGW_tuned は a → 0、最終的に |β| ≥ 1, R ≥ e^(12|β|), L ≥ 1, D が上に有界なら、β² E[W] (4L²R) > a²D が最終的に成立することを示す。粗い費用の障害であり、真の符号付き平均の不可能性ではない。

## 近傍と遠方

BGW_block は同じ二面・同じ交換について SideE の重み付き積分差を有限和し、重みを集約する。BGW_mixed は BGG_residual の符号付き Haar 語の和を別勘定にし、VQ ≤ 4(aPu)² と語数・階乗の競合条件から残差を a(P+H)u で抑える。BGW_row は BGV_row の強結合側の遠方条件を維持し、近傍の VQ 評価を BGR_row に直接渡す。

BGW_transfer は格子ごとに指数混合を入力する。遠方は単点ブロック、近傍は M+R の表示と VQ ≤ 4(aP exp(−mad))², |R| ≤ aH exp(−mad), P+H ≤ C が条件。BGF_tail と BGF_balance を経て、各残差は aC exp(−mad) 以下、a³|Σ F| ≤ aC(A+2/m)³。距離重み付き絶対行和を扱う BGW_row と区別する。

未解決なのは実際の調整列の全ブロックでの表示・一様な費用と混合の導出、弱結合での Wilson 平均の鋭い漸近、連続極限と非自明性・物理質量ギャップの同時実証である。

## 認証と修復履歴

- 正本ブランチ formal/real-hilbert-uniform-coercive-strong-limit
- 親 4d728ccafaaf09ae40de58b3cba714b74a4a75f1
- 診断 #8363 は16件。#8364 で字句・インスタンス・有限和・極限・積の向きを修正し、6件を追記。#8365 でHaar積分の被積分関数を明示した。両runnerでLean成功後、初回16件と22件の件数差により最終照合が失敗した。
- 診断 #8366 は #8365 と同一のLean blob。初回16件の来歴と22件の全宣言を含む2版の修復を分けて照合した。共通検証器の変更なし。全体ではR4、22件の系列ではFull R3。
- [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51735278748)　39986d8487ad3eb1a707a0d27a5ea7e41003b0f7
- [正式PR #8367](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8367)　[正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51736786386)　b5660c54a36ddae683d8528974dc8d75c16228d3
- [正本Lean](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/077d49cbe4d897e57101655b7d749892b621bb63/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralExchangeAntisymmetryTwoFaceFloorV5_PZ37BGW.lean)　077d49cbe4d897e57101655b7d749892b621bb63
- [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51737596439)　認証済み差分の再利用。公理集合は22件とも Classical.choice, Quot.sound, propext。
