# PZ37BGI　共有リンク、Wilson応答と打切り次数

## 共有因子と四元数

BGG_pair の隣接二面の辺 p₂ = q₀ を用いた。共有リンクを同じ向きで前置した二つの語では $(kv)^{-1}(kg)=v^{-1}g$、後置では共役不変性が働く。BGI_adjacent はこの因子配置での Haar 第二モーメントを計算する。逆向きの辺が語の内部にある一般のループへの適用には別途の書換えが必要である。

BGH_orbit の $y=1$ において $u_k=\chi(Q_k)$、$t_k(b)=\chi(Q_k^{-1}b)$ とする。$\chi(b)=\sum u_kt_k(b)$、$\sum u_k^2=1$ より
$$|\chi(b)-\chi(d)|\le\sqrt{\sum_k(t_k(b)-t_k(d))^2}.$$
この右辺が $aL$ 以下なら BGH_linear から一次の差は $a|\beta|L/4$ 以下となる。

## 一リンク応答

固定した六つの外部積 $v_i$ に対し $V(y)=\sum_i\chi(yv_i)$。BDJ_char による各面の作用と BGG_haar により、積重みの分母は $e^{-6\beta}Z$、$Z=\int e^{\beta V}dy$、$|V|\le6$、$\int V=0$。BGI_normalizer の一般評価は
$$e^{-|\beta|K}\le Z\le e^{|\beta|K},\qquad Z\ge1.$$
最後の不等式は平均零と $1+x\le e^x$ による。共通因子を含む元の分母にそのまま適用できない。

$|b|<1$ で分子の微分は連続な $|f|e^{|V|}|V|$ に支配される。Haar 確率測度上の積分を微分し、分母にも $f=1$ を用いて商を微分した。
$$R'_f(0)=\int fV-\int f\int V.$$
$f(y)=\chi(yg)-c$ なら BGH_center により $\sum_i\chi(v_i^{-1}g)/4$ となる。二組の応答差の一次項が消える必要十分条件はこの総和の一致である。各項の一致は十分条件である。全ての $v_i=g$ では任意の $c$ に対し一次係数は $3/2$。単一重みの BDJ_link の積分を六面の積へ独立に掛け合わせる操作は用いていない。

## エネルギー・エントロピー競合と流れ

BGG の六文字計数を用いる BGH_words が与える型の上界 $|f_n|\le M(6B)^n/n!$ を $n\ge2$ に仮定する。$a,D>0$、$M,B\ge0$。$12B\le r+1$ を満たす $r\ge2$ から BGH_ratio により幾何減衰し、$2M(6B)^N/N!\le aD$ となる $N\ge2$ が存在する。BGH_remainder と偶数次消失を用いれば全和から $N$ 未満の奇数次和を差し引いた絶対値は $aD$ 以下となる。BGG_even の適用対象は指標語であり、任意の規格化級数の偶数項消失を仮定なしに結論しない。

BGF_flow の集約残差がこの級数に等しい場合、局所流れを引いた差の絶対値は低次奇数和の絶対値と $aD$ の和以下となる。低次和の一様評価、Yoshida 型混合の距離重み、BGF_residual と BGE の粗視化へ渡す条件は別に必要である。

## 適用範囲

各格子で既存の Gibbs 測度、OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族を変更していない。微分変数は結合定数である。熱浴時間、ユークリッド時間、物理実時間を同一視しない。固定強結合 $|\beta|\le1/6912$ の結果は従来の範囲に限る。具体的な条件付き核から六つの外部積への全配置での同定、二格子核の展開、調整列の一様評価、連続極限とその非自明性・物理質量ギャップは今回の結論に含まれない。

## 認証履歴

親正本 `2f65e0a7308231f252eb6d697658daca5be90315`。R1 は差分ヘッダの混入、R2 は直接証明項を抽出しなかった履歴検査、R3 は積分と有限和の交換、定数の簡約、不要な連続タクティクの警告で停止。R4 は15件の定理文を保持し、過去の両レーンの記録を再確認した。

並列認証 [#8303](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8303) は run 51534486876、runner 1000461241 / 1000461240。正式 [#8304](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8304) は検証 `974a77d23be79c74dfdbd56fba879da511a6bce7`、run 51535848367。統合 [Lean](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c14eb880924fc1e6ff36671c84a604b48ce5ef5b/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResponseSharedLinkCutoffV5_PZ37BGI.lean) は `c14eb880924fc1e6ff36671c84a604b48ce5ef5b`、公開 run 51536703251。15宣言で Classical.choice、Quot.sound、propext の一致を確認。公開時は認証済み成果物を用いた。
