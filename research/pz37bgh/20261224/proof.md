# PZ37BGH　SU(2) の混合第二モーメントと次数別剰余の総和

[正式PR #8299](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8299) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/2f65e0a7308231f252eb6d697658daca5be90315/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralHaarSecondMomentFactorialTailV5_PZ37BGH.lean) ｜ [認証記録](record.json)

PZ37BGH R2 #8298 で12定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 2f65e0a7308231f252eb6d697658daca5be90315、正式検証head 66d79ce519a40c376409246e876454a272bc906f。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

正本の規格化指標 $\chi(g)=\operatorname{Re}\operatorname{tr}(g)/2$ と確率Haar測度を使う。残るリンクを固定して一つのリンク y を積分する。固定強結合条件を必要としない一リンク恒等式と、調整Wilson列への適用を区別する。

## 四元数の4点平均

BGH_inv は BDJ_char の反転対称性から $\chi(y^{-1})=\chi(y)$ を取り出す。BGH_orbit は PZ35D3 の複素トレース恒等式と BDJ_char を合成する。既存の四元数族 $q_k$ に対し
$$\sum_{k=0}^3\chi(q_k y)\chi((q_k y)^{-1}b)=\chi(b).$$
BGH_convolution は各項の左Haar不変性によって、左辺の積分を同じ積分の4倍にする。さらに BGH_mixed は右並進、反転、共役不変性を使い
$$\int\chi(yg)\chi(yv)\,dy=\tfrac14\chi(v^{-1}g)$$
を得る。BGH_diagonal により $g=v$ のとき積分は厳密に $1/4$。BGG_even の消失則で残った一次は一般には消えない。

## 定数差引きと二つの寄与

BGH_center は BGG_haar の零平均により
$$A(g,v;c)=\int(\chi(yg)-c)\chi(yv)\,dy=\tfrac14\chi(v^{-1}g)$$
を示す。ここで c は y に依存しない。BGH_criterion から
$$A(g,v;c)-A(h,w;d)=0\ \Longleftrightarrow\ \chi(v^{-1}g)=\chi(w^{-1}h).$$
BGH_linear は指標差の絶対値が $aL$ 以下なら、差に β を掛けた量の絶対値は $a|\beta|L/4$ 以下とする。両時刻の一次項がこの共通係数の形を持つ場合に使える。外側の積分、異なる重み、規格化分母の寄与を別に扱う必要がある。

## 高次数の剰余

BGH_words は BGG_residual を補助尺度 $(6B)^n/n!$ で適用する。$0<B,\ |\beta|\le B$、六文字の長さ n の語への単射、外側の係数の絶対値が M 以下という仮定の下で次数 n の和 $f_n$ は
$$|f_n|\le M(6B)^n/n!.$$
BGH_ratio は一般の $x\ge0$ に対して $2x\le N+1$ 以降の係数を公比 $1/2$ で抑える。BGH_tail と BGH_remainder から $12B\le N+1$ なら絶対収束し
$$\left|\sum_{k=0}^\infty f_{N+k}\right|\le\sum_{k=0}^\infty |f_{N+k}|\le 2M(6B)^N/N!.$$
従って右辺が $aD$ 以下なら総和も同じ上界を持つ。この条件を格子間隔ごとに確認する。固定した正の M,B と固定 N の上界だけでは $a\to0$ での $O(a)$ は出ない。

## 適用の境界

次数別評価から無限尾部の評価へ進んだ。未証明なのは、同じGibbs測度の真空差引き二格子核を規格化分母込みでこの形に展開すること、残る低次奇数項を一様に制御すること、および調整列での共通定数の確保である。ユークリッド二格子並進を熱浴時間・物理実時間と区別し、同一OS完備化と複素Hamiltonian、スペクトル測度族への接続を要する。極限の存在と正の物理質量ギャップは今回の結論に含めない。

## 修復履歴

R1 #8297、run 51525237828 の両runnerの失敗を保存。R2 は絶対値直後の乗算を区切る空白1個を追加し、積分の被積分関数の型を明示、階乗比の分母をまとめてから計算した。定理文の照合は当該空白だけを正規化。
