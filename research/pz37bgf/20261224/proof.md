# PZ37BGF　符号付き行和と局所的な流れ

[正式PR #8292](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8292) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/1af90013e1294000a08df787fc8737935658ddde/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLocalCancellationEntropyFluxV5_PZ37BGF.lean) ｜ [認証記録](record.json)

PZ37BGF R1 #8291 で12定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 1af90013e1294000a08df787fc8737935658ddde、正式検証head 06aee6d4e1f79515a9f512d5010249ccba31b35d。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

各格子で同じGibbs測度、OS写像、真空、ユークリッド一格子並進 U を用いる。二格子の真空差引き核を K とし、$F_i(l)=K_0(i,l)-K_1(i,l)$、$d=|l-i|_1$、$u=e^{-mad}$ とする。熱浴時間や物理実時間を並進の添字と混同しない。

## 混合と遠方の分離

BGF_yoshida は BGC_yoshida を減衰率 2m で呼ぶ。固定強結合範囲 $|\beta|\le1/6912$、$6ma\le 7/23040$、分離条件と近距離・遠距離評価の下で $|F_i(l)|\le C u^2$ という形に移せる。一般定理 BGF_energy ではこの包絡を直接入力する。調整列に固定強結合の定数を流用しない。BGF_tail は $u\le a$ の範囲で $C u^2\le aCu$ を使う。$0<a<1$ のとき境界の物理距離は $\log(1/a)/m$。固定物理台では十分細かい格子で台全体が近接側に入る場合がある。

## 流れの構成と保存

有限集合 s 内に収まる集約先 $b_i(k)$ を与える。BGF_flow は
$$J_i(k)=1_{b_i(k)\ne k}F_i(k),\qquad R_i(l)=\sum_{k:b_i(k)=l} F_i(k)$$
を使い、$F_i(l)=J_i(l)-\sum_{k:b_i(k)=l}J_i(k)+R_i(l)$ を示す。BGF_balance は BGE_balance により行和を保存する。BGF_flux は $|J_i(k)|\le C e^{-ma|k-i|_1}$ に使える。近距離の移動先そのものは入力である。BGF_local は移動が格子距離 r 以下で $z=a^3 f$、f の物理座標での Lipschitz 定数が L なら $|z_k-z_{b_i(k)}|\le Lr a^4$ を与える。

## 符号付き相殺とエネルギー・エントロピー競合

遠方の集約先は自分自身だけを受け取る。近接側では集約先ごとに、対合 σ がその有限集合を保てば BGF_cancel によって $\sum F=\sum (F+F\circ\sigma)/2$。大きな逆符号の寄与を相殺してから絶対値を取れる。一般の BGF_residual は対合に限らず、符号付き集約和を有限和 $\sum_{j\in t} w_j$ と表す条件を使う。
$$\#t\le e^S,\qquad |w_j|\le e^{-E}C u,\qquad E-S\ge\log(1/a).$$
BGF_cost と BGF_entropy は $e^{S-E}\le a$ を経て $|R_i(l)|\le aCu$ を与える。E は各項の抑制指数、S は個数の対数上界。物理Hamiltonianの固有値という同定は行わない。展開を自由に選べる場合には既知の小さな残差を一項で表せるため、Wilson系での前進には独立な展開と計数が必要。

## 行和と局所ブロック

$0<a\le A$, $m>0$ として BGF_row は BGC_row を再利用し
$$a^3\left|\sum_l F_i(l)\right|\le a C(A+2/m)^3.$$
この評価は体積要素を含む。$|z_l|\le Pa^3$, $\sum_l|z_l|\le W$, $|z_l-z_{b_i(l)}|\le La^4$ の下で BGF_energy は BGE_energy と合成し、真空直交なブロック x について
$$\|x\|^2-\|Ux\|^2\le a W C(L+P)(A+2/m)^3.$$
BGD_lower の時間差入力に使える。正距離下界には依然として等時刻の正の重なりと損失の余裕が必要。調整Wilson列で局所的な集約先、近接相殺の展開、共通定数を同時に構成すること、複素Hamiltonianとスペクトル測度族の整合性および連続極限の実証は未完了である。
