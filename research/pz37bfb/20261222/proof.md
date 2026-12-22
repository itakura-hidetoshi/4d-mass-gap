# PZ37BFB　正エネルギーの和と本質スペクトル

強結合条件 $0<|β|≤1/6912$ の無限体積 Wilson SU(2) 格子系を扱う。正本 [BFA R3](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8213) の同一の Gibbs 測度、OS 完備化、二格子転送作用素、複素物理 Hamiltonian のグラフ $Q$ とスペクトル測度族を保つ。熱浴時間の発展を物理時間の発展に置き換える操作はない。

## 正本から再利用した結果

正の実エネルギー集合を $E$ とし、複素スペクトルから孤立した有限重複度の固有値を除いた集合を $S$ とする。既証明の BEP・BEQ・BER の結果が BFA_joint に保持されている。真空のみが離散スペクトルに属し、$S$ は $E$ を複素数に埋め込んだ像と一致する。さらに $z∈S$、特異 Weyl 列の存在、$H-z$ が Fredholm でないことは同値である。BFA はエネルギー・エントロピー競合と Yoshida 型空間混合から、離した局所観測量の相関の積極限を経て $E+E⊆E$ と上への非有界性を証明した。

## 新しい結論

1. BFB_image は複素数への埋め込みが加法を保つことから $S+S⊆S$ を得る。
2. BFB_translate は $z,w∈S$ かつ $z+w$ が $S$ の孤立点なら、同じ半径で $z,w$ がそれぞれ孤立することを示す。実際、$u∈S$ が $z$ に十分近いとき、$u+w∈S$ かつ $|(u+w)-(z+w)|=|u-z|$ なので $u+w=z+w$ となり、加法の消去により $u=z$ となる。もう一方も同様である。
3. BFB_sums は和での判定と任意の実数の上界候補を超える点での判定をまとめる。加数の一方が非孤立なら和も非孤立になる。
4. BFB_joint はこれを BFA_joint と同一の $Q$ に適用する。$x,y∈E$ に対し、$x+y$ は本質スペクトルに属する。グラフ上の列 $(u_n,v_n)∈Q$ が存在し、

$$
\|u_n\|=1,\qquad u_n\rightharpoonup 0,\qquad
\|v_n-(x+y)u_n\|\longrightarrow0.
$$

同時に $H-(x+y)$ は Fredholm ではない。列の存在は既証明の同値から得ており、二粒子散乱状態の直接構成は行っていない。無限重複度の孤立固有値も本質スペクトルに入り得るため、下端の非孤立性、純連続性、半直線全体の包含、連続体極限は帰結しない。

## 認証履歴

[診断 PR #8214](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8214) は BFA 正本 9c3064bcbcd34360bfe44aad768d754c771f1472 から作成した。[R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51015301781) では SumsFB の追加により quotPrecheck の切替が51組となり、50組を要求する固定ソース照合で両 runner が Lean 評価前に停止した。R2 は SumsFB を既存の記法区画に移した。4定理の文と216件の記法定義が不変であることを照合し、設定切替は50組に復帰した。R1 再実行 51015815594 の失敗も区別して収録した。

[R2 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51015815701) は診断 HEAD ab89b56f1e7559511fbe2febcb07be215e971054 で成功した。Sandbox runner 1000457355 と独立 runner 1000457353 で同一の候補を検査した。4宣言すべてについて公理集合は Classical.choice、Quot.sound、propext と一致した。

[正式 PR #8215](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8215) の HEAD 8240651a54e30a420a1385188e983f43a84fbb8a に対する [Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51021911730) の公理監査、追加ファイル1件、ビルド差分8件を照合した。統合 SHA は db8e81c1c3f229aeae111d07a8e13bc8c7ee91d1。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51025586379) の受領書と検査結果を record.json に収録する。
