# PZ37BFC　正のスペクトル区間から本質スペクトルの半直線へ

強結合条件 $0<|β|≤1/6912$ の無限体積 Wilson SU(2) 格子系を扱う。正の実エネルギースペクトルを $E$、物理 Hamiltonian の本質スペクトルを $S$、実数の複素数への標準埋め込みを $ι$ とする。

## 仮定と閾値

$0<a<c$ と $[a,c]⊆E$ を仮定する。$N=⌈a/(c-a)⌉$、$M=Na$ と置くと $M>0$ で、$[M,∞)⊆E$ かつ $ι([M,∞))⊆S$ となる。

**BFC_cover**　BFA の正整数倍閉性を用いる。これはエネルギー・エントロピー競合と Yoshida 型空間混合に基づく局所相関の積極限から得た加法閉性の帰結である。$t≥M$ に対して $n=⌊t/a⌋≥N>0$。$n(c-a)≥a$ より

$$na≤t<(n+1)a≤nc.$$

したがって $t/n∈[a,c]⊆E$ であり $n(t/n)=t∈E$。この閾値は十分条件で、実際のスペクトルの最小閾値とは限らない。

**BFC_right**　半直線上の任意の $t$ と任意の半径 $r>0$ に対し $t+r/2$ も半直線に属する。この点は $t$ と異なり、距離は $r$ 未満である。複素数への埋め込みも距離を保つため、端点 $M$ を含め実集合と複素集合の双方で孤立しない。

**BFC_ray**　BEP の像表示 $S=ι(E)$、BEQ・BER の判定を適用する。各 $t≥M$ について $H-ι(t)$ は非 Fredholm で、定義域内に単位ベクトル列 $u_n$ が存在し、弱収束 $u_n⇀0$ と $‖(H-ι(t))u_n‖→0$ を満たす。さらに BFB の本質スペクトルの加法閉性と非孤立性の伝播を使い、任意の $z∈S$ に対する $ι(t)+z$ でも所属、特異 Weyl 列、非 Fredholm 性、非孤立性を得る。

**BFC_joint**　[BFB R2](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8215) の存在証人を順に保持し、同じ複素 Hamiltonian グラフ $Q$ の結論に BFC_ray を追加する。Gibbs 測度、OS 完備化、二格子転送作用素、スペクトル測度族を取り替えない。熱浴時間と物理時間の同一視は行わない。

## 限界

非退化区間の存在は仮定に残る。例えば正整数の集合は加法で閉じて上に非有界でも非退化区間を含まない。今回の結論から下端の孤立性、固有値の不存在、純連続性、弱結合域や連続体極限での質量ギャップは導いていない。

## 検査履歴

[診断 #8216](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8216) の R1 とその再実行は Complex.dist_ofReal が見つからず停止した。R2 は BFC_right の証明中で距離を差のノルムに展開し、Complex.ofReal_sub と Complex.norm_real で実数に戻した。4定理文と局所記法は維持した。

[並列認証 51032437822](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51032437822) の両 runner で Lean MCP、直接 Lean の順に検査し、4宣言とも公理は Classical.choice、Quot.sound、propext の3種だった。[正式 #8217](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8217) の [Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51038491933) と [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51042465824) が成功した。統合 SHA は 1a3bfd6abed25b4e87f475537677ff3d60a155f4。検証用マージと統合コミットは同じツリーを持つ。各識別子とハッシュは [認証記録](record.json) に収録した。
