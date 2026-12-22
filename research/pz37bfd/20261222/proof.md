# PZ37BFD　正エネルギー集合のルベーグ測度と高エネルギー半直線

$0<|\beta|\le 1/6912$ の無限体積 Wilson SU(2) 格子系を扱う。$E$ は物理 Hamiltonian の正の実エネルギースペクトル、$S$ は複素平面内の本質スペクトル、$\lambda$ は実直線のルベーグ測度である。

結論は
$$
\lambda(E)\in\{0,\infty\},\qquad
\lambda(E)>0 \iff \exists M>0,\ [M,\infty)\subseteq E .
$$

## なぜ差集合から和集合を得られるか

**BFD_slice**　可測集合 $E$ が正の測度を持つとする。積測度を保つ写像 $(s,y)\mapsto(y,-y+s)$ で $E\times E$ の逆像をとる。この逆像の測度は $\lambda(E)^2>0$ である。すべての切断が零測度なら積測度もゼロとなるので、ある実数 $s$ について

$$A=\{y\mid y\in E,\ s-y\in E\},\qquad \lambda(A)>0$$

となる。$\lambda(E)$ の有限性は仮定しない。

**BFD_band**　Steinhaus の定理から、ある $r>0$ について $(-r,r)\subseteq A-A$ を得る。$t\in[s,s+r/2]$ なら $t-s=x-y$ と書ける $x,y\in A$ がある。したがって

$$t=x+(s-y)\in E+E\subseteq E.$$

ここで $s-y\in E$ は切断の定義による。$E$ の減法閉性は不要である。左端 $s$ 自身が $E$ に入るので $s>0$ である。

## 半直線と測度の二分法

**BFD_mass**　得られた区間を $[a,c]$ とし、[BFC](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8217) を適用する。$M=a\lceil a/(c-a)\rceil$ から上の半直線全体が $E$ に入り、その複素埋め込みは $S$ に入る。端点を含む各点で特異 Weyl 列が存在し、非 Fredholm 性と非孤立性が成り立つ。任意の $z\in S$ を加えた点についても BFB の結論を保持する。

逆に、半直線を含む集合のルベーグ測度は無限大である。これで同値と、有限なら零という帰結を得る。

**BFD_joint**　BFC の同じ Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian のグラフ、スペクトル測度族を維持する。正エネルギー集合は既存の測度族の支持の和集合の閉包に等しいため閉集合である。加法閉性はエネルギー・エントロピー競合と Yoshida 型空間混合を用いた BFA から継承した。熱浴時間と物理時間を同一視する操作はない。

## 未決の点

今回の対象は集合 $E$ のルベーグ測度である。特定の観測量に対応するスペクトル測度の絶対連続性や、純連続スペクトル性は別の主張である。Wilson 系で実際にどちらの分岐が成立するか、下端が孤立するか、弱結合や連続体極限でも正の質量ギャップが存在するかは未確定である。

## 修復と認証

[診断PR #8218](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8218) の R1 と自動再実行は BFD_joint で停止した。Lean は BFC の半直線定理を適用する際に本質スペクトル、Weyl 述語、Fredholm 述語を推論できなかった。R2 は閉性の型と同じグラフ $Q$ に対する引数を明示した。4つの定理文、記法、仮定は維持した。

[並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51050793644) では独立した両 runner が Lean MCP と直接 Lean の順で検査し、証拠を比較した。4宣言の公理はそれぞれ Classical.choice、Quot.sound、propext のみ。[正式PR #8219](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8219) の [正式Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51057838893) と [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51062174704) が成功した。統合コミットは 550d65f3a08476e18e452008fcd7bd3e3627d90e。[認証記録](record.json) に検証用マージ、統合ツリー、各受領書と監査の結果を収録した。
