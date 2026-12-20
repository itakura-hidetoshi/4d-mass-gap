# BEJ R2　ゲージ不変局所観測量による開励起スペクトル領域の検出と連続汎関数計算

[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8177) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/3c016bf5e4b55b814eba7ebc34d39016af293dad/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGaugeInvariantOpenSpectralWindowsV5_PZ37BEJ.lean) ・ [認証記録](record.json)

## 定理の範囲

強結合条件 $0<|β|≤1/6912$ を満たす無限体積 Wilson SU(2) 格子系を考える。BEI_joint の Gibbs 測度、実 OS 完備化、実物理空間 $M$、真空 $v$、実時間半群 $S$、複素物理時間半群とその Hamiltonian グラフ $Q$ を保持する。複素化への実埋め込みを $ι$、複素真空を $w=ιv$ とし、ゲージ不変局所観測量 $u∈D^G$ の中心化ベクトルを $ξ_u=ι(P_Mj(u))-μ(u)w$ と書く。

実軸上の任意の開集合 $U$ と $t∈U$ に対し、$0∉U$ かつ $t$ が $Q$ のスペクトル点ならば、次の量を同時に得る。

- 連続関数 $f:ℝ→[0,1]$。$f(t)=1$ で、位相的支持はコンパクトかつ $U$ に含まれる。
- 連続関数 $h:[0,1]→ℝ$。$h(0)=h(1)=0$、$r>0$ で $h(r)=f(-\log(r)/2)$。
- 二格子時間発展 $S(2)$ の連続汎関数計算 $Ψ$ と、$Ψ(h)$ を実部・虚部に作用させる有界複素線形作用素 $F$。$Fw=0$、$F≠0$。
- ある $u∈D^G$ で $Fξ_u≠0$ かつ $\|Fξ_u\|^2>0$。

$Ψ$ は $U,t$ を選ぶ前に一度だけ取る。$F$ は $h(e^{-2H})$ を通じた $f(H)$ の実現である。Lean では非有界作用素に新たな汎関数計算を仮定せず、$S(2)$ での全実多項式との一致、乗法性、自己共役性と複素化の作用式でこの意味を明示する。

## 証明

### 局所化と非消滅

BEI が保持する複素スペクトルの完全対応から $t=-\log(r)/2$ となる $0<r∈σ(T)$ を取る。$T$ のノルム上界から $r≤1$ が従う。

**window** では $m(x)=-\log(x)/2$ の $r$ における連続性から、中心 $r$、半径 $δ>0$ の閉球が $m^{-1}(U∩(t-1,t+1))$ に含まれるように取る。$b(x)=\max(1-|x-r|/δ,0)$、$f(s)=b(e^{-2s})$、$h=b|_{[0,1]}$ とする。$f$ の支持の閉包もこの閉球の逆像に含まれるので、境界を含めて $U$ 内にあり、有界な閉区間に収まる。

**nonzero** は BEA_calculus を既存の励起転送作用素 $T$ とその連続汎関数計算 $Φ$ に適用する。$1=h(r)∈σ(Φ(h))$ なので $Φ(h)≠0$。固有ベクトルやスペクトル射影の存在は使わない。

### 物理空間への移送

**whole** は既存の物理時間半群の一格子時間発展を二乗し、BDH_step と BDM_calculus によって $S(2)$ の連続汎関数計算を得る。BEI の結論に含まれる二つの実半群の時刻2での値が、ともに同じ $A^2$ の作用に一致することを **joint** で照合する。熱浴時間との同一視は用いない。

真空と励起の直和表示を $J$ とすると $S(2)J(a,x)=J(a,Tx)$ である。**poly** は実多項式に対する作用を帰納法で示す。**transport** は多項式近似と閉性を使って全連続関数に拡張し、
$$
Ψ(h)J(a,x)=J(h(1)a,Φ(h)x)
$$
を得る。従って今回の $h$ は真空成分を消し、非零の励起作用を残す。

### 複素化と観測

**lift** は BDU_lift により同一の複素構造で $F$ を構成する。$F=0$ なら $J(0,x)$ の実埋め込みへの作用から全ての $x$ で $Φ(h)x=0$ となり矛盾する。**detect** は BEI の真空消滅作用素の検出同値に $F$ を適用する。**joint** はこの結果を既存のエネルギー・エントロピー評価、Yoshida 型混合、複素グラフと質量下端の同じ証人に付加する。

## 限界

観測量と関数は領域・スペクトル点に依存してよい。下端の任意の開近傍への局所化と、下端一点への射影の非零性は区別する。Borel 射影値測度、個別の plaquette による下端達成、弱結合域、連続体極限はこの定理の結論に含めない。

## 検証履歴

R1 は多項式の単項式帰納段階で eval_mul が左辺の積に先に作用し、右辺の末尾の X を書き換えられなかった。R2 では帰納法の仮定を適用する前に右辺を評価する順序に変更した。8定理の宣言文と局所記法は全件一致。R1の失敗ZIPと全ファイルのハッシュを修復記録に照合した。


Sandbox と独立認証はそれぞれ runner 1000455231 と 1000455255 で実行。両方で実 Lean MCP、直接 Lean の順に全8宣言を検査し、各宣言で Classical.choice、Quot.sound、propext の3種を確認した。正式CIの監査も一致した。公開後のキャッシュ読戻しは exact_no_build_imports_success。

[R1 失敗](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50662092864) ・ [R2 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50663396783) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50665094952) ・ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50666565179) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50667590757)
