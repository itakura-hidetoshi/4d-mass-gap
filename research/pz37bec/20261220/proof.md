# BEC R2　正のエネルギーの最小値と二格子転送作用素のノルム

$0<|\beta|\le 1/6912$ の無限体積 Wilson SU(2) 格子系を考える。[正本 c4fce15413d5](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/c4fce15413d5d1f575faca7de824762f5262c4d0/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalHamiltonianSpectralEdgeV5_PZ37BEC.lean) の `p4Q2PZ37BEC_joint` は、[BEB R1](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8161) の同一の Gibbs 確率測度と OS 構成について、格子単位で次の等式を与える。

$$
\begin{aligned}
 m_* &= \min\{t\in\mathbb R\mid t>0,\ t+0i\in\sigma_{\mathbb C}(Q)\}\\
     &= \min\{|z|\mid z\ne0,\ z\in\sigma_{\mathbb C}(Q)\}\\
     &= -\tfrac12\log\|T\|\ \ge\ \tfrac7{23040}.
\end{aligned}
$$

$Q$ は真空を含む複素物理 Hilbert 空間上の Hamiltonian のグラフである。$B$ は真空直交部分への一格子時間並進の制限、$E=(\ker B^2)^\perp$、$T=B^2|_E$ は励起空間に作用する。$Q$ のスペクトルは、すべての $f,x$ について $Rf=x\iff (x,f+zx)\in Q$ を満たす全域有界複素線形作用素 $R$ が存在しない $z$ の集合とする。

## 1　転送作用素の最大スペクトル点

一般に、非自明な実 Hilbert 空間上の正な有界線形作用素 $T$ について、Rayleigh 商を $\rho_T(x)=\langle Tx,x\rangle/\|x\|^2$ とする。Lean の除算の規約では $\rho_T(0)=0$ となる。正値性から対称性と $\rho_T(x)\ge 0$ が従うため、[固定版 mathlib の Rayleigh 商の定理](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Analysis/InnerProductSpace/Rayleigh.lean) により

$$
 \|T\|=\sup_x |\rho_T(x)|=\sup_x \rho_T(x).
$$

`BEC_rayleigh` がこの等式を与える。仮に $\|T\|$ が実レゾルベント集合に属せば、同じ mathlib の一様評価により、ある $\varepsilon>0$ が存在して全ての $x$ で $\rho_T(x)\le \|T\|-\varepsilon$ となる。上限を取ると矛盾する。`BEC_norm` と `BEC_top` はこの議論と $r\le |r|\le\|T\|$ により

$$
 \|T\|\in \sigma_{\mathbb R}(T),\qquad
 \max\sigma_{\mathbb R}(T)=\|T\|
$$

を得る。最大性の証明では、作用素環の完備性に実 Hilbert 空間の完備性を使う。[既存の有限体積の証明](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a2ae4ff58603984f201662252f625a7576951fc4/MGAP4D/MathlibAnalytic/PeriodicHypercubicEvenSpecialUnitaryPhysicalTransferTopEigenvector.lean) でスペクトル所属を示す議論を独立させた。この段階でコンパクト性、有限次元性、最大固有ベクトルの存在は仮定しない。

## 2　正のエネルギーの最小値

BEB から $0<\|T\|\le e^{-7/11520}$ が得られる。前節の最大点を順方向の移送に適用すると $m_*=-\frac12\log\|T\|$ は $7/23040$ 以上で、$m_*+0i$ は複素スペクトルに属する。さらに任意の正のスペクトル点 $t$ について、BEB の逆移送から

$$
 e^{-2t}\in\sigma_{\mathbb R}(T),\qquad
 e^{-2t}\le\|T\|,\qquad
 -2t\le\log\|T\|
$$

を得る。したがって $m_*\le t$ である。`BEC_minimum` は所属と下界の両方を `IsLeast` として表す。$e^{-2m_*}=\|T\|$ も保持する。

## 3　真空からの距離と最適性

複素スペクトルは $\{0\}\cup[7/23040,\infty)$ に含まれるので、各非零点は正の実数 $t$ の複素埋め込みであり、その絶対値は $t$ に等しい。`BEC_distance` は原点から非零スペクトルまでの距離の最小値を与える。さらに `BEC_optimal` は任意の実数 $b$ について

$$
 (0,b)\cap \sigma_{\mathbb C}(Q)=\varnothing
 \quad\Longleftrightarrow\quad b\le m_*
$$

を実軸上の全域有界逆の存在として表す。$b>m_*$ なら $m_*$ 自身が開区間に入るため、これより大きい空の区間は取れない。

## 4　適用範囲

BEB の局所記法109件は、各宣言の前後の空白を除いて全文が一致した。追加した局所記法は `EnergyEC`、`DistanceEC`、`EdgeEC`、`EvolveEC` の4件である。統合定理の文は定理名と `EvolveEB` から `EvolveEC` への変更を除き一致する。後者で加えたのは、同じ $Q$ に対する `EdgeEC` の連言だけである。

`BEC_edge` が一般作用素の結論をまとめ、`BEC_lift` は BEB の同じ複素グラフに結論を追加する。`BEC_joint` は `BEB_joint` の測度、OS 像、転送作用素、物理時間半群、相関公式とこの結論を同時に保持する。

下端がスペクトルに属することは、その点に正規化可能な固有状態が存在することを意味しない。$7/23040$ は保証された下界であり、その値と $m_*$ の等号は主張しない。特定の plaquette が下端を検出するか、弱結合域や連続体極限で正のギャップが維持されるかも未確定である。

## 5　検証記録

[R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50591788148) では、実スペクトルの上界を使う一般補題で作用素環の完備性が不足し、Lean MCP の全文評価でエラーとなり、直接 Lean の段階へ進まなかった。R2 は `BEC_top` と `BEC_edge` に `[CompleteSpace E]` を明示した。Wilson 系では $E$ は既に完備な実 Hilbert 空間である。R1 と R2 の定理文は 7/9 件がそのまま一致し、2件の完備性の指定以外は全ソースがバイト単位で一致する。全証明本体、Wilson 系の統合定理の仮定と結論、検査予算は同じである。R1 の失敗 ZIP と修復受領書も検証した。

[診断PR #8162](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8162) の [Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50592607700) と [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50593897355) で固定版の実 Lean MCP 全文評価と直接 Lean を順に実行した。両 runner で全9宣言の公理集合が `Classical.choice`、`Quot.sound`、`propext` と完全に一致した。[正式PR #8163](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8163) は認証済み Lean ファイル1件を追加した。[正式Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50594827138)、[正本公開と読戻し](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50595650869) の受領書と各 ZIP の照合結果を [record.json](record.json) に収録した。
