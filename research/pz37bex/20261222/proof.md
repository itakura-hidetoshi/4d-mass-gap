# PZ37BEX R1　残余相関比からのスペクトル間隔の復元

## 何を測るか

無限体積 Wilson SU(2) 格子系の $0<|β|≤1/6912$ を対象とする。$E$ は複素物理 Hamiltonian の正の実エネルギースペクトルで、$b=\min E$ は真空から測った物理質量ギャップ。今回調べるのは、そこからさらに上のスペクトルまでの間隔である。

$$A=\{t-b:t\in E,\ b<t\},\qquad \Delta_b=\inf A\quad(A\ne\varnothing).$$

BEW と同一の局所観測量、Gibbs 測度、OS 完備化、二格子転送作用素、複素グラフ、局所スペクトル測度族を使う。エネルギー・エントロピー競合と Yoshida 型空間混合の条件は BEW_joint から継承する。$n$ は物理時間 $2n$ の添字で、熱浴の時間変数とは区別する。

$$R_u(n)=e^{2nb}C_u(n)-\mu_u(\{b\}),\qquad r_u(n)=R_u(n+1)/R_u(n).$$

$R_u(1)>0$ を満たすゲージ不変局所観測量を対象に、$P$ を全 $n\ge1$ の $r_u(n)$ の集合、$Q$ をその観測量ごとの極限値の集合とする。

## 定理

任意の実数 $d$ について次の三条件が同値である。

1. $d$ は $A$ の下界である。すなわち $E\cap(b,b+d)=\varnothing$。
2. $e^{-2d}$ は $P$ の上界である。
3. $e^{-2d}$ は $Q$ の上界である。

$A$ と $Q$ の非空性は同値。両者が非空のとき

$$0<\sup Q=\sup P\le1,\qquad
\Delta_b=-\tfrac12\log(\sup Q)=-\tfrac12\log(\sup P),\qquad
\sup Q=e^{-2\Delta_b}.$$

空集合の sInf や sSup を物理量にしないように、数値等式は非空性の仮定の内側に置いた。$\Delta_b=0$ も含む。有限時刻の比を用いる式でも全時刻・全対象の上限が必要である。実際に間隔が正か、下端に原子があるか、特定の観測量が上限を達成するかは未決定。

## 証明の構成

Lean 宣言の共通接頭辞は `MGAP4D.MathlibAnalytic.p4Q2PZ37BEX_`。

| 宣言 | 証明内容 |
|---|---|
| band | スペクトル点を含む開集合の検出と局所測度の支持合併の閉包を用い、$x\in A$ で $x<d$ となる点の存在を帯域の正質量に移す。 |
| finite | BEW の有限時刻判定から、その正質量をしきい値 $e^{-2d}$ の厳密な超過に移す。 |
| cuts | 超過条件の両側を否定し、下界と上界を対応させる。 |
| nonempty | $x\in A$ なら $d=x+1$、$q\in Q$ なら $d=-\log(q)/2+1$ で他方の空性に矛盾する。 |
| glb | $q=\sup Q>0$ のとき $-\log(q)/2$ が $A$ の下界で、任意の下界以上であることを示す。 |
| result | BEW の上界集合の一致を用いて極限と有限時刻の両方から同じ値を得る。 |
| family | 上の一般命題を同じ局所測度族に適用する。 |
| joint | BEW_joint の存在証人を再利用し、従来の全結論と復元結果を同時に返す。 |

[診断 #8205](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8205) ／ [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50955504895) ／ [正式 PR #8206](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8206) ／ [正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50959508191)

[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50961562355) ／ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/86439480bc535e24a2ade44e58e338fa45384478/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSpacingResidualRatiosV5_PZ37BEX.lean)。初回で両台が合格し、全8宣言の公理は Classical.choice、Quot.sound、propext と一致。マージ後のソースを読み戻し、検証対象とのバイト一致を確認した。識別子と受領書は record.json に収録。
