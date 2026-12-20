# BED R2　局所観測量の有効質量の下限と物理質量ギャップ

[Lean 正本 f303b129cb00](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/f303b129cb007aae25fb6af1826ef7274c0933b3/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalObservableMassGapV5_PZ37BED.lean) の `p4Q2PZ37BED_joint` は、$0<|\beta|\le 1/6912$ の無限体積 Wilson SU(2) 格子系について、[BEC R2](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8163) で得た物理質量ギャップを、局所観測量の相関から次の形で復元する。

$$
\begin{aligned}
m_{\rm gap}
 &=\inf_{\substack{F\in D\\ C_F(1)>0}}m_{\rm eff}(F)\\
 &=-\tfrac12\log\|T\|
 =\min\{t>0\mid t+0i\in\sigma_{\mathbb C}(H_{\mathbb C})\}
 \ \ge\ \tfrac7{23040}.
\end{aligned}
$$

観測量に関する下限は `IsGLB` で表した。右辺の最小値は BEC が与える。特定の観測量がこの値を達成するという仮定は使わない。以下、Lean 名の接頭辞 `MGAP4D.MathlibAnalytic.p4Q2PZ37` を省く。

## 1　相関を取る観測量

$D$ は時刻座標が非負の始点を持つ有限個の辺に依存する実連続関数の空間である。$\Theta$ は時刻零での反射、$\tau_n$ は Lean の `Tr (-Axis 0 (2*n))` に対応する配置の変換とする。同じ Gibbs 測度 $\mu$ で、次の偶数時刻の連結 OS 自己相関を考える。

$$
 C_F(n)=\int F(\Theta U)F(\tau_n U)\,d\mu(U)
          -\left(\int F\,d\mu\right)^2 .
$$

真空を $\Omega=j(1)$、その直交補空間を $K$、一格子時間並進の $K$ への制限を $B$ とする。`BED_center` は `BDW_mean` と `BDG_even` を使い、

$$
 z_F=jF-\left(\int F\,d\mu\right)\Omega\in K,\qquad
 C_F(n)=\|B^n z_F\|^2
$$

を示す。一般の $F$ に対して反射を残す。中心化済みで反射に不変な空間的 plaquette では、`BED_plaquette` が従来の自己相関 `CurveY` と一致させる。`BED_family` はこの plaquette の $C_F(1)>0$ も保持するので、下限の対象は空でない。

## 2　二格子時刻での判定

`BED_observe` は `BDY_moments` の評価から $C_F(1)\ge0$ を得て、次の二通りを分ける。

- $C_F(1)=0$ であることと、すべての $n\ge1$ で $C_F(n)=0$ となることは同値である。この場合は有効質量を割り当てない。
- $C_F(1)>0$ ならすべての偶数時刻で $C_F(n)>0$ となる。`BDY_shape` により相関比は単調非減少で、正の極限 $r_F$ を持つ。`BDZ_transfer` は $r_F\in\sigma_{\mathbb R}(T)$ と $r_F\le\|T\|$ を与える。ここで $T=B^2|_{(\ker B^2)^\perp}$ である。

BEC が保持する順方向のスペクトル移送と正の最小スペクトル点の性質から、

$$
 m_{\rm eff}(F)=-\tfrac12\log r_F\in\sigma_{\mathbb C}(H_{\mathbb C}),
 \qquad m_{\rm gap}\le m_{\rm eff}(F).
$$

実数は実軸上に埋め込んでいる。Lean では $H_{\mathbb C}$ のグラフを $Q$ とし、全域有界逆が存在しない点でスペクトルを表す。

## 3　等号条件と最良減衰率

`BED_rates` は正の実数上の対数の単射性と極限の一意性を使い、

$$
 m_{\rm eff}(F)=m_{\rm gap}
 \iff r_F=\|T\|
 \iff \frac{C_F(n+1)}{C_F(n)}\longrightarrow\|T\|
$$

を得る。`BDY_sharp` によりすべての $n$ で $C_F(n+1)\le r_F C_F(n)$ が成立し、有限時刻の有効質量は次のように上から極限へ近づく。単調性と収束は `BDY_shape` の結論に含まれる。

$$
 -\tfrac12\log\!\left(\frac{C_F(n+1)}{C_F(n)}\right)
 \ \searrow\ m_{\rm eff}(F)\ \ge\ m_{\rm gap}.
$$

任意の実数 $b$ について、最良の指数減衰率も同じ有効質量で決まる。

$$
 \left(\exists L\in\mathbb R,\ \forall n\in\mathbb N,\
 C_F(n)\le L\,(\exp(-2b))^n\right)\iff b\le m_{\rm eff}(F).
$$

ここで $L$ は観測量に依存してよい。

## 4　なぜ局所観測量だけで下限が決まるか

`BED_infimum` の証明では、全ての対象観測量の有効質量の任意の下界 $b$ を取り、$q=\exp(-2b)$ と置く。$C_F(1)>0$ なら $r_F\le q$ となるので、

$$
 \|Bz_F\|^2=C_F(1)\le q\,C_F(0)=q\|z_F\|^2 .
$$

$C_F(1)=0$ なら左辺はゼロで、同じ不等式が成立する。この分岐により、密度を使う段階で零空間を除く必要がない。

`BDG_dense` により、中心化された局所観測量の像は $K$ で稠密である。`BED_family` はこの稠密集合で $C_F(0),C_F(1)$ が与える二つのノルムを同定する。不等式の成立する集合は閉じているため、上の評価は全 $z\in K$ へ延長できる。`BED_norm` はこれを二度用いて

$$
 \|B^2z\|^2\le q\|Bz\|^2\le q^2\|z\|^2,\qquad
 \|T\|\le q
$$

を示す。よって $b\le-\frac12\log\|T\|=m_{\rm gap}$ となる。第2節で示した逆向きの下界と合わせると、$m_{\rm gap}$ が最大の下界である。

この下限の性質から、任意の $\varepsilon>0$ に対し、$C_F(1)>0$ かつ $m_{\rm gap}\le m_{\rm eff}(F)<m_{\rm gap}+\varepsilon$ を満たす局所観測量 $F$ が存在する。もし存在しなければ $m_{\rm gap}+\varepsilon$ も下界となり、最大性に反する。これは `IsGLB` の数学的な帰結で、独立した Lean 宣言としては追加していない。

## 5　同じ物理系での統合と範囲

`BED_lift` と `BED_joint` は BEC の測度、OS 像、転送作用素、物理時間半群、複素グラフを保持する。BEC の局所記法113件は、各宣言の外側の空白を除いて一致した。統合定理の文は定理名と `EvolveEC` から `EvolveED` への変更を除き一致し、同じ $Q$ に `FamilyED` を連言として追加した。

この下限は $D$ 全体に対するものである。ゲージ不変観測量だけに限定した下限、特定の plaquette による下端の達成、下端の正規化可能な固有状態、連続体極限での正のギャップは未確定である。

## 6　検証記録

[R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50597103342) の実 Lean MCP 全文評価で2件のエラーが出た。`BED_observe` では実数の式を複素数へ埋め込む際の除算と符号の型が一致しなかった。`BED_norm` では $B^2$ の書換えが変数の属する部分空間の型にも及んだ。直接 Lean はこの版では実行されていない。R2 は `BEC_minimum` と同じ複素数への変換を使い、$B^2$ を任意のベクトル上で先に展開してから制限に適用した。変更は2件の証明本体に限られ、全9件の定理文、局所記法、検査予算は同一である。失敗時の29ファイルの ZIP と修復受領書を照合した。

[診断PR #8164](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8164) の [Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50598207156) と [別runnerの独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50599661964) で、BEC の9宣言と関連48宣言を再検査した。続いて実 Lean MCP の全文評価、直接 Lean の順に実行し、両 runner で全9宣言の公理集合が `Classical.choice`、`Quot.sound`、`propext` と一致した。[正式PR #8165](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8165) に追加したのは認証された Lean ファイル1件である。[正式 Lean CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50601275808) と [正本公開・読戻し](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50602334281) の受領書、ZIP の照合結果は [認証記録](record.json) に収めた。
