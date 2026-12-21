# PZ37BET R2　下端原子を除いた相関の一様指数減衰と孤立性

対象は無限体積 Wilson SU(2) 格子系の $0<|β|≤1/6912$。数学的親は [BES R4](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8195) の `c69f2fbceb639f60317513d8bc108ccd8ff72937`。CI 基準は [#8196](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8196) の `191139538806f9b6c81445b0d616b45dc1d6a921`。

## 定理

$b=-\frac12\log\|T\|$、$E=\{t>0:t\in\sigma(H_{\mathbb C})\}$ とする。$b=\min E$ であり真空は 0 にある。ゲージ不変局所観測量 $u$ の二格子物理相関を $C_u$、BES の正エネルギー測度を $\mu_u$ とする。熱浴の混合時間はこの相関の時間変数に使わない。

$$R_u(n)=e^{2nb}C_u(n)-\mu_u(\{b\})=\int_{(b,\infty)} e^{-2n(t-b)}\,d\mu_u(t)\ge0\quad(n\ge1).$$

固定した $d>0$ に対し

$$E\cap(b,b+d)=\varnothing\quad\Longleftrightarrow\quad
\forall u\ \forall k\in\mathbb N,\ R_u(k+1)\le e^{-2kd}R_u(1).$$

従って $b$ が $E$ で孤立することと、全観測量に共通の正の減衰率が存在することは同値。右端 $b+d$ の原子は許される。$R_u(1)=0$ でも割り算は不要。

## 証明の構成

以下の宣言名には共通の接頭辞 `MGAP4D.MathlibAnalytic.p4Q2PZ37BET_` が付く。

1. `integrable` と `residual` は BEM_bound と BEM_scale を用いる。支持上で $q(t)=e^{2(b-t)}\le1$ なので $q^n$ は可積分。$q(b)^n=1$ により単点指示関数を引けば開半直線への制限となる。
2. `upper` は残余支持上の $q(t)^{k+1}\le e^{-2kd}q(t)$ を積分する。
3. `lower` は $\nu=\mu_u|_{(b,\infty)}$ と $F(n)=\int e^{-2nt}d\nu$ に対し BEM_scale を再利用する。仮定から $F(n)\le L e^{-2n(b+d)}$、ただし $L=\max(F(0),e^{2d}R_u(1))$。この選択は BEL_lower が求める $n=0$ も覆う。従って $\inf\operatorname{supp}\nu$ を取ることなく支持の下界 $b+d$ を得る。開区間に正の質量があれば支持点が存在して矛盾する。
4. `gap` は BEP で保持された支持合併の閉包を順方向に、開集合に対する局所検出を逆方向に使う。`isolation` は $b$ が最小であるため片側の空区間で孤立性を特徴付けられることを示す。
5. `family` は BEP の孤立点定理、BES の点スペクトル判定、BEN の検出条件と BEO 由来の無限重複度を合わせる。孤立なら $C_u(1)>0$ かつ $\mu_u(\{b\})>0$ となる $u$ があり、$\ker(H_{\mathbb C}-bI)$ は無限次元。
6. `joint` は BES_joint の存在証人を順に取り出し、そのまま返す。エネルギー・エントロピー競合と Yoshida 型混合の条件、Gibbs 測度、OS 完備化、転送作用素、複素グラフ、測度族、BER の非 Fredholm 性と BES の分類が同じ構成に残る。

孤立性自体、下端固有状態の無条件存在、指定 plaquette での達成、連続体極限は主張しない。

## 検証履歴

[診断 #8197](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8197) の [R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50899918676) は両台で区間所属の型推論と実数から複素数への埋め込みで失敗。R2 は実不等式の型と埋め込みの等式を明示し、全8定理文と局所記法を保持。PR の累積差分で再実行された旧 R1 は別記録に分離した。

[R2 並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50902819087) と [正式 PR #8198](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8198) の対象バイト、公理、受領書、公開結果は同じディレクトリの record.json を参照。

## 正式統合と計測

[正本 b8584552](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/b8584552939a50fc2c943f6594be6d47fa7090c6) から読み戻したソースは R2 と同一。[正式検査](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50907401442) の追加成果物8件と [公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50910565796) の受領書を照合した。

| 区間 | BES R4 | BET R2 |
|---|---:|---:|
| Changed Lean fast check | 31分05秒 | 15分12秒 |
| Relay independently certified Lean leaf outputs | 5分04秒 | 5分02秒 |

各ジョブの最初と最後のログ時刻の差を秒単位に丸めた。待ち行列を含まない。異なる証明・runner の各1回の観測なので、差のすべてを CI 変更の効果とは特定できない。BET R2 の2台のうち最初の開始から照合ログ末尾までは約22分26秒。R1 の失敗、修復時間と旧版の再実行はこの数値に含まない。
