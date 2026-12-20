# BEI R2　ゲージ不変局所観測量による複素励起スペクトル領域の検出

[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8175) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b89b420ba58888e98dc938b0bdf56f7f8606abe7/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGaugeInvariantSpectralDetectionV5_PZ37BEI.lean) ・ [認証記録](record.json)

## 検出の対象

強結合条件 $0<|β|≤1/6912$ の無限体積 Wilson SU(2) 格子系で BEH_joint の証人を引き継ぐ。$M$ を実物理 Hilbert 空間、$X$ をその複素化、$Jx=(x,0)$ を実埋め込み、$v$ を規格化された実真空、$w=Jv$ とする。$Q$ は同じ複素 Hamiltonian のグラフである。

非負時刻に支持を持つゲージ不変連続局所観測量 $u∈D^G$ について
$$
f_u=P_M j(u),\qquad g_u=J f_u-μ(u)w
$$
と置く。**center** は BEH の真空係数の式を使って $g_u=J(f_u-μ(u)v)$ と $⟨w,g_u⟩=0$ を示す。**joint** はこの直交性と以下の検出定理を同一の $Q$ に付加する。エネルギー・エントロピー評価、Yoshida 型混合、二格子転送作用素、複素スペクトル対応、質量下端の式は保持される。

## 有界複素線形作用素の検出

$E:X→X$ を有界複素線形とし、$Ew=0$ とする。**total** で全ての $Eg_u$ がゼロと仮定すると、真空項が消えるので全ての $EJf_u$ もゼロになる。BEG から引き継いだ $f_u$ の稠密性と BDS の実等長埋め込みの連続性から、$EJ$ は $M$ 全体で消える。**span** は今回の ModelOS の複素スカラー作用について $z=J(\operatorname{Re} z)+iJ(\operatorname{Im} z)$ を確認する。よって $E=0$ である。実埋め込みの像だけを複素空間に稠密と仮定する必要はない。

**detect** により
$$
E≠0\quad\Longleftrightarrow\quad
∃u∈D^G,\quad Eg_u≠0\ \land\ \|Eg_u\|^2>0.
$$
この同値は射影性や固有状態の存在を仮定しない。観測量は $E$ ごとに選べる。

## 励起領域とグラフの関係

**exclude** と **bands** は $0∉Δ⊆ℝ$ に対し、次の三条件（OnEI）を使う。

1. $E^2=E$。
2. $(x,y)∈Q$ なら $(Ex,Ey)∈Q$。
3. $Ex=x≠0$ かつ $(x,tx)∈Q$ なら $t∈Δ$。

$(w,0)∈Q$ より $(Ew,0)∈Q$ である。$Ew≠0$ なら三条件から $0∈Δ$ となり矛盾する。これで $Ew=0$ が得られ、非零なら上記の検出が成立する。

さらに **nonzero** は $t∈Δ$ が $Q$ のスペクトル点で、ある有界複素線形 $R$ について
$$
Ef=Ex=0\quad\Longrightarrow\quad
(Rf=x\iff (x,f+tx)∈Q)
$$
が成立するとき（OffEI）、$E≠0$ を示す。実際、$E=0$ ならこの式は全空間のレゾルベントを与え、スペクトル点であることに反する。これが射影の非零性を別途仮定せずに検出できる十分条件である。

## 適用範囲

OnEI は検出に必要な性質を抜き出した条件で、連続スペクトル上の支持や射影の一意性を特徴づけない。OffEI は追加条件である。BEI は任意の Borel 集合に対する射影値測度の構成、可算加法性、スペクトル点を含む任意の集合の射影が非零という主張を含まない。特に下端の一点への射影が非零とは結論できない。熱浴時間と物理時間は区別する。

## 検証履歴

R1 で BDS の複素内積構造が既存のインスタンスと競合し、平均の型強制が被積分関数に入った。また内積の自動簡約により規格化の書換えが残った。R2 では BDS から実等長埋め込みだけを取り出し、実積分後の Complex.ofReal を明示し、真空直交性を実内積で先に示した。8定理の宣言ヘッダーは不変。ProbeEI の記法展開はこの型強制の箇所だけを変更した。R1 の失敗 ZIP は修復記録とともに照合した。


Sandbox と独立認証はそれぞれ runner 1000455218 と 1000455220 で実行。両方で実 Lean MCP、直接 Lean の順に全8宣言を検査し、各宣言で Classical.choice、Quot.sound、propext の3種を確認した。正式CIの監査も一致した。公開後のキャッシュ読戻しは exact_no_build_imports_success。

[R1 失敗](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50655266199) ・ [R2 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50656530030) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50658125775) ・ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50659617001) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50660776647)
