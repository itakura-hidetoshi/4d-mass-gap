# BEH R1　ゲージ不変局所観測量による真空直交励起空間の復元

[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8173) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/175c1a42f1a97994943b1996fe028a7816a22387/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGaugeInvariantExcitationReconstructionV5_PZ37BEH.lean) ・ [認証記録](record.json)

## 設定

強結合域 $0<|β|≤1/6912$ における無限体積 Wilson SU(2) 格子系を扱う。BEG_joint の存在証人を保ち、同一の Gibbs 測度 $μ$、実 OS 完備化 $H$、真空 $Ω=j(a)$、物理部分空間 $M$、真空直交空間 $K=Ω^⊥$ を用いる。$P_M$ は直交射影を $H$ に戻した写像で、Lean では starProjection と書く。$D^G$ は非負時刻に支持を持つ連続局所観測量のうち、ゲージ変換で点ごとに不変なものからなる。

## 真空成分の計算

**coeff** は射影残差が $M^⊥$ にあり $Ω∈M$ であることから $⟨Ω,P_M y⟩=⟨Ω,y⟩$ を示す。BDW_mean を $y=j(u)$ に適用すると、この係数は $μ(u)=∫ u\,dμ$ に一致する。これはゲージ不変性を課す前の全ての $u∈D$ で成り立つ。

## 稠密性の移送

$C:M→H$ を $C(x)=x-⟨Ω,x⟩Ω$ とする。**land** は真空の規格化から $C(x)∈M∩K$ を示す。逆に $y∈M∩K$ なら $C(y)=y$ である。

**closure** は $M$ に稠密な任意の族 $f$ に対して、$C∘f$ の像の $H$ 内での閉包を求める。$M$ は PhysicalOS で閉じており、$K$ は連続な真空係数の零集合なので閉じている。従って閉包は $M∩K$ に含まれる。逆向きには、閉包の $C$ による逆像が閉集合で $f$ の像を含むため $M$ 全体に等しい。$M∩K$ 上での固定性から逆包含が出る。

**restore** では BEG が示した $M$ 値のゲージ不変射影像を $f$ に選ぶ。これにより
$$
\overline{\{P_M j(u)-μ(u)Ω : u∈D^G\}}^{H}=M∩K
$$
を得る。線形包を追加する必要はない。

## 非零励起の検出

**detect** は $0≠x∈M∩K$ に対して、ある $u∈D^G$ が $⟨x,P_M j(u)-μ(u)Ω⟩≠0$ を満たすことを示す。すべての内積がゼロなら、その零集合の閉性により $⟨x,x⟩=0$ となり矛盾する。観測量は $x$ に依存してよい。

**joint** ではこの結論を BEG の同一の証人に付加する。エネルギー・エントロピー評価と Yoshida 型混合、二格子転送作用素、複素 Hamiltonian のグラフ、既存のスペクトル対応と質量下端の式を保持する。熱浴時間と物理時間は区別する。特定の plaquette による下端達成、下端固有状態の存在、弱結合域や連続体極限は主張しない。

## 検証履歴

R1 の6宣言を同一ソースで検査した。


Sandbox と独立認証はそれぞれ runner 1000455181 と 1000455183 で実行。両方で実 Lean MCP、直接 Lean の順に全6宣言を検査し、各宣言で Classical.choice、Quot.sound、propext の3種を確認した。正式CIの監査も一致した。公開後のキャッシュ読戻しは exact_no_build_imports_success。

[R1 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50648927394) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50650144819) ・ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50651547980) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50652430893)
