# BEG R2　ゲージ不変局所観測量による物理 Hilbert 空間の復元

[正式 PR](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8171) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/5c29069aa4161414fc78d28687ea1df72eccccda/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGaugeInvariantPhysicalReconstructionV5_PZ37BEG.lean) ・ [認証記録](record.json)

## 対象と主張

強結合域 $0<|β|≤1/6912$ の無限体積 Wilson SU(2) 格子系を扱う。BEF の実 OS 完備化 $H$、非負時刻の局所観測量の空間 $D$ とその像 $j$、真空 $Ω=j(a)$、一格子転送作用素 $A$ を固定する。$K=Ω^⊥$、$B=A|_K$、$E=(\ker B^2)^⊥$（$K$ 内）、$I(r,x)=rΩ+x$、$M=\operatorname{ran} I$ と書く。$P$ は $M$ 値の直交射影で、$H$ に戻したものを $P_H$ と書く。

### 零空間から射影へ

1. **orth** は $y∈M^⊥$ と $Py=0$ の同値を示す。残差 $y-P_Hy$ は常に $M^⊥$ に入る。$y$ もそこに入れば $P_Hy$ は $M$ と $M^⊥$ の両方に属し、自己内積が消える。逆向きには残差そのものが $y$ になる。
2. **kernel** では $Ay=0$ と仮定する。自己共役性と真空固定性から $⟨Ω,y⟩=⟨AΩ,y⟩=⟨Ω,Ay⟩=0$。従って $y$ を $K$ の元 $z$ として扱える。作用の一致から $Bz=0$。既証明の $\ker B^2=\ker B$ により $z$ は $E$ に直交する。これと真空直交性を $I$ の表示に代入すると $y∈M^⊥$。逆向きは **orth** と BEF の $A(y-P_Hy)=0$ を組み合わせる。
3. **project** はこの核の等式を差 $x-y$ に適用し、$Ax=Ay$ と $Px=Py$ の同値を得る。$A$ の正値性を必要としない。

### ゲージ平均と稠密性

**dense** では $x∈M$ の射影残差が $M∩M^⊥$ に入ることから $Px=x$、従って $P$ の全射性を得る。連続性と $j$ の稠密性により $P∘j$ は $M$ に稠密である。

**restore** は BEF の ReductionEF により、各 $u∈D$ に対し $v=\operatorname{Avg}_G u$ が $D$ に属し、点ごとにゲージ不変で $Aj(v)=Aj(u)$ を満たすことを使う。**project** より $Pj(v)=Pj(u)$。これが $Pj(D)⊆Pj(D^G)$ を与え、逆包含は部分型の値を取ればよい。この集合等式で **dense** の像を書き換えると $\overline{Pj(D^G)}^{M}=M$ となる。Lean では $M$ 値の DenseRange として表現した。$j(v)=j(u)$ を $H$ 全体で結論していない。

### 同一の物理系

**joint** は BEF_joint の存在証人を順に取り出し、残差消滅の直後に RestoreEG を加える。測度、熱浴のエネルギー・エントロピー評価、Yoshida 型混合、OS 完備化、二格子転送作用素 $T$、時間発展、複素 Hamiltonian のグラフとスペクトルに関する EvolveEF の証人を保持する。熱浴時間と物理時間は区別する。

個別の plaquette が質量下端を達成すること、下端の固有状態、一格子転送の正値性、面積則、弱結合域や連続体極限については結論していない。

## 検証履歴

R1 は RestoreEG 内で A.ker が未解決となった。R2 は (A).ker と括り、記法引数の束縛だけを修復した。6定理の文は全件一致。失敗ZIPの全ファイルのハッシュを修復受領書に記録した。

Sandbox と独立認証はそれぞれ runner 1000455139 と 1000455144 で実行。両方で実 Lean MCP、直接 Lean の順に全6宣言を検査し、各宣言で Classical.choice、Quot.sound、propext の3種を確認した。正式CIの監査も一致した。公開後のキャッシュ読戻しは exact_no_build_imports_success。

[R1 失敗](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50628329416) ・ [R2 Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50629559934) ・ [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50631084185) ・ [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50632528390) ・ [正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50633448258)
