# BDV R3　物理半群と偶数格子時刻のGibbs相関

2026年12月20日 JST　正式PR #8144　正本 cea2c50b92999f0c96a5a8174e70a90e64351115

## 同一の測度とOS像を保つ

仮定は $0<|\beta|\le 1/6912$。正時間側に有限支持を持つ実連続観測量 $f,g\in D$ を取る。
BDV_seed は BDG_joint の相関等式を保持し、その同じ $\mu,j,A$ 上で物理部分空間と実Hamiltonianを構成する。
BDV_joint は BDS_complex、BDT_gap、BDU_flow をこの証人に適用する。別の存在定理から得たOS像同士の一致は仮定しない。

## 物理空間への射影

$M=\operatorname{ran}I$ への直交射影を $\pi:H\to M$、その値を周囲の空間に戻したものを $\Pi$ とし、$r_x=x-\Pi x$ と置く。
真空方向は $A$ が固定する。直交部分では $B^2$ の像が自己共役性により $\ker(B^2)$ と直交するので $A^2H\subseteq M$ となる。
したがって $\|Ar_x\|^2=\langle r_x,A^2r_x\rangle=0$ である。ここで $r_x$ 自体の消滅は必要ない。

## 時刻零と正の偶数時刻

$S_2=A^2|_M$ と半群則から $S_{2n}=A^{2n}|_M$ を帰納的に得る。複素半群 $W$ は実部と虚部に $S$ を作用させる。
BDV_complex は任意の複素物理ベクトルの行列要素を、第一引数を共役線形とする四つの実内積で表す。
実埋め込みを $\iota$ とすると BDV_samples の観測量に対する結論は次の通りである。

$$
\int f(\Theta U)g(\tau_{-2n\hat0}U)\,d\mu(U)
=\langle\iota\pi j(f),W_{2n}\iota\pi j(g)\rangle_{\mathbb C}
+\mathbf1_{n=0}\langle r_{j(f)},r_{j(g)}\rangle_{\mathbb R}.
$$

$n\ge1$ では $Ar_x=0$ と自己共役性から両側の残差が消える。$n=0$ では直交分解により残差同士の内積が残る。特に $f=g$ で補正は残差ノルムの二乗である。
この等式は一格子転送の正値性や $B|_E=T^{1/2}$ を仮定しない。奇数時刻の復元、弱結合極限、連続体質量ギャップは範囲外である。

## 認証履歴

R1の射影API名 orthogonalProjectionOnto を orthogonalProjection に訂正した。元の10定理のうち9件は定理文がバイト一致し、名称補正後は10件が一致した。BDV_seed を追加し、R2からR3は11定理の文を維持した。
#8142 はMCP通過後に直接Leanが時間切れとなった。#8143 は同じ候補と同じ時間上限で通過した。
Sandbox #8141 と独立認証 #8143 は別runnerで、11件すべての公理集合が Classical.choice、Quot.sound、propext に一致した。
正式CIと公開受領書の対応、失敗を含む7件のArtifact識別子およびハッシュは record.json に記録した。
