# PZ37BGE　空間差分と二格子の時間差

[正式PR #8290](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8290) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/b01a0f0a3a3413fd7753607de136f0d632a80d47/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSpatialFluxBlockEnergyV5_PZ37BGE.lean) ｜ [認証記録](record.json)

PZ37BGE R1 #8289 で12定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 b01a0f0a3a3413fd7753607de136f0d632a80d47、正式検証head 6dc9d55b13fb61ab7afc4ab46b3e547f60799145。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

各格子で同一の Gibbs 測度と OS 完備化を用い、真空を固定する自己共役収縮を U とする。U はユークリッド一格子並進、U² は二格子転送。熱浴時間と物理実時間の発展はここに代入しない。BGB の真空差引き核を $K_j(i,l)$ とし、空間有限集合 $s\subset\mathbb Z^3$ 上で $x=\sum_i z_i(p_i-\langle\Omega,p_i\rangle\Omega)$ とする。BDH_square と BGB_average により

$$E(x)=\langle x,(I-U^2)x\rangle=\|x\|^2-\|Ux\|^2=\sum_{i,l}z_i z_l F_i(l),\qquad F_i(l)=K_0(i,l)-K_1(i,l).$$

## 符号を残す行別の評価

各 i に対し $b_i:s\to s$ と実数値の流れ J、残差 R をとり、
$$F_i(l)=J_i(l)-\sum_{k:b_i(k)=l}J_i(k)+R_i(l)$$
とする。BGE_parts は流入先の重複を許し、有限和の順序交換で
$$\sum_l z_lF_i(l)=\sum_l\big[(z_l-z_{b_i(l)})J_i(l)+z_l R_i(l)\big]$$
を示す。台から出る流れは勝手に捨てられない。台を広げるか、境界項を残差に含める必要がある。

BGE_balance により $\sum_l F_i(l)=\sum_l R_i(l)$ は必要。BGE_anchor は行和が一致すれば全てを i へ送る写像で分解を構成する。これは代数的存在までで、近距離性も混合評価も保証しない。例えば非零行和を持つ核に対し残差を零と置くことはできない。

## 重みと三次元和

$0<a\le A$, $m>0$, $\sum_i|z_i|\le W$ とする。非負定数 L,C,P,H について次を仮定する。
$$|z_l|\le P a^3,\quad |z_l-z_{b_i(l)}|\le La^4,\quad
|J_i(l)|\le C e^{-ma|l-i|_1},\quad |R_i(l)|\le aH e^{-ma|l-i|_1}.$$
例えば $z_l=a^3 f(al)$ で f が Lipschitz かつ移動が格子単位で一様有界なら差分評価が得られる。BGE_envelope、BGE_sum、BGE_energy が BGC_sum を通じて与える上界は
$$E(x)\le aD,\qquad D=W(LC+PH)(A+2/m)^3.$$
BGC_direct で各対の絶対時間差に必要だった a の因子を、流れの項について重みの空間差分から得る。残差には別の小ささが必要。特に $R=0$ のとき定数重みなら行の寄与は零になる。

## 一段粗視化

BGE_split は $x=y+r$ の交差項 $2T=2(\langle y,r\rangle-\langle Uy,Ur\rangle)$ を明示する。BGE_upper は収縮性による $E(y-r)\ge0$ を使う。$E(y)\le aD,\ \|r\|^2\le aG$ の下で
$$E(y+r)\le2a(D+G).$$
直交性や交差項の符号は不要。さらに $E(y)\ge\alpha\|y\|^2$, $E(r)\ge\gamma\|r\|^2$, $2T\ge-\theta(E(y)+E(r))$, $\theta<1$ なら BGE_coarse は BFN_block により下界
$$(1-\theta)\min(\alpha,\gamma)(\|y\|^2+\|r\|^2)\le E(y+r)$$
も得る。この下界の追加入力を上界に課していない。

## 正距離への接続

BGE_lower は BGE_energy と BGD_lower を合成する。$\langle x,v\rangle\ge\eta>\rho\ge0$, $\|v\|^2\le B$, $\|x\|^2\le M$, $M>0$, $2qaDB\le\rho^2$ の下で
$$\|U^q v\|^2\ge b=(\eta-\rho)^2/M>0.$$
深さ aq、反射した二点の距離は 2aq。BGE_survive は粗視化後の $x=y+r$ で D を $2(D+G)$ に置き換え、BGD_survive に接続する。$0<\delta\le a(q+1)$, $L'\ge0$, $2aL'\le1$, $B/\delta\le L'b$ の下で $C(j)=\|U^j v\|^2$ は
$$0\le C(q)-C(q+1)\le aB/\delta,\qquad C(q+k)\ge b e^{-2akL'}.$$

## 残る実証

調整Wilson列で移動先・流れ・残差を同じ真空差引き核から構成し、重みの差分と両方の指数評価を共通定数で確保することが課題。特に符号付き行和を先に検査する。Yoshida 型の空間混合上界だけからこの相殺は従わない。近接寄与の正の余裕、必要に応じた細かい成分の分散評価も別途必要である。固定強結合域の消失障害を変更しない。複素Hamiltonianとスペクトル測度族の整合性、連続極限の存在、非自明性と正の質量ギャップの同時実証は今回の結論に含めない。
