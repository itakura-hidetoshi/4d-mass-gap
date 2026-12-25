# 4d-mass-gap ｜ PZ37BHE R3

2026-12-25 JST ｜ [正式PR #8401](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8401) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/cec71c2f98017300608d1e0539f2489627345be0/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralInvolutiveProjectionWilsonTransferV5_PZ37BHE.lean) ｜ [認証記録](record.json)

## 1　同じDLR測度での二つの射影

BHDP R2を直接importした。BHE_exchange は BGV・BGU の交換構成から局所Haar保存対合 $T$ と $\Delta\circ T=-\Delta$ を与える。ここで $\Delta$ は二面の射影差。一般の有限領域 $D$ の許容対合について $r(U)=IW_\beta(D,TU)/IW_\beta(D,U)>0$ とする。BGX_change と BHD_first を用い、連続関数に対する積分公式を測度の等式 $T_*\mu=r\mu$ に拡張した。$r(TU)r(U)=1$ と有界性により、二乗可積分性は合成で保たれる。

可測な実数値 $L^2(\mu)$ 代表元 $f$ に対し $f_T=f\circ T$ と書く。BHE_invariant と BHE_compensated の比較対象は、それぞれの条件をほとんど至る所で満たす可測な二乗可積分関数全体である。

| 比較条件 | 最適射影 |
|---|---|
| $h_T=h$ | $P f=(f+r f_T)/(1+r)$ |
| $r h_T=h$ | $C f=r(f+f_T)/(1+r)$ |

後者は BHE_factor により $h/Z$ の交換不変性に対応する。各射影を $J$ とすると交換による変数変換で交差項が消え、
$$
\|f-h\|_2^2=\|f-Jf\|_2^2+\|Jf-h\|_2^2.
$$
したがって最小値の達成は $h=Jf$ とほとんど至る所で同値。異なる対合の共通不変空間への同時射影は主張しない。

## 2　相殺とWilson重みの比較

$Df=f-Cf=(f-r f_T)/(1+r)$ と書く。この節の $D$ は残差作用素を表す。$(Df)_T=-Df$。連続な $f$ について BGY_tilt と密度変換を用いた BHE_split は、$\Phi(f)=\mathbb E_\mu[f\Delta]$ に対し
$$
\Phi(f)=\Phi(Df),\qquad
2\mathbb E_\mu[(Df)^2]=\mathbb E_\mu[(f-rf_T)^2/(1+r)]
$$
を与える。右辺の分母は一乗である。$g=W_p(1-Z)$、$Q=\mathbb E_\mu[\Delta^2]$ とすると BHE_transfer は
$$
\Phi(W_p)-\Phi(W_pZ)=\Phi(Dg),\qquad
|\Phi(Dg)|\le \sqrt{Q\,\mathbb E_\mu[(Dg)^2]}=:\mathcal L_p.
$$
BHD_cancel、BHDP_dlr、BHDP_delta を再利用し、異なる二つの添字で $|\Phi(W_p Z)|\le12e^{-\beta N}$ を得る。相殺の対象は符号付き平均である。絶対値の平均や二乗平均の消失は従わない。

## 3　経路と作用の競合

BHE_pressure で第2成分が等しいとき $(N,\ell)=(56,18)$、異なるとき $(72,27)$。ここで $\ell$ は StepsU の要素数である。$a>0$ で
$$
\ell e^{-\beta N}\le a\iff \beta N\ge\log\ell-\log a.
$$
$\beta=\kappa(-\log a)+b$ なら $e^{-\beta N}=e^{-bN}a^{\kappa N}$。さらに $a_n>0$ が零に収束し、十分大きな $n$ で $\beta_n\ge\kappa(-\log a_n)$ なら、任意の固定 $L>0$ と $\gamma<\kappa N$ に対し最終的に $L e^{-\beta_n N}\le a_n^\gamma$。指数差が正なので定数 $L$ を吸収できる。$\kappa>1/56$ は両経路で $\gamma=1$ を許す十分条件。境界値では定数を別途調べる必要がある。

## 4　近傍から重み付き行和へ

$u=e^{-mad}$ とする。$u>a$ の近傍で実ブロック和 $M$ と経路係数 $|v_x|\le Lu$ について
$$
\left|M-\sum_x v_x\Phi(W_{p_x})\right|+
\sum_x |v_x|\mathcal L_{p_x}\le a H u,\qquad 12L+H\le C
$$
を仮定する。BHE_near は補償項の総和を $12L u\ell e^{-\beta N}$ で抑え、$|M|\le aCu$ を導く。$u\le a$ の遠方ではブロックが単点で $|F|\le C u^2$ なら同じ評価となる。BHE_uniform は BHD_row に接続し、上記条件が十分先で成立し、$0<a_n\le A,\ m>0,\ C\ge0,\ \kappa>1/56$ のとき
$$
\mathrm{Row}_n\le a_n C(A+4/m)^3,\qquad \mathrm{Row}_n\longrightarrow0
$$
を得る。不等式は十分大きな $n$ で成立する。特定の物理列に対する傾き、近傍表示誤差と射影残差の一様上界、遠方混合の実証は残る。BGJの整列反例、低次奇数項、BGU_tuned の障害は維持する。固定強結合の時間減衰を調整列に移していない。OS構成、転送作用素、Hamiltonian、スペクトル測度族には変更がない。連続極限や正の物理質量ギャップは結論に含めない。

## 5　修復と認証

R1 #8398 の補償射影の分子 $rf+f_T$ は誤り。R2 #8399 で $r(f+f_T)$ に訂正した。定理文の文字列は維持したが、CEを含む主張の意味は変わる。R3 #8400 は積分の関数適用を明示し、連続性の証明を訂正式に合わせた。R2から定義・定理文の変更はない。失敗記録と修復受領書は record.json に収録した。R3 の20定理について別ランナーの二系統、正式CI、Governance、統合先の原文一致、公開受領書を確認した。
