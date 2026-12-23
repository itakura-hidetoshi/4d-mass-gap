# PZ37BFK　スペクトル測度の2次Rényiエントロピー

非零の有限正 Borel 測度 $\rho$、総質量 $M=\rho(\mathbb R)$、幅 $h>0$ に対し、$I_{k,h}=[kh,(k+1)h)$ とする。

**prob**　整数部分で区間を一意に選び、可算加法性と有限性から $M>0$ および $\sum_k p_k=1$ を得る。ここで $p_k=\rho(I_{k,h})/M$。

**collision**　BFJ_bounds の収束を再利用して $\sum_k p_k^2=P_\rho(h)/M^2$ を得る。少なくとも一項は非零なので二乗和は正であり、対数が定義できる。

**scale**　自然対数で $H_2(h)=-\log\sum_k p_k^2$ とおく。各 $h>0$ と任意の実数 $D$ で
$$H_2(h)\ge\log(1/h)-D\quad\Longleftrightarrow\quad P_\rho(h)\le e^D M^2h.$$

**iff**　十分小さい全ての正の幅で同じ定数 $D$ を使えることが $P_\rho(h)=O(h)$ と同値である。逆向きで $P_\rho(h)\le Ch$ から $D=\log((C+1)/M^2)$ を選ぶ。BFJ_iff により近接対の線形上界、物理実時間相関の二乗可積分性、BFH の二進時間区間の総和可能性とも同値。単なる次元の極限が1であることから一様な加法定数は仮定しない。

**family・joint**　BFJ の同一 Gibbs 測度、OS 完備化、転送作用素、複素 Hamiltonian、ゲージ不変局所測度族で、非零性とエントロピー下界があれば絶対連続性、非零絶対連続成分、正エネルギー集合の無限測度、半直線、本質スペクトル所属、特異 Weyl 列、非 Fredholm 性、非孤立性を得る。該当する観測量の実在は未証明。熱浴のエントロピーとの比較も未証明であり、連続極限の仮定にはしない。

## 認証記録

[診断PR #8234](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8234) の [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51253544338) で両runnerの Lean MCP、直接Lean、比較検査に成功。6宣言の公理集合は Classical.choice、Quot.sound、propext。

[正式PR #8235](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8235) の [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51259343741) と [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51263586114) が成功。正本 176b3d93d33dc587017b7e3a84efe433e4782209 で同一のLeanソースを確認。verify.py は証拠パック内のファイルの SHA-256 とZIPのCRCを確認する。Lean再実行は含まない。
