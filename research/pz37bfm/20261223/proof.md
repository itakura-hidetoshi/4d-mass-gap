# PZ37BFM　正のユークリッド時間で有限エネルギー帯を検出する

連続極限計画 B と E。親は [BFL R3](https://github.com/itakura-hidetoshi/4d-mass-gap/commit/f9b2d0b5ada72e6565cb081ce587c918de2de638)。以下の時間は物理単位に直したユークリッド時間。熱浴の時間や BFI の Fourier 変換に現れる物理実時間とは区別する。

## 一般定理

**bound・tail**　$\rho$ を有限正測度、$\rho$ についてほとんど至る所で $x\ge m\ge0$ とし、$\rho(\mathbb R)\le B$ とする。$t\ge0$ では $e^{-tx}\le1$ が可積分性と $C(t)=\int e^{-tx}\,d\rho\le B$ を与える。区間内では 1、上側では $e^{-tM}$ を使い
$$e^{-tx}\le {\bf1}_{[m,M]}(x)+e^{-tM},\qquad
\rho([m,M])\ge C(t)-Be^{-tM}.$$
端点の原子を含める。この評価に絶対連続性は要らない。

**cutoff・sequence**　$C(t)\ge\varepsilon>0$ なら $B\ge\varepsilon$。$0<s\le t$ に対し $M=\log(2B/\varepsilon)/s$ は非負で $Be^{-tM}\le Be^{-sM}=\varepsilon/2$。従って $\rho([m,M])\ge\varepsilon/2$。固定時刻では $s=t$。$\tau_n\to t>0$ では最終的に $\tau_n\ge t/2$ なので $M=2\log(2B/\varepsilon)/t$ が列に共通する。支持、総質量、相関下界はいずれも最終的に成立すればよい。

**limit**　同じ $\rho_n,\tau_n$ に対する $C_n(\tau_n)$ が実内積空間の $\langle x,Sx\rangle$ に収束するなら、上の下界から $\langle x,Sx\rangle\ge\varepsilon$、従って $x\ne0$。$S$ は有界線形作用素。極限 OS で使うには $x$ が同じテスト観測量の励起像であり $S$ が極限半群であることと、この行列要素の収束が別に必要である。

## 固定強結合への適用

**obstruction**　BFL_clock と BFL_vanish を適用。$a_n>0,\ a_n\to0,\ 2a_n k_n\to t>0$ とする。$q_n$ が一様有界で、同じ相関が BFL の関係 $R_n$ を満たし $0\le C_n\le q_n e^{-7k_n/11520}$ なら上記の正の下界は不可能。BFL_joint が強結合域で与える関係を使える。物理エネルギーに換算した積分がその関係に入ることを same という明示的な仮定にした。別の観測量を選んで上下界を合成することはできない。

## E　空間プラケットの検討

親の SeedY、ShapeY、SignalZ を照合した。方向 0 と 2 の入替えで面 (0,1) を空間面に移す。中心化した観測量は反射不変、平均ゼロであり、偶数格子間隔の相関 $D_n(j)$ は正で比が単調増加する。各格子での正値性から列に一様な下界は出ない。例えば正規化後でも $D_n(j)/D_n(0)\le e^{-7j/11520}$ である。

次の候補はコンパクトな台をもつ固定試験関数 $f$ と固定物理時間 $s>0$ を使い、$2a_n l_n\to s$ として正時間側に置く空間平均
$$F_n=Z_n a_n^3\sum_{z\in\mathbb Z^3} f(a_n z)
(P_n(2l_n,z)-\mathbb E_n P_n(2l_n,z)).$$
$P_n$ は上の空間プラケット。$v_n$ をその OS 励起像とする。反射面から離し、反射した挿入との接触を避ける。$Z_n$ は未決定。単一プラケットの下界を符号のある平均に移すには交差項の制御が必要になる。

調整した Wilson 列で試す具体的な十分条件を $A_n(j)=\langle v_n,T_n^j v_n\rangle$ で書く。$0<b\le A_n(0)\le B$ と $A_n(1)\ge e^{-2a_n L}A_n(0)$ が同じ列で最終的に成立し、比の単調性があれば、$L\ge0$ に対し
$$A_n(k_n)\ge b e^{-2a_n k_n L}\ge b e^{-(t+1)L}>0$$
が最終的に成立する。これは解析上の目標を一段の評価に絞る十分条件であり、BFM の認証対象外。固定強結合では一段比の上限が 1 未満の定数なので成立しない。調整列ではエネルギー・エントロピー競合と Yoshida 型空間混合からどこまで平均の分散と時間差を制御できるかが未解決である。

## 極限理論

繰り込み、調整列の構成、極限 OS 空間の構成、観測量の収束、極限の非自明性と正の質量ギャップはいずれも未証明。有限帯の質量下界だけで測度全体の緊密性や最軽量固有状態の存在も主張しない。

## 修復の記録

R1 の両 runner で tail の積分加法性の書換えに失敗した。R2 で Pi.add_apply を用いて関数の和を点ごとの和に展開した。6定理文と局所記法は不変。両 runner の修復受領書と R1 の両アーカイブの全メンバーのハッシュを照合した。

## 認証記録

[診断PR #8238](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8238) の [並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51313160570) で両runnerの Lean MCP、直接Lean、比較検査に成功。6宣言の公理集合は Classical.choice、Quot.sound、propext。

[正式PR #8239](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8239) の [正式CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51315143574) と [公開CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51316605416) が成功。正本 27bf8b7caee4bd63b1f8ac69f2dc1a6b734a6e6c で同一のLeanソースを確認。verify.py は証拠パック内のファイルの SHA-256 とZIPのCRCを確認する。Lean再実行は含まない。
