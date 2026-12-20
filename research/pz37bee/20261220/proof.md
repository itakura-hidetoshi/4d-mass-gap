# BEE R5　同一の無限体積 Gibbs 測度上での熱浴評価と物理質量ギャップ

2026年12月20日 JST ／ [正式 PR #8167](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8167) ／ [診断 PR #8166](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8166)

## 同じ測度を使うための証明

$\mathrm{Law}_\beta(\mu)$ は、任意の有限辺集合 $F$ で Wilson の Gibbs 核を作用させても $\mu$ が変わらないという条件である。以下は固定格子上の結果である。

1. **p4Q2PZ37BEE_thermal** は、BDA_joint の測度を固定した後の存在命題を定義する。熱浴の局所部分代数、$L^2$ 半群、エネルギー形式、$L^1$ 半群、ゲージ対称性、並進混合、閉 Wilson loop の評価を同じ存在量化の中に残した。
2. **p4Q2PZ37BEE_transport** は $|\beta|\le 1/6912$ と $\mathrm{Law}_\beta(\mu)$ を満たす確率測度を仮定する。BDA_joint の測度を $\nu$ と書く。BDG_measure による $\mu=\nu$ で上の命題全体を移送する。これにより $\nu$ に依存する関数空間と作用素も同時に移る。別に選んだ二つの半群の一意性は用いない。
3. **p4Q2PZ37BEE_common** は同じ $\mu$ で BDC_site を適用する。時刻零反射 $\Theta$ の測度保存と、非負時刻の有限辺に依存する実連続関数について $\int f(U)f(\Theta U)\,d\mu(U)\ge0$ を得る。さらに $1-72|\beta|\ge95/96$ を示す。
4. **p4Q2PZ37BEE_joint** は $\beta\ne0$ を追加し、BED_joint から得た測度と核不変性に common を適用する。BED の SignalY と Law の後に新しい連言を挿入し、残りの結論をそのまま返す。特に物理部分空間、二格子転送作用素 $T$、複素 Hamiltonian のグラフ $Q$ は BED の同じ証人である。

## 評価の読み方

熱浴時間を $t\ge0$ とする。平均零の $L^2$ ベクトルのノルム収縮率は $1-72|\beta|$、非負の $L^2$ 関数のエントロピーの減衰因子は $e^{-7t/20}$ である。局所関数の支持を $J,F$ とし、$k>0$、$J\cap\mathrm{Ball}(F,k-1)=\varnothing$ を仮定する。$|f|\le a,\ |g|\le b,\ a>0,\ b\ge0$ なら、熱浴の連結相関に対する Yoshida 型上界は

$$
2ab\left[(1+4|F|)\sqrt{2h}+|J|/9\right]\exp(-7t/80-7k/23040),
\qquad h=\mathrm{BathCost}(\mu,f,a)\le\log 2.
$$

定理はこれと時間収縮上界との最小値を保持する。ここでの距離パラメータ $k$、熱浴時間 $t$、OS 相関の偶数格子時刻 $2n$、物理半群の実時間はそれぞれ区別する。

$0<|\beta|\le1/6912$ のとき、正の物理スペクトル下端は

$$
m_{\rm gap}=-\tfrac12\log\|T\|=\inf_{u:\,C_u(1)>0}\left(-\tfrac12\log r_u\right)\ge7/23040,
\quad r_u=\lim_{n\to\infty}C_u(n+1)/C_u(n).
$$

$C_u$ は非負時刻の実連続局所観測量の連結 OS 自己相関である。$C_u(1)=0$ なら正の添字で全項が消える。正信号の場合、下端達成の必要十分条件は $r_u=\|T\|$ である。下限の対象は全局所族である。ゲージ不変族に限定した下限、指定 plaquette の下端達成、下端固有状態、連続体極限は今後の課題である。

## 検証履歴

R1 は SiteEE の全称量化に関する記法検査、R2 は評価器の参照文字列、R3 は直接 Lean の420秒上限、R4 は親証拠の検査順序で停止した。R3 では実 Lean MCP が3定理を確認した。R4 で熱浴命題の本体を変更せず1定義として共有し、R5 で検査順序を修復した。R5 の候補は R4 とバイト単位で一致する。

[Sandbox](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50610886459) と [独立認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50612475388) は異なる runner で実行した。両方の実 Lean MCP と直接 Lean で、1定義と3定理の各公理集合が Classical.choice、Quot.sound、propext と一致した。実行識別子と証拠ハッシュは同じディレクトリの record.json に収録した。
