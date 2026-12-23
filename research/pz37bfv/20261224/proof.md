# PZ37BFV R1 — 全正時間の行列要素からレゾルベントの複素対角積分表示へ

2026-12-24 JST ｜ 正式PR #8263 ｜ 親 BFU R1 05ee85fe4cf6e8098c5d2fae0d8877f75d26d5d0

## 結論

同一の有限正測度族 $\mu_x$ を全正時間で使う。$\mu_x((-\infty,0))=0$ と
$$C_x(u)=\operatorname{Re}\langle x,T(u)x\rangle=\int e^{-su}\,d\mu_x(s)\qquad (u>0)$$
を仮定する。グラフ $Q$ と有界複素線形作用素 $R$ の関係および以下の時間発展条件から、
$$\langle x,Rx\rangle=\int (1+s)^{-1}\,d\mu_x(s)$$
を複素数の等式として得た。右辺は実積分の複素数への埋め込み。BFU_gap の対角積分表示は BFV_gap の入力から外れた。

## 入力の範囲

- 各 $T(u)$ は複素Hilbert空間上の有界複素線形作用素。$T(0)=I$。各実行列要素 $\operatorname{Re}\langle x,T(u)y\rangle$ は零で右連続かつ正時間上で絶対値が有界。上界は $x,y$ に依存してよい。
- 生成子との整合性は $(y,z)\in Q$ に対する弱い微分式
$$\frac{d}{du}\operatorname{Re}\langle x,T(u)y\rangle=-\operatorname{Re}\langle x,T(u)z\rangle\qquad(u>0)$$
として与える。Leanの関数は実数全体に定義するが、負時間の値は使わない。半群積則そのものは証明に不要で、微分式を積則から導く工程はここでは行っていない。
- 実部の表示には全 $x$ で $(Rx,x-Rx)\in Q$ があれば足りる。複素表示ではさらに $Q\subseteq Q^*$ を使う。ギャップ定理では BFU と同じく閉自己共役グラフと $Rf=x\iff(x,f-x)\in Q$ を仮定する。レゾルベントの存在自体はこの段階で構成していない。

## Lean宣言の依存関係

各名称には MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_ が付く。

1. **kernel** は $s\ge0$ に対して $e^{-u}e^{-su}=e^{-(1+s)u}$ と変形し、実指数関数の広義積分から $1/(1+s)$ を得る。
2. **swap** は正時間のルベーグ測度と有限正測度の積に関して、ほとんど至る所で $0\le e^{-u}e^{-su}\le e^{-u}$ を示す。右辺は積測度で可積分。Fubini と kernel により
$$\int_0^\infty e^{-u}\left(\int e^{-su}\,d\mu_x(s)\right)du=\int(1+s)^{-1}\,d\mu_x(s).$$
3. **decay** は有界な $F$ に対し $-e^{-u}F(u)\to0$ を両側からの評価で導く。
4. **primitive** は $F'=F-C,\ C\ge0$ と零での右連続性、有界性を使う。$(-e^{-u}F(u))'=e^{-u}C(u)$ に非負導関数の広義積分定理と decay を適用し $\int_0^\infty e^{-u}C(u)\,du=F(0)$ を得る。
5. **diag** は $F(u)=\operatorname{Re}\langle x,T(u)Rx\rangle$ を選ぶ。グラフ上の $z=x-Rx$ に微分式を適用して $F'=F-C_x$。全正時間の表示から $C_x\ge0$。primitive と swap を同じ $\mu_x$ で結ぶ。
6. **complex** は BFT_symmetric により $R^*=R$ を再利用し、内積の共役対称性で虚部が零と示す。実部は diag による。
7. **gap** は $P((-\infty,0))=0$ と $\mu_x(A)=\|P(A)x\|^2$ から測度の負半直線上の消失を得る。diag の出力を BFU_gap へ渡し、複素レゾルベントの存在しない点が $[m,\infty)$ の複素像に含まれることを示す。BFU の帯域・重み、BFT の反射と可換性、BFS のグラフ条件、BFR の帯域計算と BFQ のスペクトル移送を再利用する。

## 量化と未解決部分

全正時間の積分表示は極限側でレゾルベントを識別するために使う。格子列からの指数上界は一つの正時間 $t$ でよい。共通テスト空間からの線形像の稠密性、各テストベクトルでのノルムと相関の収束、$\tau_n\to t>0$ と十分後の $0\le C_n\le e^{-m\tau_n}N_n^2$、同じ射影測度族の整合性を維持する。

これは励起空間上の条件付き定理である。$m>0$ のとき零も排除するが、励起空間が非零であることには BFM の正時間相関下界等を別途要する。固定強結合の BFL の障害、調整Wilson列での連続極限構成、エネルギー・エントロピー競合とYoshida型空間混合からのプラケット分散と一段時間差の評価は未解決。ここでの時間はユークリッド時間である。

## 認証

診断PR #8262、並列認証 51437553883、正式CI 51439289137。初回成功、修復なし。各宣言の依存公理は Classical.choice、Quot.sound、propext。両runnerの照合結果、正式生成物、公開受領書とハッシュは record.json に収録。

正本 dd58effe43a937592e26b118449479756a21b0a3 ｜ 公開 51440315088
