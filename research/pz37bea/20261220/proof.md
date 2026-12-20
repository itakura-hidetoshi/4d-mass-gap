# BEA R4　二格子転送作用素から複素物理Hamiltonianへのスペクトル移送

正本 `8dc37765ef62e7f91f753b3ae2cb65d2feb3ae0b` の `p4Q2PZ37BEA_joint` は、$0<|\beta|\le 1/6912$ で次の包含を与える。$T=B^2|_E$ は物理励起空間 $E=(\ker B^2)^\perp$ 上の有界作用素、$Q$ は真空を含む複素物理空間でのHamiltonianのグラフである。

$$
r\in\sigma_{\mathbb R}(T),\quad r>0
\quad\Longrightarrow\quad
m(r)=-\tfrac12\log r\ge\tfrac7{23040},\qquad m(r)+0i\in\sigma_{\mathbb C}(Q).
$$

左辺には有界作用素環の実スペクトルを用いる。右辺は、$(x,f+zx)\in Q$ と $Rf=x$ がすべての $f,x$ について同値になる有界複素線形作用素 $R$ が存在しないことを表す。

## 有界な関数への移送

BEA_calculus では $r\in[0,1]$ を固定する。多項式 $p$ に対して $p(r)\in\sigma_{\mathbb R}(p(T))$ が成立する。実連続汎関数計算 $\Phi$ の多項式との一致と、可逆元の集合の開性により、条件 $f(r)I-\Phi(f)$ が非可逆である連続関数 $f$ の集合は閉で多項式を含む。Weierstrass近似により任意の連続関数に拡張できる。

$\|T\|\le e^{-7/11520}$ より正のスペクトル点 $r$ はこの区間に入る。BDNの連続関数 $g(0)=0$、$g(s)=2/(2-\log s)$（$s>0$）に適用すると

$$
(1+m(r))^{-1}=g(r)\in\sigma_{\mathbb R}(G),\qquad G=\Phi(g)=(I+L)^{-1}.
$$

零で発散する対数そのものを閉区間上の連続関数として用いる必要はない。

## 直和座標での逆作用素

$t=m(r)$、$c=1+t>0$ とする。真空と励起の直和座標で $0\oplus L-tI$ に全域有界逆 $R$ があると仮定し、$Dx=\operatorname{pr}_2 R(0,x)$ と置く。BEA_compress は $Lu=y$ と $G(u+y)=u$ のグラフ同値から

$$
G(x+cDx)=Dx,\qquad D(x-cGx)=Gx
$$

を導く。実際、前者には $L(Dx)=x+tDx$ を用いる。後者には $L(Gx)=x-Gx$ と $R(0,x-cGx)=(0,Gx)$ を用いる。

BEA_unit は $(I-cG)(I+cD)=(I+cD)(I-cG)=I$ を証明する。よって $c^{-1}I-G$ は可逆になり、上のスペクトル所属に反する。BEA_pole と BEA_map はこの背理法と $\log r\le-7/11520$ を合わせる。

## 同一証人での物理空間への移送

BEA_graph は直和座標と実物理グラフ $P$ のレゾルベント同値、続いて $P$ と複素グラフ $Q$ の実軸上のレゾルベント同値を使う。BEA_lift ではこの同値を持つ実グラフと同じ半群を選び、BDT・BDUで複素化する。BDV・BDW・BDXを再適用して同一の測度、OS像、転送作用素の相関公式と零時刻の補正も保持する。

BEA_signal はBDZで得た中心化した空間的plaquetteの偶数時刻相関 $C_n$ に適用する。$r=\lim_n C_{n+1}/C_n>0$ は $T$ の実スペクトル点なので、この相関列の極限有効質量は複素物理Hamiltonianの正のスペクトル点となる。係数 $1/2$ は二格子の時間差による。

## 範囲と検証

逆向きのスペクトル包含、全物理空間の正のスペクトル下端との一致、固有ベクトルの存在、連続体極限は結論に含めない。

[診断PR #8158](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8158) のR1で親履歴の指定を誤り、R2で検査対象をBDZ R1・R2に訂正した。R1とR2の候補は同一。R3は変数 G と局所記法の衝突を避けるため «G» と表記し、元の8定理の文のうち5件がそのまま一致、変数表記の正規化後は8件が一致した。補助定理 BEA_lift を加えた。R4で証人の参照と取り出し方を修正し、R3の9定理の文を全て維持した。全版で局所記法と設定は同じである。

実Lean MCP全文評価の後に直接Leanで検査し、別runnerで同じ手順を再実行した。[正式PR #8159](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8159) には認証済みLeanファイルのみを追加した。各版のZIP、公理集合、修復履歴と公開受領書の照合結果は [record.json](record.json) に記録した。
