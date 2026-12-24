# PZ37BGL　共有リンクに接する六面とWilson条件付き核

## 同じ格子上での同定

任意の整数四次元格子の辺 $e=(x,\mu)$ と外部配置 $U$ を固定する。AWT の slot 数と AYE の decode を使い、六面への全単射 $p$ と各面における $e$ の位置 $j$ を得る。各面の四つの境界辺は方向または始点が異なる。従って同じ面が二つの位置から重複して数えられることはない。添字集合は $\mathrm{Fin}\,3\times\mathrm{Bool}$ で、列挙の特定の順序に依存しない。

面の語を $ABC^{-1}D^{-1}$ とすると、位置 $0,1,2,3$ の順に、共有辺を除いた向き付き積は

$$
BC^{-1}D^{-1},\quad C^{-1}D^{-1}A,\quad
B^{-1}A^{-1}D,\quad CB^{-1}A^{-1}.
$$

負向きの出現では語全体を反転する。BCO の共役不変性と BGH の反転不変性から、どの位置でも規格化指標は $\chi(yv_i)$ になる。ここで $y$ は置換後のリンク、$v_i$ は上の積である。六面作用は $6-P_v(y)$、$P_v(y)=\sum_i\chi(yv_i)$ となる。

AYF の単集合上の積Haar測度を評価写像で押し出し、AYY の single_expectation に代入する。共通因子 $\exp(-6\beta)$ を約分すると、すべての連続実数値観測量 $f$ に対して

$$
K_{\beta,\{e\}}f(U)=
\frac{\int f(U[e\gets y])\exp(\beta P_v(y))\,dy}
{\int \exp(\beta P_v(y))\,dy}.
$$

特に面指標の条件付き期待値は BGK の応答そのものである。この結果は各外部配置で成立する。

## ゲージ整列と外部作用

$d(g,h)=\sqrt{2-2\chi(g^{-1}h)}$ は単位四元数の弦長である。BGK の方向分解から $|\chi(yg)-\chi(yh)|\le d(g,h)$、BDJ の共役不変性から $d(kgl,khl)=d(g,h)$ を得る。共通の左右の積は評価から除ける。

$e$ の終点を $x'$ とする。比較する配置 $V$ をゲージ変換 $h$ で整列し、$w$ を変換後の六つの積とする。$s$ の外で $v_i=w_i$ なら BCO の作用不変性により

$$
|\beta(P_v(y)-P_{V}(h(x)^{-1}y h(x')))|\le
|\beta|\sum_{i\in s}d(v_i,w_i).
$$

ここで $P_V$ は変換前の $V$ から得るポテンシャルである。共通項は厳密に消え、完全に整列すれば右辺は零となる。任意の二配置を近づけるゲージの存在や一様な狭義縮小は仮定していないし、導いてもいない。

## 同じ核の二面差

$Q(g)=\sum_\ell\chi(g^{-1}v_\ell)$ と書く。相異なる $i,k$ に対し、反転対称性により $Q(v_i)-Q(v_k)$ のうち $\ell=i,k$ の二項は合わせて零となる。残る四項を弦長で評価すると

$$
|Q(v_i)-Q(v_k)|\le4d(v_i,v_k),\qquad
|K\chi_i-K\chi_k|\le8|\beta|d(v_i,v_k).
$$

第二式は BGK_same による。さらに $a,D>0$ に対し BGK_uniform を許容誤差 $aD/2$ で一度使えば、全配置・全対に共通の $N\ge2$ が存在し、同じ分母で規格化した $N$ 未満の奇数項の符号付き和の差は $8|\beta|d(v_i,v_k)+aD$ 以下になる。

これは各実数 $\beta$ での一般評価である。調整列で $|\beta(a)|d(v_i,v_k)=O(a)$ が成り立てばこの差は $O(a)$ になる。個々の奇数項や単独の和の消失は従わない。調整列上の幾何学的入力、Yoshida 型混合に必要な重み付き行和の一様評価、連続極限と物理質量ギャップは未解決である。固定強結合の混合定数は外挿していない。Gibbs 測度、OS 完備化、二格子転送、複素 Hamiltonian、スペクトル測度族を変更せず、熱浴更新をユークリッド時間や実時間の発展と同一視しない。

## 認証履歴

親正本 49ddd8bd081bfcd2c4b040b527cebcacb3a77021。R1 #8315 は局所記法の事前検査、反転等式の簡約後の True、積測度の全質量の処理で失敗。ite と Singleton.singleton に展開し、修復時に元の表記からの限定変換を検査。14定理の文は維持。 R2 #8316 で Chart の全称量化の記法が事前検査に失敗。点ごとの境界等式を関数等式に書き、funext と congrFun で往復。observe の余分な rfl も削除。

並列認証 #8317 は run 51574094750、runner 1000461639 / 1000461638。正式 #8318 は検証 bb9902298ed64d1dad9dba6e23a4604e2e3f902a、run 51575571552。統合 [Lean](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/a97fbb037e2273703813a4657c6c03b531ae8999/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralOrientedStapleKernelGeometryV5_PZ37BGL.lean) は a97fbb037e2273703813a4657c6c03b531ae8999、公開 run 51576587140。14宣言で Classical.choice、Quot.sound、propext の一致を確認。公開時に認証済み成果物を再利用した。
