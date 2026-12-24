# PZ37BGK　Wilson応答の差と共通打切り次数

## 主張

$v,w$ はそれぞれ六つの外部積、$g,h\in SU(2)$ は観測方向とする。BGJ と同じ Haar 確率測度を使う。
$$V_v(y)=\sum_i\chi(yv_i),\quad S_v(g)=\sum_i\chi(g^{-1}v_i),\quad
Z_v=\int e^{\beta V_v},\quad R_v(g)=\frac{\int\chi(yg)e^{\beta V_v}}{Z_v}.$$
$L_{v,N}(g)$ は分子の $N$ 未満の奇数項の和を厳密な $Z_v$ で割る。商のTaylor係数を切る操作や、分母の打切りは扱わない。

### 同一の外部積

BGK_norm と BGK_direction は単位四元数の差の分解を二次行列で証明する。$x=g^{-1}h$、$r=\sqrt{2-2\chi(x)}$ と置くと
$$(I-x)^*(I-x)=r^2 I,\qquad\det(I-x)=r^2.$$
$r=0$ なら $I-x=0$。それ以外では $(I-x)/r$ がSU(2)に属する。左から $g$ を掛け、ある $u\in SU(2)$ に対し全ての $y$ で $\chi(yg)-\chi(yh)=r\chi(yu)$ を得る。逆元での指標不変性と線形性から射影差も $rS_v(u)$ となる。BGK_same は BGJ_control と合成し、
$$|R_v(g)-R_v(h)|\le 2|\beta(S_v(g)-S_v(h))|$$
を与える。射影が等しいと全応答が等しい。個々の応答の消失は不要である。

### 異なる外部積

$\delta\ge0$ かつ全ての $y$ で $|\beta(V_v(y)-V_w(y))|\le\delta$ とする。BGK_mass、weight、ratio、change で、分子を $x,y$、分母を $z,w'$ とすると
$$|x-y|,\ |z-w'|\le\delta(z+w'),\qquad |x|\le z,\quad |y|\le w'.$$
二つの規格化応答の差に $z+w'$ を掛け、$2(x-y)-(x/z+y/w')(z-w')$ に書き換える。これにより分母変化を含む誤差を $4\delta$ に抑える。BGK_joint は
$$|R_v(g)-R_w(h)|\le 2|\beta(S_v(g)-S_v(h))|+4\delta$$
を与える。右辺の射影は両方とも $v$ による。

### 低次奇数和

BGK_uniform の量化順序は $\forall \beta,a,D$（$a,D>0$）、$\exists N\ge2$、$\forall v,g$ である。BGI_cut で次数を先に固定し、BGH_remainder、BGJ_majorant、BGJ_even、BGJ_series から $|R_v(g)-L_{v,N}(g)|\le aD$ を全入力に対し導いた。エネルギーとエントロピーの競合は $(6|\beta|)^n/n!$ の一様上界に現れる。

BGK_low では両側の誤差に $aD/2$ ずつを割り当てる。$|\beta(S_v(g)-S_v(h))|\le aC$、$\delta=aE$、$E\ge0$ のもとで
$$|L_{v,N}(g)-L_{w,N}(h)|\le a(2C+4E+D).$$
$\beta(a)$ が変化すると $N$ も変わり得る。$O(a)$ の結論には列全体で $C,E,D$ が有界であることが必要である。

### Yoshida型混合から行和への接続

BGK_row は有限集合 $s\subset\mathbb Z^3$、中心 $i$、$s$ 内への写像 $b$ を使う。$d$ は $i$ からの格子 $\ell^1$ 距離。$|F(l)|\le C e^{-2mad}$、$0<a\le A,\ m>0,\ C\ge0$ を仮定する。$e^{-mad}\le a$ の遠方で $b^{-1}(l)\cap s=\{l\}$、近接部で集約和が上記の応答差に等しく、その上界が $aC e^{-mad}$ 以下であるとする。BGF_balance、BGF_tail、BGC_row を再利用して
$$a^3\left|\sum_{k\in s}F(k)\right|\le aC(A+2/m)^3$$
を導いた。近接部の仮定は全応答についての条件である。有限奇数和に対する打切り誤差を距離に依存しない定数のまま無限格子上で加算していない。

## 未証明の接続

実際の格子の一リンク条件付き核と六つの向き付き外部積との全配置での同定、二格子相関差を上の近接表示にする構成、調整Wilson列に沿う射影差・外部作用差の一様評価と混合の維持が残る。BGJ の同方向配置での非消失障害は維持される。固定強結合の混合定数を弱結合へ外挿していない。

各格子の Gibbs 測度、OS 完備化、二格子転送作用素、複素 Hamiltonian、スペクトル測度族を変更していない。結合定数、熱浴時間、ユークリッド時間、物理実時間を区別する。連続極限の存在、非自明性と正の物理質量ギャップの同時実証は未完了である。

## 認証履歴

親正本 e6a4d34a19fc971dc510fc980fc0181ab03a9855。R1 は零半径での簡約と絶対値直後の乗算記号の字句境界を修正し、スカラー積の結合順を明示した。 R2 は行列の零判定に必要な ComplexOrder のスコープと複素共役の補題名を修正し、未使用の簡約引数を除いた。 R3 では未解決の証明目標はなく、残った連続タクティクの警告を修正した。全11件の定理文は維持した。

並列認証 #8313 は run 51565604124、runner 1000461527 / 1000461528。正式 #8314 は検証 037f9b4d67df1ab7a33dff2137936080cee3b4e9、run 51567306837。統合 [Lean](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/49ddd8bd081bfcd2c4b040b527cebcacb3a77021/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResponseDifferencesUniformCutoffV5_PZ37BGK.lean) は 49ddd8bd081bfcd2c4b040b527cebcacb3a77021、公開 run 51568644366。11宣言で Classical.choice、Quot.sound、propext の一致を確認。公開時に認証済み成果物を再利用した。
