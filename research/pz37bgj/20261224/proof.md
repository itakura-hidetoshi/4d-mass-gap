# PZ37BGJ　調整Wilson列の低次奇数和と反射による評価

## 結論と量化

六つの外部積 $v_i\in SU(2)$、観測方向 $g$ について $X(y)=\chi(yg)$、$V(y)=\sum_i\chi(yv_i)$、$S=\sum_i\chi(g^{-1}v_i)$ とする。Haar確率測度で
$$Z=\int e^{\beta V},\quad R=Z^{-1}\int X e^{\beta V},\quad
f_n=Z^{-1}\int X(\beta V)^n/n!,\quad L_N=\sum_{n<N,\ n\text{ odd}} f_n.$$

分母は同じ $\beta$ での厳密値を使う。これは分子を展開して規格化した和である。商のTaylor係数や分母も打ち切った商には別の解析が必要である。

任意の $a,D>0$ に対して $|R-L_N|\le aD$ となる $N\ge2$ が存在する。$|\beta S|\le aC$ なら同じ $N$ で $|L_N|\le a(2C+D)$。列全体で $C,D$ が共通なら $O(a)$ となる。$N$ は各入力に応じて選べる。射影条件は十分条件である。

全ての $v_i=g$ かつ $6\beta\ge128$ では $R\ge1/32$。このため $a(C+D)<1/32$ なら誤差条件を満たす全ての $N$ で $|L_N|>aC$。特に $a\to0,\ \beta(a)\to+\infty$ でこの配置を許す限り、全外部入力に一様な $O(a)$ は成立しない。Gibbs平均や二つの応答の差に同じ下界が残るとは言えない。

## 13宣言の証明経路

- trace、reflection は行列式1の二次行列から $\chi(xu)+\chi(x^{-1}u)=2\chi(x)\chi(u)$ を導く。BGGの中心元 $z$ で $T(y)=z(yg)^{-1}g^{-1}$ とするとHaar測度を保存し、$X(Ty)=-X(y)$、$V(y)-V(Ty)=2X(y)S$。
- exp、point、control は反射前後の積分を足し、$|e^x-e^y|\le |x-y|(e^x+e^y)$ と $|X|\le1$ から $|R|\le2|\beta S|$ を導く。両重みの積分がともに $Z$ となるため指数的な損失がない。
- majorant、series、even は $(6|\beta|)^n/n!$ の可和性、優収束、中心元による偶数項消失から $R=\sum_n f_n$ を証明する。
- cut、low は BGI_normalizer の $Z\ge1$、BGI_split と BGHの階乗剰余を使う。低次和の項数を固定する仮定は置かない。
- scalar、aligned、obstruction は $V=6X$ の場合に $t\ge128$、$|x|\le1$ で
$$x^2+2x-5/32\le(x-1/32)e^{t(x-1/32)}$$
を使う。BGGの平均零とBGHの第二モーメント $1/4$ により左辺の平均は $3/32$。下界の定数は最適化していない。

## 同一の外部積での符号付き差への系（紙上の導出、Lean未検査）

$v,\beta$ を共通とし観測方向を $g,h$ とする。単位四元数として $g-h=r u$（$r\ge0,\ u\in SU(2)$）と書く。差が零なら結論は直ちに従う。実部と共役の実線形性から $X_g-X_h=rX_u$、$S_g-S_h=rS_u$。したがって
$$|R_g-R_h|=r|R_u|\le2|\beta(S_g-S_h)|.$$
有限和も同じ $N$ なら $L_N(g)-L_N(h)=rL_N(u)$。$r>0$ で打切り定理を $D/r$ に適用すれば、$|\beta(S_g-S_h)|\le aC$ のとき差の低次和を $a(2C+D)$ 以下にできる。個々の射影が小さい必要はない。二組の外部積が異なるときは分母差も評価する必要がある。

## 文献と適用範囲

- [Haymaker, Singh, Peng, Wosiek, 式(5)–(6)](https://arxiv.org/pdf/hep-lat/9406021#page=4) と [Pennanen, Green, Michael, §2.3](https://arxiv.org/pdf/hep-lat/9804004#page=8) の六つの外部積による一リンク平均と修正Bessel関数比を参照した。今回の証明は行列の恒等式と積分から評価を直接得た。
- [SU(2)の尺度設定](https://arxiv.org/abs/1708.08408) は数値研究であり、[Husung, Marquard, Sommer](https://arxiv.org/abs/1912.08498) のカットオフ効果は対象量と対数補正に依存する。これらから今回の射影条件は自動的に従わない。
- [Shen, Zhu, Zhu](https://arxiv.org/abs/2204.12737) の強結合の相関減衰を参照した。既存の固定強結合のYoshida型混合を $\beta(a)\to\infty$ に外挿していない。

格子の条件付き核と向き付き外部積の同定、二格子での符号付き差、Gibbs平均と距離重みを含むBGFの流れ・行和とBGEの粗視化への接続は残る。各格子のGibbs測度、OS完備化、二格子転送作用素、複素Hamiltonian、スペクトル測度族は変更していない。結合定数は熱浴時間、ユークリッド時間、物理実時間から区別する。連続極限の構成とその非自明性、正の物理質量ギャップの同時実証は未完了。

## 認証履歴

親正本 c14eb880924fc1e6ff36671c84a604b48ce5ef5b。R1 は局所記法の射影、逆元と行列への変換順序、積分関数の型を修正。 R2 は指数関数の等号の場合と最後の不等式の導出を修正。 R3 は予約語と衝突した局所変数を変更。全13件の定理文を維持した。

並列認証 #8308 は run 51545812635、runner 1000461354 / 1000461353。正式 #8309 は検証 0b569502acd8566b19c6eb02cb95e8078091688b、run 51549665394。統合 [Lean](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/e6a4d34a19fc971dc510fc980fc0181ab03a9855/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonOddReflectionBoundsV5_PZ37BGJ.lean) は e6a4d34a19fc971dc510fc980fc0181ab03a9855、公開 run 51551620834。13宣言で Classical.choice、Quot.sound、propext の一致を確認。公開時に認証済み成果物を再利用した。
