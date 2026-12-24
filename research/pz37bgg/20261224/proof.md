# PZ37BGG　隣接空間プラケットの対合と一リンク展開の選択則

[正式PR #8296](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8296) ｜ [Lean正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/09a76cade81ba123f0429350b07c56573c306452/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralAdjacentHaarGaugeWordBoundsV5_PZ37BGG.lean) ｜ [認証記録](record.json)

PZ37BGG R3 #8295 で12定理を認証。独立runnerとSandboxの比較、正式CI、マージ時の生成物再利用と読戻しを確認。正本 09a76cade81ba123f0429350b07c56573c306452、正式検証head bbd219c94d78e7149dd18d7ac3e9484e84d915e4。許容公理は Classical.choice、Quot.sound、propext のみ。

## 設定

同じ格子上で方向 0 をユークリッド時間とし、空間方向 1,2 に沿う面を使う。$\chi(g)=\operatorname{Re}\operatorname{tr}(g)/2$ は既存の SU(2) 規格化指標。正規化Haar積分を用いる箇所と無限体積Gibbs測度を用いる箇所を明記する。

## 幾何学と先頭項

BGG_pair と BGG_swap は任意の頂点 x に対し基点が $x,x+e_2$ の二面を構成する。第一面の境界辺 2 と第二面の境界辺 0 は同じ格子リンクである。面の二値ラベルを反転すると固定点のない対合となり、BGF_cancel による対平均が使える。交換だけから符号の反転は出ない。

BGG_odd は BCU_face の $z=-I$ と BCO_character から $\chi(zy)=-\chi(y)$ を得る。BGG_anti は測度を保つ変換の下で反転する可積分関数の積分が零であることを使う。BGG_haar と BGG_faces は第一面の辺 0 のみを y に置換し、残るリンクを任意に固定したまま
$$\int W_p(U_y)W_q(U_y)\,dy=\int\chi(yg)c\,dy=0$$
を示す。これは自由な一リンクのHaar積分であり、相互作用を含む条件付き密度を掛けた後の消失を仮定しない。同一面の二乗にもこの議論は適用できない。

BGG_gauge は固定強結合 $|\beta|\le1/6912$ と既存の定常性仮定の下で BCP_invariant を適用する。開いた経路の始点だけを z で変換し、BCO_transport と BCO_closed で、異なる端点を結ぶ経路の指標と閉じたプラケットの積の期待値を零とする。閉ループ同士ではゲージ変換による符号反転はない。

## 挿入次数と残存項

$$I_n(g,v)=\int\chi(yg)\prod_{j=1}^n\chi(yv_j)\,dy.$$
BGG_even は n が偶数なら $I_n=0$ を示す。中心変換で $n+1$ 個の指標すべてが反転する。奇数次は残り得る。BGG_bound は AWJ の指標上界から全次数で $|I_n|\le1$ を示す。

BGG_count で、項を長さ n の語に単射で符号化できれば個数は $6^n$ 以下。文字は三つの横方向と二つの側に対応する Fin 3 × Bool であり、実際の展開がこの単射を備えることは入力である。BGG_suppression は $0<B,\ |\beta|\le B$ の下で一項を $B^n/n!$ で抑える。したがって独立に
$$S_n=\log(6^n),\qquad E_n=\log(n!)-\log(B^n)$$
と取れる。BGG_residual は $|c_j|\le Hu$ と $E_n-S_n\ge\log(1/a)$ の下で BGF_entropy を使い
$$\left|\sum_j c_j\frac{\beta^n}{n!}I_n(g,v_{\mathrm{code}(j)})\right|\le aHu$$
を得る。ここで E は係数の抑制指数であり、Hamiltonian の固有値と同一視しない。

## 適用の境界

固定した正の B と n では $(6B)^n/n!\le a$ は $a\to0$ で維持できない。特に一次では $6B\le a$ が必要となるのはこの十分条件についてである。低い奇数次の消去・追加抑制と高次数の総和を分けて調べる必要がある。例えば $g=v_1=1$ なら一次積分は $\int\chi(y)^2\,dy$ で、連続性、単位元での値 1、Haar測度の開集合正値性から正である。この例は解説上の議論である。

同一の調整Wilson列で真空差引き二格子核をこの展開へ移し、分母の規格化、各次数の総和、近接集合の被覆と残差の一様評価を証明することは未完了。熱浴時間・物理実時間には移送していない。OS完備化、複素Hamiltonianとスペクトル測度族の整合性を含む極限構成は別途必要である。

## 修復履歴

R1 #8293、run 51518352620 は両runnerで NearP の条件式の記法事前検査とゲージ輸送の書換えに失敗した。R2 は NearP 一箇所に限って quotPrecheck を一時解除し直後に復帰。指標の内部の経路積を明示して書き換えた。12定理の文と記法の定義は維持。

R2 #8294、run 51519595486 は両runnerでLean検査に成功したが、BGG_pair の公理集合が Quot.sound と propext のみとなり、標準3種との完全一致を求める認証条件で停止。R3 では面の位置の不一致を実数座標に移して証明した。認証条件を維持し、R2の診断が空であることと公理差分を両方の記録で照合した。
