# PZ37BFA　正の実エネルギースペクトルの加法閉性と非有界性

無限体積 Wilson SU(2) 格子系、$0<|β|≤1/6912$ を対象とする。BEZ_joint で得た Gibbs 測度、OS 完備化、二格子転送作用素 $T$、複素物理 Hamiltonian と局所スペクトル測度族を使う。$E$ は正の実エネルギースペクトル、$b=\min E>0$ とする。

## 離した二つの観測量

$C_u(n)$ は物理時間 $2n$ の中心化相関。$u,t$ の平均をそれぞれ引いた $w,p$ を使う。BEZ_center により中心化の前後で相関曲線は変わらない。$v_k=w\,\tau_kp$ は正時間側の局所観測量である。有限支持の和集合を使い、反射と時間並進が空間第1方向の並進と可換であることを確かめる。

$G_w(X)=w(\Theta X)w(\mathrm{Tr}(-2n e_0)X)$ と書く。積の平均は有限距離で消えるとは限らない。そこで BEY の二乗極限の計算を二つの入力へ拡張し、エネルギー・エントロピー競合と Yoshida 型混合から得た Gibbs 空間混合を二度使う。

$$C_{v_k}(n)=\langle G_w\,\tau_kG_p\rangle-\langle w\,\tau_kp\rangle^2\longrightarrow C_u(n)C_t(n).$$

極限は固定した $n$ ごとに取り、熱浴時間と区別する。

## 局所相関からスペクトル全体へ

任意の局所観測量について $a C_u(3)+b' C_u(2)+c C_u(1)≥0$ が成り立つとする。BED_center と BDG_dense を使い、この不等式を真空直交空間上のすべてのベクトルに連続性で拡張する。$T$ の作用する部分空間へ制限すると、$P(X)=aX^3+b'X^2+cX$ について $\langle x,P(T)x\rangle≥0$ となる。

$M=\|P(T)\|$ と置く。自己共役な $M I-P(T)$ の Rayleigh 商の絶対値は $M$ 以下である。多項式のスペクトル写像により、各 $r\in\sigma_{\mathbb R}(T)$ で $M-P(r)\le M$、したがって $P(r)≥0$ を得る。局所有効質量が全スペクトルで稠密という追加仮定を置かずに済む。

## 二回の適用

正の転送スペクトル点 $r,t$ を取り、$q=rt$ がスペクトル外だと仮定する。閉性から、ある $ε>0$ について支持上で $(x-q)^2≥ε^2$。ReductionEF によるゲージ平均と BEZ_window の $n=1$ を使い、空間距離を無限大へ送ると

$$0\le C_u(3)C_v(3)-2q C_u(2)C_v(2)+(q^2-ε^2)C_u(1)C_v(1).$$

一方の観測量を固定して先の多項式の議論を適用し、残る観測量についてもう一度適用する。すると

$$0\le r^3t^3-2q r^2t^2+(q^2-ε^2)rt=-ε^2rt<0.$$

ゆえに $rt\in\sigma_{\mathbb R}(T)$。$e^{-2(x+y)}=e^{-2x}e^{-2y}$ と正エネルギーのスペクトル対応を使うと $E+E\subseteq E$ となる。帰納法から任意の $x\in E$ と正整数 $n$ に対し $nx\in E$。特に $nb\in E$ なので $E$ は上に有界でない。

これだけでは個々の点の固有値性、半直線全体の包含、下端の孤立性、散乱状態の構成、連続体極限は確定しない。

## 検査履歴

最初の診断 PR #8211 は旧 BEZ 診断ブランチを親にしたため、実行 50988874092 の両ジョブが proof tree 検査で停止した。Lean 実行前のため ZIP は生成されず、ジョブ情報とエラー抜粋を保存した。PR を閉じ、BEZ 正本 a44e444b6a770bf5636ac9784630f6566eb8bf97 直上で診断 PR #8212 を作成した。

[正本直上の R1](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50989016854) はスペクトルノルム評価の非自明性の不足と最終定理の観測時間超過で停止した。BEA と同様にスペクトル点が与えられた空間の非自明性を導出した。[R2](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/50995363930) は両 runner で診断が0件だったが、1323行目で観測上限に達し、終端の公理監査が得られなかった。R3 ではスペクトルの閉性と実数上の推論を個別に証明し、複雑な作用素型の具体化を最後に行うよう変更した。診断 PR 更新時に過去版のワークフローも起動される。認証対象の版と区別して記録する。

[R3 の並列認証](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51002447130) は診断 HEAD 222db72115979a5a3a031f4d58355d0e98841bd3 で成功した。Sandbox runner 1000457247、独立 runner 1000457250 で全8宣言を照合した。各宣言の公理集合は Classical.choice、Quot.sound、propext の3件。旧版の再実行 50995363631、51002446871、51002446832 の失敗も保存した。

[正式 PR #8213](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8213) の HEAD e43211389d88fc8b8d6888f27c3218e92e21a577 について、[正式 CI](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51007684037) の公理監査、追加ファイル1件とビルド差分8件を照合した。統合 SHA は 9c3064bcbcd34360bfe44aad768d754c771f1472。[正本公開](https://github.com/itakura-hidetoshi/4d-mass-gap/actions/runs/51010194881) の受領書と検証対象は同階層の record.json に収録する。
