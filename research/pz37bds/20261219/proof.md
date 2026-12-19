# BDS R3 — 物理 Hilbert 空間の複素化

[正式 PR #8131](https://github.com/itakura-hidetoshi/4d-mass-gap/pull/8131) ・ [Lean 正本](https://github.com/itakura-hidetoshi/4d-mass-gap/blob/99babaf782298a6f8f515574dc5a2b61b7ff7845/MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalComplexificationV5_PZ37BDS.lean)

## 構成

実内積空間 M の二つのコピーに WithLp 2 を使い、既存の加法と直和ノルムを保つ。scalar では (a+ib)(x,y)=(ax−by,bx+ay) を定め、分配律と結合律を実線形演算に展開する。inner では第一引数共役線形の形式

$$b((x,y),(u,v))=⟨x,u⟩+⟨y,v⟩+i(⟨x,v⟩−⟨y,u⟩)$$

を構成する。共役対称性と第一引数の規則から b(az,az)=|a|² b(z,z) を得る。実部は既存の直和ノルムの二乗に一致するので複素ノルム空間の公理を満たす。複素内積構造は存在証人として持ち、グローバルなインスタンスを追加しない。

complex では M の完備性から直和の完備性を得る。実等長埋め込み j(x)=(x,0) は実内積を保存する。共役 k(x,y)=(x,−y) は対合で、複素スカラーと内積の共役に対応する。任意の z が j(z.fst)+i j(z.snd) として復元される。

## Wilson SU(2) への適用

joint は 0 < |β| ≤ 1/6912 のもと BDR_joint の存在証人を順に移送し、同一の LinearMap.range I の完備性を用いる。PhysicalOS の実グラフと生成作用素、二格子の係数、実ギャップはそのまま残る。複素自己共役作用素・複素スペクトル・連続体極限は本定理の結論に含めない。

## 検証

R1・R2 の失敗を保持した。R3 の実 Lean MCP、直接 Lean、別 runner での再検証、正式 CI はすべて4宣言で標準3公理が一致した。受領書と各 ZIP の固定値は record.json に収録した。
