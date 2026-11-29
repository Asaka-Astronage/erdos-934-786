# 先行照合　2026年11月29日

**調査範囲で、各固定 $t\ge3$ の一般の $h_t(d)$ に対し主要係数を $3/2$ より小さくする先行定理は見つからなかった。** 2026年8月の原稿は同じ定義で、全ての $t\ge3$ の既知の上界を明示している。一方、有限次数の $m=B_t(d)$ の排除には、距離正則グラフの古典的な非存在定理との重なりがある。以下の「原文」は著者の論文本文または著者側の公開物を指す。

## 何を、どこで探したか

11月29日09時10分台（JST）の10分以内に、ウェブの論文検索と通常検索から arXiv、雑誌、著者配布PDF、公開リポジトリを調べた。指定の除外サイトは取得していない。検索語は次の組合せ。

| 調べたい主張 | 検索に使った表記、照合先 |
|---|---|
| 一般上界と引用後続 | “Maximizing Line Subgraphs of Diameter at Most”, “Maximising”, “degree-diameter problem for the edges”, “Erdős Nešetřil”, “upper bound”, “3/2”, “strong clique”, “2026”。CCJK、Kumar–Mohar–Pragada、Cames van Batenburg–Korsky の本文・参考文献を相互照合。8月以後にも期間を絞った。被引用データベースの網羅的な取得には至っていない。 |
| 手法と有限次数 | “line graph diameter entropy”, “edge diameter entropy”, “ball intersections”, “communication”, “non-returning walks”, “Erdos 934” と有限次数。非後退歩道の原論文、関連する個別値の著者リポジトリを確認。 |
| 等号構造 | “Moore polygons”, “distance-regular graphs” と “rational eigenvalues”, “integral”, “diameter 3”, “diameter 4”, “intersection array”, “Bannai Ito”, “Georgiacodis”。終端の交差数が $d/2$ であることまで照合した。 |

## 問題を直接扱う原典

- **CCJK（2021年プレプリント、2022年誌上）、原文確認。** 定理6は $h_t(d)\le1+\tfrac32d^t$。定理8は任意のグラフの線グラフの $t$ 乗のクリーク上界で、こちらの方が広い。命題13は $H\subseteq G$ と $H$ の最大次数の一根 $v$ を取り、$v$ に接する各 $H$ 辺と任意の $H$ 辺との距離を $L(G)$ で制限する。証明直後の精密化で、$q=d-1$、$r=t-1$ として $B_t(d)=d\sum_{j=0}^{r-1}q^j+\tfrac32dq^r$。一根の仮定に対して偶数次数で鋭いことも説明されている。定理7・10のより小さい上界は $C_{2t+1}$ を含まない場合。今回の全根を用いる段階との境界である。[CCJK, *Maximising line subgraphs of diameter at most t*](https://arxiv.org/pdf/2103.11898)
- **Kumar–Mohar–Pragada（2026年7月）、原文 §1.2・定理1.8、1.11確認。** 式 (1.1) で、線グラフの $t$ 乗全体が完全な場合を定義している。一般の $t\ge3$ に対して当時最良と明記する上界は CCJK の係数 $3/2$。同論文の定理1.11は $\liminf_{d\to\infty}h_3(d)/d^3\ge253/225$。$O_4$、切頂 Witt グラフ、射影平面を用いる。系1.7の $2607/1987$ は $t=2$ の強クリーク数についての上界で、$h_3$ に代入できない。[Kumar–Mohar–Pragada, *An improved bound for the strong clique index of graphs*](https://arxiv.org/html/2607.02698v1)
- **Cames van Batenburg–Korsky（2026年8月）、原文式 (4)、系1.2と直後、§4確認。** 全固定整数 $\ell\ge2$ に対し $\liminf_{d\to\infty}h_\ell(d)/d^\ell\ge1$ を二部グラフで示す。系の直後には全 $\ell\ge3$ の一般上界としてなお $3/2$ が挙がる。同じ論文の定理1.1で解決する頂点数の問題とは目的関数が異なる。[Cames van Batenburg–Korsky, *Asymptotically attaining the Moore bound*](https://arxiv.org/html/2608.03965v1)
- **ほかの2026年の照合。** Davey ほかの7月プレプリントは強辺彩色を扱う。Zhou の9月プレプリントは直径3の一般化奇グラフのスペクトルに追加条件を課して分類する。いずれも一般の $h_t(d)$ について今回の結論を与える定理は見当たらない。いずれも原文を開いた。[強辺彩色の論文](https://arxiv.org/html/2607.17421v1)・[Zhou, *Spectral bipartiteness in generalized odd graphs of diameter three*](https://arxiv.org/html/2609.11729v1)
- **公開された有限例。** Bitter Lemma の公開 README は $h_3(4)=71$ の計算と、Lean の帰着・外部 LRAT 証明書の検証範囲を区別している。README を開いた。今回この証明書の再検査は行っていない。なお $B_3(4)=70$ と $O_4$ の70辺の両側だけでもこの値が出る。形式化プロジェクトで $h$ 自体の量化子も確認した。[公開リポジトリ](https://github.com/bitterlemma/erdos-934)・[Formal Conjectures の定義](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB934%C2%BB/)

## 等号の排除と距離正則グラフ

[証明](leading-coefficient-proof.md#equality) の等号条件を全根に適用すると、偶数次数 $k=2a$、直径 $t$、交差配列 $\{k,k-1,\ldots,k-1;1,\ldots,1,a\}$ の距離正則グラフになる。これは Moore polygon の部分族。以下ではこの必要条件だけを使って先行との重なりを調べた。

1. **Georgiacodis (1983)、原文 pp.12–17 確認。** この交差配列族で $k$ が偶数、終端交差数 $c$ が奇数、直径が2より大きければ存在しない（定理3）。従って $d\equiv2\pmod4$ に対する今回の等号排除はこの非存在結果からも従う。[Georgiacodis, *On the impossibility of certain distance-regular graphs*](https://www.math.bas.bg/serdica/1983/1983-012-017.pdf)
2. **Cioabă–Gupta–Nozaki–Xiang、原文 §2 確認。** 定理2.2が排除する直径3の終端値は $k-\sqrt{k}$（$k=4$ を除く）、定理2.3の直径4は $k-\sqrt{2k-1}$。両定理の文面と $c=k/2$ は一般には異なる。一方で両証明は Moore polygon の非自明固有値の整数性を引用し、三重対角行列の多項式を使っている。[Cioabă et al., *The non-existence of some Moore polygons and spectral Moore bounds*](https://arxiv.org/html/2512.09680v1)
3. **整数性を使えば今回の等号排除自体はすぐ出る。** $k=2a$ とする。直径3の非自明固有値の三次式は $x^3+ax^2+(1-3a)x-a(2a-1)$。$-a-2,-a-1$ における値は順に $-a^2-2a-10,\ a-2$。$a\ge3$ なら開区間に非整数根がある。直径4の式は $x^4+ax^3+(2-5a)x^2+(2a-4a^2)x+2a^2-a$。同じ両端で $a^3+2a^2+7a+24,\ -a^2-a+3$ となり $a\ge2$ で同様。多項式は上の論文の (2.4)–(2.6), (2.10) の一般式 $F_t+c\sum_{i=0}^{t-1}F_i$ に代入したもの。このため、等号排除を**新規の非存在定理とは数えない**。
4. **整数性の原典は未照合。** Bannai–Ito (1979, 1981) の DOI・出版社を調べたが、原文中の定理の全仮定を確認できなかった。Roos–van Zanten (1982) の原文末尾 p.211 は1981年の第II論文に整数性、Georgiacodis p.13 は1979年論文に代数次数2以下を帰し、近年の論文は有理性を引用している。上記3の**文献からの導出だけ**を条件つきとする。今回のグラフに対する直接の組合せ証明は整数性を使わない。[Bannai–Ito I](https://doi.org/10.1016/0095-8956%2879%2990019-4)・[Bannai–Ito II](https://doi.org/10.1093/qmath/32.4.389)・[Roos–van Zanten、原文末尾](https://www.academia.edu/89965718/On_the_existence_of_certain_distance_regular_graphs)

## 情報理論・歩道と、指定の非公開資料

- **既知の道具。** Alon–Hoory–Linial 定理1は平均次数 $\bar d\ge2$、内周 $g$ の有限単純グラフの頂点数を、$g=2s$ なら $2\sum_{j=0}^{s-1}(\bar d-1)^j$、$g=2s+1$ なら $1+\bar d\sum_{j=0}^{s-1}(\bar d-1)^j$ 以上とする。原文確認。Babu–Radhakrishnan のエントロピー別証明も原文確認。補題3.4(b)は最小次数2以上の有限単純グラフで、一様な有向辺から $j$ 回続ける非後退歩道の選択肢数の期待値を $(\bar d-1)^j$ 以上とする。前稿の始辺と終辺の情報量の恒等式で使う有限分布の連鎖則は Shannon §6 も確認。いずれも球の所属ビットの相関から #934 の主要係数を下げる主張は含まない。今回の検索ではこの応用に一致する原論文に当たらなかった。[Alon–Hoory–Linial](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf)・[Babu–Radhakrishnan](https://arxiv.org/pdf/1011.1058)・[Shannon](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf)
- **指定資料内で既出のもの。** 奇数 $d\ge5$ の $h_3\le1+B_3-2d$、奇数 $d\ge3$ の $h_4\le1+B_4-d(d-2)$ は資料に Lean 検証の記録がある。さらに $d\ge5$ 奇数の $h_4\le1+B_4-d(d-1)$ は $d=5,7,9$ に Lean の記録、$d\ge11$ には紙上の証明がある。偶数での閉路整除判定、特に $t=4,\ a\not\equiv0,1\bmod 8$ の排除、方向グラム行列の使用も既出。ここでの「既出」は作業資料との比較であり、公刊を意味しない。[公開済みの奇数次数のLean結果](UpperOddTwoD.lean)・[個別上界の一覧](README.md)

有限次数の $d=4,t=4$ では、指定資料の定理 $h_4(4)\le207$ の Lean ソースを開き、最終定理に未解決の排除仮定がないことを確認した。今回の実行では Lean の再コンパイルをしていない。本稿の211はこの点では別証明である。[H44_207.lean](H44_207.lean)
