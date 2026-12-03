# Working manuscripts and verification materials

Each entry links to its mathematical argument or computation. The notes record the indicated hypotheses and proof status. An internal model review is identified separately when documented. Priority is unconfirmed except for explicit attributions.

- [t=2 の場合: 辺数 f(D)−1 の 2K₂-free グラフは存在しない（D ≥ 4）](literal-edge-counts/PROOF_t2.md) · [資料](literal-edge-counts/) — 紙・未査読。CGTT の議論を再利用。小次数の検査と下界の具体例は個別に記載。
- [証明](projective-plane/PROOF.md) · [資料](projective-plane/) — 紙の構成と有限グラフ。下界の具体例に Lean 証明を同梱。一般の構成と帰属は本文の文献を参照。
- [定理 G1 の証明](generalized-polygons/PROOF_G1.md) · [資料](generalized-polygons/) — G1 は紙の一般構成と具体例の Lean 検査。G2 は四角形で成立。一般化の反例は同じフォルダーに掲載。
- [Local modifications of generalized polygons and lower bounds for Erdős problem #934](extremal-graph-note/NOTE.md) · [資料](extremal-graph-note/) — 格B相当の部分結果。紙の作業草稿。個別に記載された有限検査・形式化のみを検証範囲とする。独立査読と主張全体の Lean 証明は未確認。先取性は未確定。
- [127 辺の (3,5) 適格グラフ](degree-five-exclusions/127/REPORT_FULL.md) · [資料](degree-five-exclusions/127/) — 紙・LRAT 検査済み。終端 3,015 件、網羅性 23 件。先行研究と計算範囲は本文を参照。
- [literal-edge-counts/witnesses](literal-edge-counts/witnesses/examples.json) · [資料](literal-edge-counts/witnesses/) — 格C相当の有限記録。紙の作業草稿。個別に記載された有限検査・形式化のみを検証範囲とする。独立査読と主張全体の Lean 証明は未確認。先取性は未確定。
- [128～132 辺の適格グラフに対する非存在証明](degree-five-exclusions/128-130/PROOF.md) · [資料](degree-five-exclusions/128-130/) — 128〜130辺の排除は LRAT。131・132辺の排除は紙と Lean。主結果との関係は証明本文を参照。
- [degree-five-exclusions/conditional-lean](degree-five-exclusions/conditional-lean/H35_127.lean) · [資料](degree-five-exclusions/conditional-lean/) — Lean による条件付き帰着。4,225 件中 4,221 件に証明書があり、残る4件はこの符号化で未認証。

[Upper natural and logarithmic densities for #786](density-separation/RESULT_codex_b.md) · [Regenerating the #934 certificates](degree-five-exclusions/127/README.md)


## 追加の証明と再現資料

- [206 辺の排除と 204 辺で残る場合](degree-four-exclusions/206/PROOF.md). 最終草稿では206辺を排除し h₄(4)≤205 と主張。整数検査器を同梱。205の内部 ChatGPT 査読・Lean による確認は未記録。Lean で確認済みの上界は207。204辺では6・7閉路の場合が残る。

上の補遺で格・ChatGPT 査読・独立検査・Lean の記載がない項目は、その段階を確認できていない。文献と仮定は各本文に示す。
