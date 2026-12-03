# 127-edge exclusion for problem 934

The [proof](REPORT_FULL.md) reduces the exclusion to 3,015 terminal instances and 23 coverage instances. Two LRAT checkers were used for the recorded computation. The [manifest](manifest.tsv) records the reference hashes. The companion Lean encoding in [conditional-lean](../conditional-lean/) still has four uncertified instances. See the proof for background and citations.

## Regenerate the SAT certificates

Use Python 3.11+, C++17 and CaDiCaL 3.1.0. Run from this directory. The case lists record the original encoding for each reference hash. Solver output can depend on the solver version. Increase the time limit and rerun for timed-out cases.

~~~sh
python3 profiles.py 0 --output I0.jsonl
python3 profiles.py 1 --output I1.jsonl
c++ -O2 -std=c++17 check_lrat.cpp -o check_lrat
python3 certify.py --mode base --list base.cases --seconds 600 --jobs 2
python3 verify_cover.py --create --jobs 2
cp manifest.tsv reference.tsv
python3 deliver.py --prepare --jobs 2
cmp reference.tsv manifest.tsv
python3 verify.py --jobs 2
~~~

The replay commands at the end of the proof assume these generated files are present.
