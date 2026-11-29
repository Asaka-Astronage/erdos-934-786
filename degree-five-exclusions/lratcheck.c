/* Minimal LRAT (text format) checker, written from the format definition.
 *
 *   usage: lratcheck file.cnf proof.lrat
 *
 * - Original clauses get ids 1..m in file order.
 * - Proof lines:   "<id> d <id>* 0"                      (deletion)
 *                  "<id> <lit>* 0 <hint>* 0"             (addition)
 * - Only RUP steps are accepted: every hint must be a positive id of a live
 *   clause.  Negative hints (RAT) are rejected -> the checker fails.
 * - Check of an addition C with hints h1..hk:  assume all literals of C
 *   false.  Process hints in order; each hinted clause must, under the
 *   current assignment, have no true literal and at most one unassigned
 *   literal.  If it has exactly one unassigned literal that literal is set
 *   true; if it has none, a conflict is reached and the step is verified
 *   (remaining hints are ignored).  If the hints end without conflict the
 *   step FAILS.  A hint clause that is satisfied or has >= 2 unassigned
 *   literals makes the step FAIL (strict mode).
 * - The proof is accepted only if the empty clause is added (and verified).
 * Exit code 0 and "s VERIFIED" on success; nonzero and "s FAILED" otherwise.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long ll;

static int **cls = NULL;   /* cls[id] = malloc'd array: [len, lit...] or NULL */
static ll cap = 0;
static signed char *val = NULL; /* val[var] in {-1,0,1} */
static ll nvars = 0;

static void die(const char *msg, ll line) {
    printf("s FAILED\nc %s (line %lld)\n", msg, line);
    exit(1);
}

static void ensure(ll id) {
    if (id < cap) return;
    ll nc = cap ? cap : 1024;
    while (nc <= id) nc *= 2;
    cls = realloc(cls, nc * sizeof(int *));
    if (!cls) { fprintf(stderr, "oom\n"); exit(2); }
    for (ll i = cap; i < nc; i++) cls[i] = NULL;
    cap = nc;
}

static void store(ll id, int *lits, int n, ll line) {
    ensure(id);
    if (cls[id]) die("clause id reused while live", line);
    int *c = malloc((n + 1) * sizeof(int));
    if (!c) { fprintf(stderr, "oom\n"); exit(2); }
    c[0] = n;
    memcpy(c + 1, lits, n * sizeof(int));
    cls[id] = c;
}

/* fast integer reader; returns 0 at EOF, 1 on token; sets *isd if token "d" */
static int rd(FILE *f, ll *out, int *isd, int *eol) {
    int c = getc(f);
    *isd = 0; *eol = 0;
    while (c == ' ' || c == '\t' || c == '\r') c = getc(f);
    if (c == EOF) return 0;
    if (c == '\n') { *eol = 1; return 1; }
    if (c == 'd') { *isd = 1; return 1; }
    int neg = 0;
    if (c == '-') { neg = 1; c = getc(f); }
    if (c < '0' || c > '9') { printf("s FAILED\nc parse error char %d\n", c); exit(1); }
    ll x = 0;
    while (c >= '0' && c <= '9') { x = x * 10 + (c - '0'); c = getc(f); }
    if (c != EOF) ungetc(c, f);
    *out = neg ? -x : x;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: lratcheck cnf lrat\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror(argv[1]); return 2; }
    char buf[1 << 16];
    ll ncl = 0, id = 0;
    int *lits = NULL; ll lcap = 0, n = 0;
    /* ---- read CNF ---- */
    int c;
    for (;;) {
        c = getc(f);
        if (c == 'c') { if (!fgets(buf, sizeof buf, f)) break; continue; }
        if (c == 'p') {
            if (fscanf(f, " cnf %lld %lld", &nvars, &ncl) != 2) die("bad header", 0);
            break;
        }
        if (c == EOF) die("no header", 0);
    }
    val = calloc(nvars + 1, 1);
    {
        long x;
        while (fscanf(f, "%ld", &x) == 1) {
            if (x == 0) {
                id++;
                store(id, lits, (int)n, id);
                n = 0;
            } else {
                if (labs(x) > nvars) die("literal out of range in cnf", id + 1);
                if (n == lcap) { lcap = lcap ? 2 * lcap : 1024; lits = realloc(lits, lcap * sizeof(int)); }
                lits[n++] = (int)x;
            }
        }
    }
    fclose(f);
    if (id != ncl) die("clause count differs from header", id);
    printf("c cnf: %lld vars %lld clauses\n", nvars, ncl);

    /* ---- read proof ---- */
    f = fopen(argv[2], "r");
    if (!f) { perror(argv[2]); return 2; }
    setvbuf(f, NULL, _IOFBF, 1 << 22);
    ll line = 0, added = 0, deleted = 0, lastid = ncl;
    int *trail = NULL; ll tcap = 0;
    ll *hints = NULL; ll hcap = 0;
    int got_empty = 0;
    for (;;) {
        ll x; int isd, eol;
        if (!rd(f, &x, &isd, &eol)) break;
        if (eol) continue;
        line++;
        if (isd) die("line starts with d", line);
        ll cid = x;
        if (!rd(f, &x, &isd, &eol) || eol) die("truncated line", line);
        if (isd) {
            for (;;) {
                if (!rd(f, &x, &isd, &eol) || eol || isd) die("truncated deletion", line);
                if (x == 0) break;
                if (x < 0 || x >= cap || !cls[x]) die("deleting a clause that is not live", line);
                free(cls[x]); cls[x] = NULL; deleted++;
            }
            continue;
        }
        if (cid <= lastid) die("clause ids not increasing", line);
        /* literals */
        n = 0;
        for (;;) {
            if (x == 0) break;
            if (x > nvars || -x > nvars) die("literal out of range in proof", line);
            if (n == lcap) { lcap = lcap ? 2 * lcap : 1024; lits = realloc(lits, lcap * sizeof(int)); }
            lits[n++] = (int)x;
            if (!rd(f, &x, &isd, &eol) || eol || isd) die("truncated clause", line);
        }
        /* hints */
        ll nh = 0;
        for (;;) {
            if (!rd(f, &x, &isd, &eol) || eol || isd) die("truncated hints", line);
            if (x == 0) break;
            if (x < 0) die("negative hint (RAT) not supported", line);
            if (nh == hcap) { hcap = hcap ? 2 * hcap : 1024; hints = realloc(hints, hcap * sizeof(ll)); }
            hints[nh++] = x;
        }
        /* RUP check */
        ll nt = 0;
        if (tcap < n + nh + 1) { tcap = 2 * (n + nh + 1); trail = realloc(trail, tcap * sizeof(int)); }
        int conflict = 0;
        for (ll i = 0; i < n; i++) {
            int l = lits[i], v = l > 0 ? l : -l, want = l > 0 ? -1 : 1; /* make l false */
            if (val[v] == -want) { conflict = 1; break; }  /* clause is a tautology: trivially valid */
            if (val[v] == 0) { val[v] = (signed char)want; trail[nt++] = v; }
        }
        for (ll h = 0; h < nh && !conflict; h++) {
            ll hid = hints[h];
            if (hid >= cap || !cls[hid]) die("hint refers to a clause that is not live", line);
            int *cl = cls[hid];
            int unit = 0, nun = 0;
            for (int i = 1; i <= cl[0]; i++) {
                int l = cl[i], v = l > 0 ? l : -l;
                int tv = val[v] * (l > 0 ? 1 : -1);
                if (tv > 0) die("hint clause is satisfied (not unit)", line);
                if (tv == 0) { nun++; unit = l; }
            }
            if (nun == 0) conflict = 1;
            else if (nun == 1) {
                int v = unit > 0 ? unit : -unit;
                val[v] = (signed char)(unit > 0 ? 1 : -1);
                trail[nt++] = v;
            } else die("hint clause has >= 2 unassigned literals", line);
        }
        if (!conflict) die("RUP check failed: no conflict", line);
        for (ll i = 0; i < nt; i++) val[trail[i]] = 0;
        store(cid, lits, (int)n, line);
        lastid = cid;
        added++;
        if (n == 0) { got_empty = 1; break; }
    }
    fclose(f);
    printf("c proof: %lld lines, %lld additions, %lld deletions\n", line, added, deleted);
    if (!got_empty) { printf("s FAILED\nc empty clause not derived\n"); return 1; }
    printf("s VERIFIED\n");
    return 0;
}
