#!/usr/bin/env python3
"""Recompute the draft's lower-bound tables with the Python standard library."""

# Direct PG(2,q) checks, RESULTS/e934_h35_lower/STATEMENT.md, lines 77 and 89.
CHECKED_CONFIG_SIZES = {16: 8, 17: 9, 19: 10}


def is_prime_power(q):
    if q < 2:
        return False
    for divisor in range(2, q):
        if q % divisor == 0:
            while q % divisor == 0:
                q //= divisor
            return q == 1
    return True


def base_edges(t, q):
    return (q + 1) * sum(q**j for j in range(t))


def local_bound(t, q):
    delta = q + 1
    increment = delta // 2
    if t == 3 and q >= 5:
        increment = 2 * (delta // 2)
        if q in CHECKED_CONFIG_SIZES:
            increment = max(increment, 3 * CHECKED_CONFIG_SIZES[q])
    if t == 4 and q >= 7:
        increment = max(increment, 8)
    return base_edges(t, q) + increment + 1


def product_bound(delta, orders):
    # KMP Lemma 3.3, with the two seeds used in their asymptotic comparison.
    seeds = ((4, 70), (15, 3795))
    return max(
        (
            edges * base_edges(3, q) + 1
            for degree, edges in seeds
            for q in orders
            if degree * (q + 1) <= delta
        ),
        default="—",
    )


def emit():
    orders = [q for q in range(2, 20) if is_prime_power(q)]
    print("| Δ | CCJK subdivision [^ccjk-table] | KMP product [^product] | O₄ [^odd] | Truncated Witt [^witt] | This note [^plane-table] |")
    print("|---:|---:|---:|---:|---:|---:|")
    for delta in range(3, 21):
        q = max(q for q in orders if q + 1 <= delta)
        odd = 71 if delta >= 4 else "—"
        witt = 3796 if delta >= 15 else "—"
        print(f"| {delta} | {base_edges(3, q) + 2} | {product_bound(delta, orders)} | {odd} | {witt} | {local_bound(3, q)} |")

    print()
    print("| Δ | CCJK subdivision, t = 4 [^ccjk-table] | This note, t = 4 [^gq-table] | CCJK subdivision, t = 6 [^ccjk-table] | This note, t = 6 [^hex-table] |")
    print("|---:|---:|---:|---:|---:|")
    for q in orders:
        print(f"| {q + 1} | {base_edges(4, q) + 2} | {local_bound(4, q)} | {base_edges(6, q) + 2} | {local_bound(6, q)} |")


if __name__ == "__main__":
    emit()
