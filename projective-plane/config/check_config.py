#!/usr/bin/env python3
"""Construct configurations and verify all point-line incidences over GF(q)."""

import argparse
import csv
from itertools import product
from math import isqrt
from pathlib import Path


def prime_power(q):
    """Return (p, e) for q = p**e, or None."""
    if q < 2:
        return None
    p = next((d for d in range(2, isqrt(q) + 1) if q % d == 0), q)
    exponent = 0
    while q % p == 0:
        q //= p
        exponent += 1
    return (p, exponent) if q == 1 else None


def digits(value, p, length):
    return [(value // p**i) % p for i in range(length)]


def irreducible_polynomial(p, degree):
    """Find a monic polynomial with no monic divisor of degree <= degree/2."""
    divisors = [
        (d, digits(code, p, d) + [1])
        for d in range(1, degree // 2 + 1)
        for code in range(p**d)
    ]
    for code in range(1, p**degree):
        polynomial = digits(code, p, degree) + [1]
        for d, divisor in divisors:
            remainder = polynomial.copy()
            for i in range(degree, d - 1, -1):
                leading = remainder[i]
                for j in range(d + 1):
                    remainder[i - d + j] = (remainder[i - d + j] - leading * divisor[j]) % p
            if not any(remainder[:d]):
                break
        else:
            return polynomial
    raise RuntimeError("No irreducible polynomial found")


class Field:
    def __init__(self, q, p, degree):
        self.q, self.p, self.degree = q, p, degree
        self.coefficients = [digits(i, p, degree) for i in range(q)]
        self.modulus = irreducible_polynomial(p, degree) if degree > 1 else None

    def encode(self, coefficients):
        result = 0
        for coefficient in reversed(coefficients):
            result = result * self.p + coefficient % self.p
        return result

    def add(self, a, b):
        if self.degree == 1:
            return (a + b) % self.p
        return self.encode([x + y for x, y in zip(self.coefficients[a], self.coefficients[b])])

    def sub(self, a, b):
        if self.degree == 1:
            return (a - b) % self.p
        return self.encode([x - y for x, y in zip(self.coefficients[a], self.coefficients[b])])

    def mul(self, a, b):
        p, degree = self.p, self.degree
        if degree == 1:
            return a * b % p
        coefficients = [0] * (2 * degree - 1)
        for i, x in enumerate(self.coefficients[a]):
            for j, y in enumerate(self.coefficients[b]):
                coefficients[i + j] += x * y
        for i in range(2 * degree - 2, degree - 1, -1):
            for j in range(degree):
                coefficients[i - degree + j] -= coefficients[i] * self.modulus[j]
        return self.encode(coefficients[:degree])

    def power(self, a, exponent):
        result = 1
        while exponent:
            if exponent & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            exponent //= 2
        return result

    def normalize(self, coordinates):
        first = next((x for x in coordinates if x), 0)
        if not first:
            raise ValueError("Zero homogeneous vector")
        inverse = self.power(first, self.q - 2)
        return tuple(self.mul(inverse, x) for x in coordinates)


# Each integer represents its base-p digits in the polynomial basis.
SMALL_TRIPLES = {
    23: [
        (2, 7, 14), (2, 8, 13), (2, 10, 11), (3, 6, 14), (3, 7, 13), (3, 9, 11),
        (4, 5, 14), (4, 6, 13), (4, 9, 10), (5, 7, 11), (5, 8, 10), (6, 8, 9),
    ],
    25: [
        (0, 1, 4), (0, 10, 15), (0, 13, 17), (1, 12, 17), (1, 13, 16),
        (4, 10, 16), (4, 11, 15), (6, 7, 17), (6, 8, 16), (6, 11, 13),
        (7, 8, 15), (7, 11, 12), (8, 10, 12),
    ],
    27: [
        (0, 3, 6), (0, 4, 8), (0, 11, 19), (3, 12, 21), (3, 13, 23), (4, 13, 22),
        (4, 14, 21), (5, 12, 22), (5, 13, 21), (5, 14, 23), (6, 11, 22),
        (6, 14, 19), (8, 11, 23), (8, 12, 19),
    ],
}


def join(field, left, right):
    a, b, c = left
    x, y, z = right
    mul, sub = field.mul, field.sub
    return (sub(mul(b, z), mul(c, y)), sub(mul(c, x), mul(a, z)), sub(mul(a, y), mul(b, x)))


def cubic_config(field):
    q = field.q
    if q in SMALL_TRIPLES:
        triples = SMALL_TRIPLES[q]
        labels = sorted({value for triple in triples for value in triple})
        points = {u: (u, field.power(u, 3), 1) for u in labels}
        method = "cuspidal_certificate"
    else:
        limit = (q + 1) // 2
        n = (limit // 3 - 1) // 2 * 2 + 1
        k = n // 2
        order = q - 1
        prime_divisors = [d for d in range(2, order + 1)
                          if order % d == 0 and prime_power(d) == (d, 1)]
        generator = next(g for g in range(1, q)
                         if all(field.power(g, order // d) != 1 for d in prime_divisors))
        points = {}
        for label in range(-n - k, n + k + 1):
            u = field.power(generator, label % order)
            points[label] = (u, field.power(u, 2), field.sub(field.power(u, 3), 1))
        triples = []
        # A repeated multiset uses the opposite cyclic ordering.
        used_multisets = set()
        for x in range(-k, k + 1):
            y = (x + 2 * k) % n - k
            z = -x - y
            multiset = tuple(sorted((x, y, z)))
            x, y, z = multiset
            if multiset in used_multisets:
                y, z = z, y
            used_multisets.add(multiset)
            triples.extend(((x - n, y, z + n), (y - n, z, x + n), (z - n, x, y + n)))
        method = "nodal_interval"
    lines = [join(field, points[a], points[b]) for a, b, _ in triples]
    return method, list(points.values()), lines


def subfield_configs(field, limit):
    q, p = field.q, field.p
    for degree in range(1, field.degree):
        if field.degree % degree:
            continue
        s = p**degree
        subfield = [u for u in range(q) if field.power(u, s) == u]
        if s + 1 >= 4 and s * s + s + 1 <= limit:
            plane = [(1, a, b) for a, b in product(subfield, repeat=2)]
            plane.extend((0, 1, a) for a in subfield)
            plane.append((0, 0, 1))
            yield "projective_subplane", s, s + 1, plane, plane

        # For fixed s, maximize t*m among these affine constructions.
        options = [(r, min(q // s, limit // (r * s))) for r in range(4, s + 1)
                   if r * s <= limit]
        if not options:
            continue
        r, blocks = max(options, key=lambda pair: (pair[0]**2 * s * pair[1], pair[0]))
        remaining = set(range(q))
        intercepts = []
        for _ in range(blocks):
            representative = min(remaining)
            coset = [field.add(representative, u) for u in subfield]
            intercepts.extend(coset)
            remaining.difference_update(coset)
        points = [(x, y, 1) for x, y in product(subfield[:r], intercepts)]
        lines = [(a, field.sub(0, 1), b) for a, b in product(subfield[:r], intercepts)]
        yield "affine_cosets", s, r, points, lines


def verify(field, points, lines, t):
    points = list(map(field.normalize, points))
    lines = list(map(field.normalize, lines))
    m = len(points)
    if m != len(lines) or len(set(points)) != m or len(set(lines)) != m:
        raise ValueError("Point or line count, or projective uniqueness, failed")
    if m == 0 or 2 * m > field.q + 1:
        raise ValueError("Configuration size outside the required range")
    point_degrees = [0] * m
    line_degrees = []
    add, mul = field.add, field.mul
    for a, b, c in lines:
        degree = 0
        for i, (x, y, z) in enumerate(points):
            if add(add(mul(a, x), mul(b, y)), mul(c, z)) == 0:
                point_degrees[i] += 1
                degree += 1
        line_degrees.append(degree)
    incidences = sum(line_degrees)
    if set(point_degrees) != {t} or set(line_degrees) != {t} or incidences != t * m:
        raise ValueError(f"Incidence check failed over GF({field.q}) for t={t}, m={m}")
    return m, incidences


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-q", type=int, default=23)
    parser.add_argument("--max-q", type=int, default=200)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.tsv"))
    args = parser.parse_args()
    if not 23 <= args.min_q <= args.max_q:
        parser.error("require 23 <= min-q <= max-q")

    rows = []
    for q in range(args.min_q, args.max_q + 1):
        parameters = prime_power(q)
        if parameters is None:
            continue
        field = Field(q, *parameters)
        limit = (q + 1) // 2
        method, points, lines = cubic_config(field)
        m, incidences = verify(field, points, lines, 3)
        if not limit - 5 <= m <= limit or (q in SMALL_TRIPLES and m != limit):
            raise ValueError(f"Cubic construction returned an unexpected size for q={q}")
        rows.append((q, 3, m, "PASS", method, incidences, 3 * limit, ""))
        for method, s, t, points, lines in subfield_configs(field, limit):
            m, incidences = verify(field, points, lines, t)
            rows.append((q, t, m, "PASS", method, incidences, 3 * limit, s))
    with args.output.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(("q", "t", "m", "check", "method", "incidences", "target_3m", "subfield_order"))
        writer.writerows(rows)
    print(f"Verified {len(rows)} configurations over {len({row[0] for row in rows})} fields.")


if __name__ == "__main__":
    main()
