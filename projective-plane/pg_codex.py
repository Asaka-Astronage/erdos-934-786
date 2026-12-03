"""Construct PG(2,q) directly from homogeneous coordinates."""

from itertools import product

# Coefficients in ascending order, including the monic leading term.
FIELDS = {
    2: (2, (0, 1)), 3: (3, (0, 1)), 4: (2, (1, 1, 1)),
    5: (5, (0, 1)), 7: (7, (0, 1)), 8: (2, (1, 1, 0, 1)),
    9: (3, (1, 0, 1)), 11: (11, (0, 1)), 13: (13, (0, 1)),
}


class Field:
    def __init__(self, q):
        self.p, self.modulus = FIELDS[q]
        self.degree = len(self.modulus) - 1
        assert self.p ** self.degree == q
        self.digits = [
            tuple(value // self.p ** i % self.p for i in range(self.degree))
            for value in range(q)
        ]
        self.add = [
            [self.encode(a + b for a, b in zip(left, right)) for right in self.digits]
            for left in self.digits
        ]
        self.mul = [
            [self.multiply(left, right) for right in self.digits]
            for left in self.digits
        ]
        self.inverse = [None] + [row.index(1) for row in self.mul[1:]]

    def encode(self, coefficients):
        return sum((c % self.p) * self.p ** i for i, c in enumerate(coefficients))

    def multiply(self, left, right):
        coefficients = [0] * (2 * self.degree - 1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                coefficients[i + j] += a * b
        for i in range(len(coefficients) - 1, self.degree - 1, -1):
            leading = coefficients[i] % self.p
            for j, coefficient in enumerate(self.modulus[:-1]):
                coefficients[i - self.degree + j] -= leading * coefficient
        return self.encode(coefficients[:self.degree])


class Plane:
    def __init__(self, q):
        field = Field(q)
        self.coordinates = [
            (1, x, y) for x, y in product(range(q), repeat=2)
        ] + [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
        self.n = len(self.coordinates)
        self.w = 2 * self.n
        self.points_on = {}
        self.edges = set()
        for line, coefficients in enumerate(self.coordinates, self.n):
            points = []
            for point, coordinates in enumerate(self.coordinates):
                dot = 0
                for a, x in zip(coefficients, coordinates):
                    dot = field.add[dot][field.mul[a][x]]
                if dot == 0:
                    points.append(point)
                    self.edges.add((point, line))
            self.points_on[line] = points

    def label(self, vertex):
        if vertex == self.w:
            return "w"
        kind, index = divmod(vertex, self.n)
        return ("L" if kind else "P") + str(self.coordinates[index]).replace(" ", "")

    def local_choice(self, rng):
        line1, line2 = rng.sample(sorted(self.points_on), 2)
        intersection, = set(self.points_on[line1]) & set(self.points_on[line2])
        a, b = sorted(rng.sample(
            [p for p in self.points_on[line1] if p != intersection], 2
        ))
        c = rng.choice([p for p in self.points_on[line2] if p != intersection])
        return line1, line2, a, b, c

    def modify(self, removed):
        """Return the surviving edges and the new edges, as separate sets."""
        removed = set(removed)
        assert removed <= self.edges
        endpoints = {vertex for edge in removed for vertex in edge}
        return self.edges - removed, {(vertex, self.w) for vertex in endpoints}

    def local_edit(self, choice):
        line1, line2, a, b, c = choice
        return self.modify([(a, line1), (b, line1), (c, line2)])
