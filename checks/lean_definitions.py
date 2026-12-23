"""Transcribes the definitions of lean/Bottles/Defs.lean literally (pours that move nothing are allowed there)
and compares the largest distance with the number `a n` of the Lean theorem, by a breadth-first search from the goal."""
import itertools, sys
def pour(b, i, j):                       # b[0] is unused and 0; capacity of bottle i is i
    d = min(b[i], j - b[j])
    return tuple(b[i] - d if x == i else b[j] + d if x == j else b[x] for x in range(len(b)))
def valid(n):
    return [(0,) + s for s in itertools.product(*[range(i + 1) for i in range(1, n + 1)]) if sum(s) == n]
def a(n): return n + n // 3 - 2 if n in (3, 4, 6) else n + n // 3 - 1
bad = 0
for n in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
    states, goal = valid(n), (0,) + (1,) * n
    pred = {s: [] for s in states}
    for s in states:
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                if i != j: pred[pour(s, i, j)].append(s)      # KeyError here would mean: a pour leaves the valid states
    dist, layer = {goal: 0}, [goal]
    while layer:
        new = []
        for s in layer:
            for r in pred[s]:
                if r not in dist: dist[r] = dist[s] + 1; new.append(r)
        layer = new
    ok = len(dist) == len(states) and max(dist.values()) == a(n); bad += not ok
    print(n, len(states), max(dist.values()), a(n), "ok" if ok else "BAD")
sys.exit(bad > 0)
