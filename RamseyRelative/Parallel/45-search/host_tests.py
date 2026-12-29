"""Standard-library tests and generators for the four overlapping-link controls."""
import itertools
import random
import unittest

import host


def links():
    p = host.pair
    for a, b in [(0, 1), (0, 2)]:
        # K4 subdivision. Two disjoint pairs choose their minority signs.
        matching = {p(a, b), tuple(sorted({0, 1, 2, 3} - {a, b}))}
        edges = {}
        nxt = 4
        for i, j in itertools.combinations(range(4), 2):
            x, y = int(i >= 2), int(j >= 2)
            if (i, j) in matching:
                x, y = 1 - x, 1 - y
            if x == y:
                edges[i, j] = x
            else:
                edges[i, nxt] = x
                edges[j, nxt] = y
                nxt += 1
        yield edges
    yield {(0, 2): 0, (1, 2): 1, (0, 3): 1, (1, 3): 0, (0, 4): 0,
           (4, 5): 1, (1, 5): 0, (0, 6): 1, (6, 7): 0, (1, 7): 1}
    yield {(0, 1): 0, (1, 2): 1, (2, 3): 0, (3, 4): 1, (0, 4): 0,
           (0, 5): 1, (5, 6): 0, (6, 7): 1, (7, 8): 0, (0, 8): 1}


def cones(link):
    N = max(host.points(link)) + 1
    roots = list(range(N, N + 3))
    return {"n": N + 3, "cap": N, "roots": roots,
            "edges": [list(e) for e in link] + [[v, r] for r in roots for v in range(N)],
            "one": [list(e) for e in link if link[e]]}


def triangles(edges):
    return [tuple(itertools.combinations(t, 2))
            for t in itertools.combinations(sorted(host.points(edges)), 3)
            if set(itertools.combinations(t, 2)) <= edges]


def clique(start):
    return set(itertools.combinations(range(start, start + 6), 2))


class Replay(unittest.TestCase):
    def test_controls(self):
        for i, link in enumerate(links()):
            data = cones(link)
            ans = host.validate(data)
            self.assertEqual(ans["status"], "control")
            self.assertEqual(len(ans["links"]), 3)
            for report in ans["links"]:
                self.assertEqual(report["pattern31"], i == 3)
                self.assertEqual(len(report["release"]), 10)
                for a, b, ones in report["release"]:
                    self.assertEqual([(x, y) for (x, y), s in link.items()
                                      if (x in ones) == (y in ones) == s], [(a, b)])
            for s, side in enumerate(ans["sides"]):
                self.assertEqual(side["edges"], sorted(list(e) for e in link if link[e] == s))
            with self.assertRaisesRegex(ValueError, "colourable before deletion"):
                host.validate(dict(data, walk=data["roots"]))
            with self.assertRaisesRegex(ValueError, "ambient cap exceeded"):
                host.validate(dict(data, cap=data["cap"] - 1))
            with self.assertRaises(TimeoutError):
                host.validate(data, limit=1)
            flipped = {e: 1 - s for e, s in link.items()}
            self.assertEqual(host.validate(cones(flipped))["sides"], ans["sides"][::-1])

    def test_rejections(self):
        mixed = next(links())
        mixed[0, 4], mixed[2, 4] = 1, 0
        with self.assertRaisesRegex(ValueError, "satisfiable full link"):
            host.validate(cones(mixed))
        data = cones(list(links())[-1])
        with self.assertRaisesRegex(ValueError, "adjacent roots"):
            host.validate(dict(data, edges=data["edges"] + [[9, 10]]))
        with self.assertRaisesRegex(ValueError, "full clause counts"):
            host.validate(dict(data, edges=data["edges"] + [[2, 6]]))
        with self.assertRaisesRegex(ValueError, "K4"):
            host.validate(dict(data, edges=data["edges"] + [[1, 3]]))
        with self.assertRaisesRegex(ValueError, "invalid sign-1 edge"):
            host.validate(dict(data, one=data["one"] + [[0, 9]]))
        with self.assertRaisesRegex(ValueError, "full clause counts"):
            host.validate(dict(data, one=data["one"][:-1]))
        with self.assertRaisesRegex(ValueError, "monochromatic triangle"):
            host.validate(dict(data, roots=[], one=[]))
        with self.assertRaisesRegex(ValueError, "walk"):
            host.validate({"n": 0, "cap": 4, "roots": [], "edges": [],
                           "one": [], "walk": []})

    def test_cap(self):
        rng = random.Random(45)
        pairs = list(itertools.combinations(range(9), 2))
        for _ in range(120):
            edges = {e for e in pairs if rng.randrange(3) == 0}
            try:
                bare, tris = host.geometry(edges)
            except ValueError:
                self.assertTrue(any(set(itertools.combinations(t, 2)) <= edges
                                    for t in itertools.combinations(range(9), 4)))
                continue
            self.assertEqual(sorted(tris), triangles(edges))
            for cap in (4, 5, 6):
                direct = any(not (set(itertools.combinations(t, 2)) & bare)
                             and not triangles(set(itertools.combinations(t, 2)) & edges)
                             for t in itertools.combinations(range(9), cap + 1))
                self.assertEqual(host.safe_excess(9, cap, bare, tris,
                                                  host.budget(None)), direct)

    def test_live(self):
        # Engine-only tests. These graphs contain K4, unlike accepted hosts.
        edges = clique(0) | clique(1) | {(0, 7), (1, 7)}
        self.assertEqual(host.live_vertices(triangles(edges), host.budget(None)), set(range(7)))
        self.assertFalse(host.colourable(triangles(clique(0)), host.budget(None)))
        with self.assertRaises(TimeoutError):
            host.live_vertices(triangles(clique(0)), host.budget(1))

    def test_stop(self):
        marked = clique(0) | clique(6) | clique(12)
        steps = host.route(18, marked, set(), triangles(marked),
                           [0, 6, 12], [1, 7, 12], host.budget(None))
        self.assertEqual([len(s["live"]) for s in steps], [18, 12, 6])
        self.assertEqual([s["first"] for s in steps], [False, False, True])
        self.assertEqual([s["stop"] for s in steps], [False, False, True])
        with self.assertRaisesRegex(ValueError, "ignored successful"):
            host.route(18, marked, set(), triangles(marked),
                       [0, 6, 12], [1, 7, 13], host.budget(None))

    def test_second_trial(self):
        # Shared 5 is the optimal adaptive choice. Three bare leaves make
        # trial 0 the sole payment maximiser. Its deletion alone fails.
        marked = clique(0) | clique(5)
        bare = {(0, v) for v in range(11, 14)}

        def run(root, trial):
            return host.route(14, marked, bare, triangles(marked), [root], [trial],
                              host.budget(None))

        s, = run(5, 0)
        self.assertFalse(s["first"])
        self.assertTrue(s["stop"])
        self.assertEqual(s["pay"], 20)
        with self.assertRaisesRegex(ValueError, "trial not maximal"):
            run(5, 5)
        with self.assertRaisesRegex(ValueError, "adaptive choice not maximal"):
            run(0, 0)


if __name__ == "__main__":
    unittest.main()
