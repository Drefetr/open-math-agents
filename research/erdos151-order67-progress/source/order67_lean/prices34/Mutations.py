"""Exercise extraction guards before a verifier sees any numerical prices."""
import gzip
import json
import sys
import unittest

import Extract as E

if not __debug__:
    raise SystemExit("Enable assertions")


class Mutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        E.check_sources()
        sys.path.insert(0, str(E.INTERVAL/"by_high/H34"))
        import CollisionFree as replay
        cls.groups = replay.groups(None)
        cls.masks = [(*k, v) for k, _, v in json.loads(gzip.decompress(replay.TRIAL.read_bytes()))]
        cls.model = replay.make_model(cls.groups[0][1], 27)
        E.reject_collision(cls.model)
        E.partition(cls.masks, cls.groups)

    def test_no_collision(self):
        rows, rhs, labels, s = self.model
        for name in ("inc", "inc2"):
            # Guard even an unpriced label, zero RHS or one hidden zero entry.
            tag, col = rows[0]
            for corrupt in [(rows, rhs, labels+[name], s),
                            (rows, {**rhs, name: 0}, labels, s),
                            ([(tag, {**col, name: 0})]+rows[1:], rhs, labels, s)]:
                with self.subTest(name=name), self.assertRaisesRegex(AssertionError, "collision"):
                    E.project(corrupt, [], self.groups[0][0], self.groups[0][1], 27, None)

    def test_missing_bit(self):
        e, c, d, bits = self.masks[0]
        with self.assertRaises(AssertionError):
            E.partition([(e, c, d, bits & (bits-1))]+self.masks[1:], self.groups)

    def test_duplicate_cell(self):
        k, cells = self.groups[0]
        with self.assertRaises(AssertionError):
            E.partition(self.masks, [(k, [cells[1]]+cells[1:])]+self.groups[1:])

    def test_word_bound(self):
        with self.assertRaises(AssertionError):
            E.encode([(i, 1) for i in range(27)])
        with self.assertRaises(AssertionError):
            E.encode([(1024, 1)])


if __name__ == "__main__":
    unittest.main()
