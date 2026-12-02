"""Check two small projected six-X support classifications for sole V."""

from itertools import combinations


MARKS = tuple(range(6))
ALL = (1 << len(MARKS)) - 1
A0, A1, C0, C1 = (1 << i for i in range(4))
LABELS = (A0 | C0, A1 | C0, A0 | C1, A1 | C1)


def mask(vertices):
    return sum(1 << v for v in vertices)


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, length - 1):
            yield (first,) + rest


def assignments(labels, widths):
    domains = tuple(tuple(mask(selected) for selected in combinations(MARKS, width)
                          if i not in selected and all((labels[i] & labels[j]).bit_count() <= 1
                                                       for j in selected))
                    for i, width in enumerate(widths))

    def extend(rows):
        i = len(rows)
        if i == len(MARKS):
            yield rows
            return
        for support in domains[i]:
            if any((support & (1 << j) or peer & (1 << i)) and
                   (support & peer).bit_count() + (labels[i] & labels[j]).bit_count() > 1
                   for j, peer in enumerate(rows)):
                continue
            yield from extend(rows + (support,))

    yield from extend(())


def four_profiles():
    multiplicities = ((3, 1, 1, 1), (2, 2, 1, 1), (2, 1, 1, 2))
    counts = []
    for shape in multiplicities:
        labels = tuple(label for label, number in zip(LABELS, shape) for _ in range(number))
        models = list(assignments(labels, (3,) * len(MARKS)))
        if any(set(model) != {model[0], ALL ^ model[0]} for model in models):
            raise AssertionError((shape, models))
        counts.append(len(models))
    assert tuple(counts) == (1, 2, 2), counts
    print('four L profiles:', *counts)


def eligible_old(labels, rows, positive):
    users = mask(i for i, label in enumerate(labels) if label & positive)
    co_selected = 0
    for label, row in zip(labels, rows):
        if label & positive:
            co_selected |= row
    return (users & ~co_selected).bit_count()


def one_width_two():
    before_old = after_old = 0
    for shape in compositions(5, 4):
        if sum(shape[:2]) < 1 or sum(shape[2:]) < 2:
            continue
        labels = (A0 | A1 | C0,) + tuple(label for label, number in zip(LABELS, shape)
                                         for _ in range(number))
        for rows in assignments(labels, (2, 3, 3, 3, 3, 3)):
            before_old += 1
            if any(eligible_old(labels, rows, c) < 2 for c in (C0, C1)):
                continue
            after_old += 1
            first = mask(i for i, label in enumerate(labels) if label & C0)
            second = ALL ^ first
            assert first.bit_count() == second.bit_count() == 3
            assert rows[0] & first == 0
            assert all(row == (first if label & C1 else second)
                       for row, label in zip(rows[1:], labels[1:]))
    assert (before_old, after_old) == (48, 36), (before_old, after_old)
    print('one width-two row:', before_old, after_old)


if __name__ == '__main__':
    four_profiles()
    one_width_two()
