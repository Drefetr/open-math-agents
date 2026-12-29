"""Independent integer degree-sum DP for upper bounds on M(1),...,M(18).

Run with python3 -B degree_dp.py. No input tables are needed.
"""

from heapq import merge
from itertools import accumulate


def convolve(left, right):
    """Minimum cost at every sum of two indices, including both endpoints."""
    a = [x - y for x, y in zip(left[1:], left)]
    b = [x - y for x, y in zip(right[1:], right)]
    if a == sorted(a) and b == sorted(b):
        # A split of k takes two prefixes of total length k. The k cheapest
        # increments form such prefixes (break ties by within-list order).
        return list(accumulate(merge(a, b), initial=left[0] + right[0]))
    # No convexity hypothesis is required. Inspect all pairs in this case.
    out = [max(left) + max(right)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if x + y < out[i + j]:
                out[i + j] = x + y
    return out


def edge_bound(prev, r, n):
    # prev[s] bounds edges below at order s and cap r-1.
    low = max(0, n - len(prev))
    high = min(n - 1, r)
    if low > high:
        return None
    block = [d * d + prev[n - 1 - d] for d in range(low, high + 1)]
    # Index degrees relative to low. Binary powering performs n copies.
    costs = [0]
    count = n
    while count:
        if count % 2:
            costs = convolve(costs, block)
        count //= 2
        if count:
            block = convolve(block, block)

    # Sum of the per-vertex costs is <= n times the number of edges.
    for total, cost in enumerate(costs, start=n * low):
        if total % 2 == 0 and cost <= n * (total // 2):
            return total // 2
    return None


def ceilings(limit, strengthen=False):
    prev = [0]
    for r in range(1, limit + 1):
        row = [0]
        while True:
            value = edge_bound(prev, r, len(row))
            if value is None:
                break  # induced subgraphs rule out larger orders
            if strengthen and r <= 8:
                value = max(value, 6*len(row)-13*r)
            row.append(value)
        yield len(row) - 1
        prev = row


if __name__ == "__main__":
    result = list(ceilings(18))
    print("M upper bounds at ranks 1 through 18:", *result)
    if result != [2, 5, 8, 13, 18, 23, 29, 36, 44, 52, 60, 69, 79, 89,
                  100, 111, 122, 134]:
        raise SystemExit("Unexpected degree-sum bounds")
    sharp = list(ceilings(18, strengthen=True))
    print("With the small-rank edge bound:", *sharp)
    if sharp[-3:] != [110,121,133]:
        raise SystemExit("Unexpected strengthened bounds")
