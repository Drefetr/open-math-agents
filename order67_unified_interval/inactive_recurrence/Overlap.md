# When can an order-24 support have other active vertices?

Assume the order-67 host hypotheses at 33–43 highs. Let C support a critical graph Q of order 24. Let A be the union of all critical supports, a its order and s = a−24. Put q = |E(G[C])|, counting every ambient edge. Write Z = 2|E(G[A])|−8a.

**If 1 ≤ s ≤ 3 then q ≤ 107.** In particular a 108-edge core cannot coexist with one, two or three additional active vertices. This conclusion uses the private-group coverage bounds in [Coverage.md](Coverage.md), independently of deletion prices or signing.

Each additional vertex has at least eight neighbours in the critical union. The induced graph on the s additional vertices has at most ⌊s²/3⌋ edges by the K₄-free Turán bound. Summing their degrees counts these edges twice. Thus

    Z ≥ 2q−192 + 8s−2⌊s²/3⌋.

The same argument holds with the critical union alone and its own edge counts on C and A. The relevant coverage rows give the following bounds after dropping nonnegative costs and using parity.

| a | Coverage bound | Z at most | Increment | q at most |
|---:|---:|---:|---:|---:|
|25|284Z ≤ 8864|30|8|107|
|26|210Z ≤ 7510|34|14|106|
|27|21Z ≤ 849|40|18|107|

By [the 106-edge theorem](../critical_transfer/Frontier.md) the second row forces q = 106. At equality in the last column of any row, Q can have fewer than q edges only if q = 107. In all equality cases every additional vertex has exactly eight neighbours in A, all in the critical union, and the additional vertices induce a clique. Their respective numbers of neighbours in C are seven each for s = 2 and six each for s = 3. At s = 2 the whole graph on A equals the critical union. At s = 3 the same holds if Q has 107 edges.

For the equality claim, equality holds throughout the incidence estimate. Each additional vertex already has at least eight critical neighbours. The Turán cap for s ≤ 3 is the complete graph. If Q fills G[C], this accounts for every ambient edge of G[A].

This is a restriction on overlapping supports. It leaves the case where A itself has order 24 open.
