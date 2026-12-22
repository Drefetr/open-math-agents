### Matching the historical integral choices

Run the fixed-X search in [Wide.py](../../integration/round5/Wide.py) on its
digest-checked packed layers and generated historical prefix. The order-67
reduction, price and run-length inputs of [Wide.md](../../integration/round5/Wide.md)
are imports. The filter operates on (H,a,E,D,e,j,X,c,m,S,T), using the **same**
marked cut c, number m of mixed highs, and exterior marked degree sums S and T
of the inactive lows and mixed highs. The slack u is D−e−c. The earlier
histogram on inactive lows has S=8r+z, and the mixed histogram with f,g,h
vertices of marked degrees five through seven has T=5f+6g+7h. This is a
necessary intersection only. We do not require a common witness for all finer
edge allocations inside the two calculations.

[Join.py](Join.py) computes a bit set for each (a,e,D,c,m,S,T) by the
integer contact prices, then intersects with the actual record mask, including
any further tests at this full key. Only these fields matter to the new test.
We make two searches. The first disables both historical dominance comparisons
among mixed profiles and tests the new condition on the resulting actual
values. The second fixes the requested X and complete record, clears the two
mixed-profile caches and discards forbidden (c,m,S,T) **before** either
historical comparison. Thus within this second calculation every retained
choice already passes the new condition. The original dominance argument of
[JointProof.md](../../integration/JointProof.md) applies to these choices,
and the two searches must agree bit for bit.

Both retain the earlier best incidence total for a fixed histogram, and the
smallest allowed inactive debt of each parity. Neither operation changes
S,T or the tuple submitted to the new test. We also retain the earlier
minimum-rich-incidence argument since the new restriction has no dependence
on that number. To pass masks to the search, shift by 77, below every input
bit, and reverse the shift on return. No gaps are filled.
