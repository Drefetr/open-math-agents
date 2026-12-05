# Eleven highs at ordinary independence nine

Consider a $K_4$-free graph on 67 vertices with independence number nine, exactly eleven vertices of bare degree at least six, and no safe fourteen-set. Call those eleven vertices highs and call the other 56 vertices lows. A bare edge lies in no triangle. Every independent nine-set is maximum and has effective bare sum at least 52, where each outside vertex contributes at most two bare contacts. [Checked floor](Order67ElevenHighNineInitial.lean) · [Written proof](<Erdos 151 Order 67 Proof.md#ordinary-independence-nine>)

## At most six bare low neighbors

A low independent eight-set with five bare contacts at one high exceeds the ordinary local excess budget of two, so it must enlarge. At most one old anchor is lost. The resulting nine-set retains at least four bare contacts at that high and has at most two high anchors. Its raw bare sum is at most 53 and its centered excess at least two, below the effective floor 52.

If a high has seven bare low neighbors, take those seven as an independent set in the low graph. Any ordinary enlargement within the lows would produce the forbidden eight-set. The seven anchors therefore dominate the 49 remaining lows and have clique private fibers, which supply at most fourteen private vertices. The incidence count requires at least 84 ordinary low contacts, and each anchor has at most twelve since it sees the high. Equality leaves the seven anchors with no ordinary neighbor among the ten other highs. A nonadjacent pair of those highs extends the seven to a nine-set of width two retaining all seven bare contacts, a contradiction. [Checked reductions](Order67ElevenHighNineInitial.lean)

Lean 4.33.1 checked the floor, the retention bound and the six-spoke cap using `propext`, `Classical.choice` and `Quot.sound`. [Toolchain pins](Erdos%20151%20Research%20Results.md)
