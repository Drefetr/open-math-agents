# A degree-preserving switch changes whether one side extends

For every integer $C\ge15$ there is a $K_4$-free graph $G$ on $2C+1$ vertices
with $S(G)=C$ and a vertex $v$ with ten marked neighbours. There are two
good colourings after deleting $v$, with **identical red and blue degrees
at every remaining vertex** and identical independence numbers $(C,C-1)$.
The first red side admits no one-vertex extension of cap $C$, even allowing
the new neighbourhood anywhere in the remainder. The second red side
admits one inside $N_G(v)$. Neither colouring extends at $v$ as a good
two-colouring.

This separates three questions involving fixed terminal graphs. The host
itself is colourable and the blue side always has slack. There is no
claim that the root is live in a minimal noncolourable witness, nor that
the example defeats a choice of sides or a change to old edges.

## Construction

Take five disjoint complete bipartite graphs $K_{m_i,m_i}$, indexed by
$i=0,\ldots,4$, with $m_i\ge3$ and $\sum m_i=C$. Distinguish one vertex
on each shore, labelled $i^+$ and $i^-$. Call these the literals and the
other vertices guards. Join $v$ to all ten literals and no guards.

Write $D$ for the five within-block pairs $i^+i^-$. Add six edges $F$
and two edges $P$ between blocks as follows.

$$
\begin{aligned}
 F={}&\{0^+1^+,\ 1^-2^+,\ 2^-0^+,\
             0^-3^+,\ 3^-4^+,\ 4^-0^-\},\\
 P={}&\{1^+3^+,\ 1^-3^-\}.
\end{aligned}
$$

The graph $D\cup F$ consists of two disjoint five-cycles joined by
$0^+0^-$. The two edges of $P$ are disjoint, and each joins vertices
with no common neighbour in $D\cup F$. Thus the literal graph has no
triangle. The neighbours of a guard are confined to one independent
shore. Consequently every triangle consists of $v$ and one edge of
$D\cup F\cup P$, and there is no $K_4$. The bare edges are exactly the
within-block edges outside $D$.

## The cap

Avoiding bare edges in a block allows a subset of one shore or the two
literals alone. Since $m_i\ge3$, attaining $m_i$ requires the whole of
one shore. Thus any safe set omitting $v$ has size at most $C$, and
every choice of five whole shores attains it.

Any choice of one literal per block contains an edge of $F$. Indeed,
choosing $0^+$ forces $1^-$ and then $2^-$ if the first two edges are
avoided, contradicting the third. Choosing $0^-$ gives the same
contradiction in blocks 3 and 4. Therefore a safe set containing $v$
cannot have $C$ other vertices. This proves $S(G)=C$.

## The two colourings

Both sides always retain the ambient bare edges. Put
$V=\{1^+1^-,3^+3^-\}$. Use the following colours for the remaining
marked edges.

| Colouring | Red | Blue |
| --- | --- | --- |
| 0 | $D$ | $F\cup P$ |
| 1 | $(D\setminus V)\cup P$ | $F\cup V$ |

There are no triangles left after deleting $v$, so both colourings are
good. Swapping the two matchings $V,P$ preserves both degrees pointwise.
Every blue side has independence number at most $C-1$ by the argument
for $F$. Equality follows by choosing shores with signs $(+,+,+,-,-)$
and deleting $0^+$, which destroys the only blue edge in that selection.

For a triangle-free side $H$ of cap $C$, the new neighbourhood $A$
must be independent and must hit every independent $C$-set. These two
conditions are sufficient as well, by considering triangles and
independent sets containing the new vertex.

* **Colouring 0.** The red side is the disjoint union of the five
  complete bipartite graphs. An independent $A$ uses at most one shore
  per block. Opposite shores give an independent $C$-set disjoint from
  $A$. There are $32$ independent $C$-sets.
* **Colouring 1.** Independent $C$-sets on the red side choose opposite
  signs in blocks 1 and 3, with the other three signs arbitrary. There
  are $16$. The pair $A=\{1^+,1^-\}$ is now independent and hits all of
  them. Both red sides therefore have independence number exactly $C$.

Finally, any simultaneous extension would have to use a red spoke at
one or both ends of each blue edge, and at most one end of each red
edge. In colouring 0 the red spokes select at most one literal per
block. In colouring 1 the two blue edges of $V$ demand at least one
selection in each of blocks 1 and 3, and the two red edges of $P$
permit at most two selections there in total. So again there is at
most one selection per block. In either case the blue spokes contain
a choice of one literal per block, hence an edge of $F$, a contradiction.

Thus deciding extendibility of a designated side requires more than the
host, its deletion, both per-vertex degree lists and the two independence
numbers. The family of traces of independent $C$-sets on the permitted
neighbourhood, together with the induced edges there, is sufficient.
The example also shows why covering every opposite-colour edge can be
strictly stronger than hitting the necessary traces.

## Reproduction

Run `python3 -B RamseyRelative/obstruction.py` from the repository root.
For $C=15,19,20,21$ this reconstructs ambient triangles and marked edges,
checks both degrees at each vertex and tests all $2^{10}$ spoke
colourings. For the independence and hitting checks it enumerates all
$5^5$ guard completions maximal at fixed literal trace. In one block the
possibilities are either whole shore, either shore without its literal,
or both literals alone. Any independent set extends to one of these
completions without changing its literals, and adding guards creates
no inter-block edges. This also tests arbitrary neighbourhoods, including
those using guards. The computation is a check of the elementary proof
above and has no role in the finite endpoint.
