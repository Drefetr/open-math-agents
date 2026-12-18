# An exterior signing forced by a small cut

Apply this test only **after signings have been exhausted**. It holds
before and after diameter completion. Let A be the active set, O its
complement, m the number of marked edges of the cut. Assume the standard
critical minimum degree eight. Write r for the number of inactive lows
in the host being tested.

At m=0 every vertex of O is pure. Indeed the marked graph on O is
colourable by definition of A. A good colouring would sign all its
edges, since no triangle crosses the cut. Thus it has no edges.

At m=5 the cut is a star by [the crossing argument](../../integration/Proof.md).
Its centre cannot be in A. Otherwise all edges on O together with the
star admit a good colouring, since at most one active vertex is used.
No touched triangle contains an edge in A. This would be a signing.
With the centre in O, there is no triangle with two vertices in O and
one in A, so again the entire marked graph on O would be signable.
Thus precisely one vertex in O has marked degree five and the rest are pure.

More generally, if m>0 there is at least one triangle with two vertices
in A and one in O. Otherwise sign the graph consisting of all marked
edges not internal to A, which is colourable since every critical
witness uses only edges in A. In particular at least one exterior
vertex has two marked contacts to A. Also any component of the graph
of exterior vertices joined by marked edges, including an isolated
vertex with marked crossings, must contain such a vertex. Otherwise
use all marked edges incident to this component as the signing domain.
Every triangle meeting the domain is contained in it.

After diameter completion a pure vertex has degree at least six, hence
is high. Therefore for r≥1 we need m≥5, and for r≥2 we need m≥6.
In the original host, m₀≥m. Both claims apply to every completed
successor. In particular for an original 33-high obstruction, writing
q₀=D₀−e₀, every completed successor satisfies

* q₀≤4 forces exactly 34−a promotions and H=67−a.
* q₀=5 forces at least 33−a promotions and H≥66−a.

These statements use the true signing condition in addition to real
column independence. Applying the degree-six step before diameter
completion would be unjustified.
