# Two-step paths certified by actual maxima

The price of a concentrated row yields paths **to points selected
together with the centre in a maximum**. Each successful centre
sees its entire trace in two steps. A simultaneous matching of
these paths survives arbitrary bans on the first $a-1$ endpoints,
where $a$ is the avoidance price. We also get a direct order
gain when too many centres fail. There is no bound on how many
centres can compete for one endpoint.

## 1. A theorem for a finished remainder

Use a four-clique-free $B$ at safe cap $c$. A safe set avoids
triangles and bare edges, with all tips counted in $B$. Let
$k=L(c)-|B|$, where $L$ is the maximum order at that cap.
At a smaller cap than the first failure use $L(c)=M(c)$.
Take an independent row $I$ with
$$
 a=c-\max\{|T|:T\text{ safe in }B,\ T\cap I=\varnothing\}\ge1.
$$
Adding $a$ independent copies on $I$ shows $a\le k$.
Every size-$c$ safe set contains at least $a$ points of $I$,
by removing its trace.

Take independent centres $P$ outside $I$. Delete any $D$ outside
$P$ and suppose the surviving rows $R_i=N_B(i)-D$, $i\in P$,
are pairwise disjoint. Write $R=\bigcup R_i$ and
$W=V(B)-(P\cup D)$. Put $\epsilon=1$ if there is an independent
$J\subseteq W-R$ meeting every size-$c$ safe set of $B$ avoiding
$D$, and zero otherwise. One can test just $J=I-(R\cup D)$
for a sufficient condition. In particular if $|I\cap R|<a$
then $\epsilon=1$.

**Local maximum theorem.** With at most
$$
                      k+|D|-a+1-\epsilon                         \tag{1}
$$
exceptions, every $i\in P$ has the following property for
**every** independent $X\subseteq W$. Some size-$c$ safe set
$T$ of $B$ avoids $D$, contains $i$, and satisfies
$$
                 T\cap X\ \subseteq\ N_B(R_i).                  \tag{2}
$$
Here neighbourhoods are open unions. Thus each selected point
of $X$ is reached in exactly two steps through a surviving
neighbour. The two-edge path need not be shortest. For $X=I-D$
at least $a$ distinct endpoints occur in this one maximum.
Other centres may belong to it. Maxima for different requests
may differ.

If the last unit in (1) cannot be saved, there is already one
size-$c$ safe set avoiding $D$ with its entire $I$ trace inside
$R$. This follows by testing the indicated $J$. In contrast,
(2) concerns paths of length two and prescribes the centre.

## 2. Construction giving the price

Let $F$ be the exceptional centres. Choose separately at each
$i\in F$ a failing $X_i$, and put $E_i=X_i-N_B(R_i)$.
On the graph after deleting $D$, replace each $i\in F$ by
two independent sites $u_i,v_i$, both seeing $R_i$. Other
centres stay unchanged. Order $F$ arbitrarily and join $u_i$
to $v_j$ for $i<j$.

Give each point $x\in E_i$ a bare contact to one of the two
sites as follows.

* If $x\in R_i$, it is already isolated there and sees both.
* If $x\in R_j$ for another $j\in F$, put it on $v_i$ for
  $i<j$ and on $u_i$ for $i>j$.
* Otherwise put it on $v_i$.

The order switch of [OrderedVetoes](OrderedVetoes.md) works
even though the $E_i$ differ. For a point of owner $j$,
every $u$ index carrying it is at least $j$ and every $v$
index at most $j$. A point without such an owner appears
only on $v$ sites. Thus all ordered edges are bare.
The extra points are isolated in their own site rows by
independence and the definition of $E_i$. In particular no
original bare edge gains a tip and the output is four-clique-free.

Add $a-1$ independent sites on $I-D$ with no further contacts.
If $\epsilon=1$, add one more on $J$ joined to **all** $u_i$.
These edges are bare since $J$ misses $R$ and every $u_i$ sees
only points of $R$ on the exterior. The new contacts to $J$
are bare as well.

Project selected centre sites to their originals, obtaining a
safe set $T$ in $B$ together with the selected old points.
Indeed the copies preserve all surviving old bare exclusions
and test all opposite triangle pairs. No two original centres
are adjacent. At most one centre can occur twice before
projection, by the ordered edges. A double excludes the $J$
site and ensures $T\cap E_i=\varnothing$.

If a full $I-D$ site is selected, $T$ misses $I$. The full
sites together with the possible double or the $J$ site
cost at most $a$. Without full sites, the $J$ site requires
$|T|<c$ by its hitting property. A double also requires
$|T|<c$, since otherwise $T$ would solve (2) for $X_i$.
Thus the cap holds throughout. The order gain over $B$ is
$$
                   |F|+a-1+\epsilon-|D|.
$$
This proves (1). The reserve sites alone would only give a
gain of $a$. Here the same single unit of reserve pays for
the possible double at **any** exceptional centre.

## 3. Matching endpoints after arbitrary bans

Initially take $D=\varnothing$ and disjoint centre neighbourhoods.
Set $s=k-a+1-\epsilon$ using the initial test. For each $i$
let $\mathcal T_i$ be the traces $T\cap I$ from all maxima
in (2) with $X=I$. If $Z\subseteq I$ hits every trace for
each centre in $Q\subseteq P$, then
$$
                              |Q|\le s+|Z|.                       \tag{3}
$$
Indeed use $D=Z$ in (1). A former $J$ can be trimmed by $Z$
and still works. A new witness avoiding $Z$ would be an old
one, since the allowed two-step paths only shrink.

Put $A_i=\bigcup\mathcal T_i$. For $|Q|>s$,
$$
                   \left|\bigcup_{i\in Q}A_i\right|
                             \ge |Q|-s+a-1.                       \tag{4}
$$
At least one trace exists, and deleting all but $a-1$ points
of this union hits every trace. Apply (3). Thus after forbidding
any $a-1$ endpoints, Hall's theorem with $s$ dummy endpoints
matches at least $|P|-s$ centres to distinct permitted endpoints.
The middle vertices are distinct by disjointness and lie outside
$I$ by independence. This gives physically disjoint paths.
The bans apply to matched endpoints. The certifying maxima
need not avoid the bans or coexist.

In particular every such pool with $|P|>s$ satisfies
$|P|\le |I|+s-a+1$. At $k=a$ and $I$ anticomplete to $P$,
every centre is matched even after the bans. The corresponding
centre maxima select no points of $I$ beyond their two-step
reach. A large number of unrestricted paths alone would not
imply that assertion.

## 4. Simultaneous use with the original marked hub

Use [JointCutCredit §1](JointCutCredit.md) with its $G,h,Q,Y,A$
and nonempty $Q$, taking $B=G-Y$, $c=C$, $k=|Y|$. Use the
allowed starts including newly isolated neighbours. Choose
$I,P$ disjoint from $h,Q$ and $P$ disjoint from $A$ and
anticomplete to $h,Q$. Require every centre of $P$ to have strictly lower highest
link type than $h$ in $G$ (unmarked centres qualify). Take $D\supseteq A$ outside the labels and $P$, and
exclude $h,Q$ from $X,J$. Then (1) improves to
$$
                  |F|\le k+|D|-|Q|-a+1-\epsilon.                 \tag{5}
$$
Here exceptions are defined with the restricted choices of $X$.

Run the ordered hub construction after $Y,D$ and the construction
of Section 2 on the other centres simultaneously. There are no
edges between their sites. The original labels in the two
constructions are mutually independent. After projection of
the hub sites as in JointCutCredit, the argument of Section 2
still applies, since no additional contacts of that section
use hub labels. The sole additional triangles are lifts of old
triangles at duplicated centres of $P$. In each exterior link
these are ordinary vertex duplications with identical neighbours.
They map back to the old centre and their surviving edges are
read off from its old incidences at every threshold, exactly
as for centre lifts in OrderedVetoes §3. No triangle uses
both types of label. The $P$ copies themselves have empty
profiles at and above the hub threshold by the strict type
condition. Thus the hub comparison at equality still applies. The gain over
$G$ is $|F|+a-1+\epsilon+|Q|-1-k-|D|$, which must be strictly
negative. This proves (5). The argument of Section 3 now
works with initial deletion $D$, traces on $I-D$, and $s$
the right hand side of (5). This pays for both constructions
from the same deletion and the same avoidance test.


## 5. Paths without the maxima

Take $r\ge2$, $a\ge1$. Use a complete bipartite graph on $I$
of size $r+a$ and an opposite shore of size $r$. Choose distinct
$x_i\in I$ for $r$ new centres $i$. At each centre add the
path $p_i,y_i,i,z_i$, and join $z_i$ to $I-\{x_i\}$.
There are no other edges. This connected triangle-free control
has cap $c=|I|+2r$. The bipartite block contributes at most
$|I|$, with equality only on $I$, and the paths at most $2r$.
Taking $I$, all centres and all $p_i$ attains the bound.
Avoiding $I$ costs exactly $a$, by using the opposite shore.

Even after any $a-1$ endpoint bans each centre can reach at
least $r$ endpoints via its private $z_i$, giving a full
disjoint matching. Yet **every** maximum uses the unreachable
$x_i$ at each centre. All $r$ centres fail (2) for $X=I$.
The construction with $J=I$ gains $a+r$ vertices at unchanged
cap, compared with $a$ for the full copies alone. To exercise
the order switch on the very same graph take instead
$X_i=\{x_i\}\cup\{y_j:j\ne i\}$. These independent vetoes
still fail by $x_i$, and every $y_j$ changes sides across its
owner. All $u_i$, all $p_i$ and $I$ still attain the cap.

Adding every missing $z_i x_i$ leaves the original cap and price unchanged. Now one maximum (all centres, the $p_i$ and $I$) certifies all centres for $X=I$.

The [checks](localised_maxima.py) test the construction,
including preliminary deletions and marked centre lifts.
This family is below extremal order. We have not proved that
an actual first failure supplies enough exceptional centres,
or that their surviving local maxima are incompatible.
