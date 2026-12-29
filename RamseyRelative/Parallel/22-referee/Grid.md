# The device and the slot count

I use $g$ for the inner sampling parameter and $h$ for the outer one.
This separates two limits that use the same letter in the source.
The proof below first checks the **original** [device](../12-synthesis/Device.md)
and [block](../12-synthesis/Host.md#2-a-block-protecting-up-to-k-vacancies).
Section 5 gives independent simplifications.

## 1. Reconstructing a level replacement

Fix $k\ge1$, $q=1009$, $d_0=(q-1)q^k+1$ and $G=(\mathbb Z/q)^{d_0}$.
For each of $n_g=g^{20}$ copies use pairs $E_x,O_x$ indexed by $G$.
Put in $E_xO_x$ and $E_xO_{x+\epsilon_i}$ for every coordinate $i$.
The total pair count is $r=n_g q^{d_0}$. Attach the two parities to
different anchors. A direction is the sum of a set of $q$ coordinates.
There are $D_0=\binom{d_0}{q}$ of them. Use one summand as the step
of that direction's lines in every copy. Every grid edge from $E$ to
$O$ increases every direction by zero or one modulo $q$.

A selection avoiding the new edges takes at most one per pair. Call
an empty pair a hole. If the $O$ at the start and $E$ at the end of
a forward interval are forbidden, a hole occurs **in the closed
interval**. In fact, with no hole, the forced initial $E$ propagates
to the end. Equivalently, on $l$ positions the $l-1$ edges from each
$E$ to the next $O$ cover every available point after those two
forbiddances. This second proof gives local certificates that add
over disjoint index sets.

In each copy for each direction $\phi$ make five packets, completely
joined in cyclic order. Each contains one decoy per line. Decoy $j$
on a line forbids $O_{-j},E_j$ on that line, with subscripts here
denoting $\phi$-levels. It also forbids the point at
$$
 50+52b+8a+j\quad(0\le b\le3,\ 0\le a\le4),
$$
of parity $O$ for $j\le b+1$, otherwise $E$. Levels are reduced
modulo $q$. The four bands run from $51+52b$ to $87+52b$.
The last ends at 243. Within a band the starts of successive rounds
are eight apart and each round spans four steps.

* One decoy charges $[-j,j]$. If packets $j<j'$ both occur on a
  line, band $b=j-1$ provides five intervals from the contact of
  $j$ to that of $j'$, each with forbidden $O$ first and $E$ last.
  They are disjoint and pay for every selected decoy on that line.
  Distinct parallel lines share no indices. Thus one direction can
  be paid entirely in $W=[-5,5]\cup[51,243]$.
* To use the full packet $j$, omit level zero throughout the copy.
  Select $O$ for $1\le\phi<\theta_j=50+52(j-1)$ and $E$ above or
  at the cut. No grid edge is internal, including at the wrap.
  The last secondary $E$ contact, if present, is at
  $\theta_j-20+j\le\theta_j-15$. The first secondary $O$ contact,
  if present, is at $\theta_j+j$. The two primary contacts are also
  avoided. Indeed every such choice avoids **all** $O_{-i},E_i$ for
  $1\le i\le5$. Each packet recovers exactly the $q^{d_0-1}$ holes.

Reserve one different copy per direction, possible once $g$ is large.
In that copy on a chosen line for that direction join $e$ to $O_{350}$
and $f$ to $E_{360}$. No other trigger contacts are needed. At most
one trigger sees an anchor, and it sees at most one. Give its contact
parity the other anchor. With both triggers present the interval
$[350,360]$ costs a hole in the reserved copy of **any** chosen
direction. With neither anchor and at most one trigger, the entire
parity opposite the active trigger's contacts is available, with no
decoys. The paths $O_0,E_0,O_{\epsilon_1},E_{\epsilon_1}$ in $k+1$
distinct copies are induced and mutually anticomplete among grid points.
Here the subscripts are grid indices. In particular the last $E$ misses
the initial $O$.

## 2. Incidences, additional contacts and triangles

There are $A n_g$ decoys with $A=5D_0q^{d_0-1}$. Both $A,D_0$ are
constants in this limit. Assign incidences of decoys with nonreserved
copies independently at rate $g^{-19}$. With $K=4e\max(1,A)$, each
degree reaches $\lceil Kg\rceil$ with probability at most
$4^{-\lceil Kg\rceil}$ by the subset bound $(e\mu/a)^a$ for a tail
at $a$ of a Bernoulli sum of mean $\mu$. This beats the $O_k(n_g)$
tests. A Hall violation of size $s\le n_g/100$ puts all neighbours of
$s$ decoys in some $s-1$ copies. The total failure probability is at most
$$
 \sum_{s=1}^{\lfloor n_g/100\rfloor}
 (A n_g^2)^s \exp[-s g^{-19}(n_g-D_0-s+1)]
 \le \sum_{s\ge1}(A n_g^2 e^{-g/2})^s=o(1).
$$
Fix such incidences. Small-set expansion applies to **every subset**
of the later rival list, even when its members have the same packet
or direction.

For a decoy of direction $\phi$ and packet $j$, in each assigned
copy put a pair of primary contacts along a $\phi$-line for **every**
$\psi\ne\phi$. Centre the line at $\phi=0,\psi=400$, for example by
setting one coordinate of $\psi\setminus\phi$ to 400 and all others
to zero. The two supports have equal size and differ. The charging
interval has $\psi$ in $[395,405]$ regardless of whether the chosen
step belongs to $\psi$. Repeated contacts have no effect. The full
choice in direction $\phi$ avoids these points even if the receiving
copy uses another packet.

Here is the triangle check before random edges between directions.

1. Grid edges have neither common anchor nor common trigger. Each
   grid point sees at most one of each and, if both, those two are
   nonadjacent. This covers edges of the exterior among the four
   attachment vertices as well. No other external vertex has any
   private contact.
2. One decoy's unlike grid contacts cannot be adjacent. Primary
   residues have cyclic distance at least two, different bands are
   separated by at least 16, and a band has only one parity for
   that packet. The primary residues are far from every band.
   This uses levels across lines, so covers extra contacts even
   back in the home copy.
3. Distinct packets of the same direction have disjoint level lists
   within a copy, including the first and last packets. The primary
   contacts added elsewhere use the same residues. The packet joins
   form a blowup of a five-cycle and decoys touch neither triggers
   nor anchors.

Consequently every new edge is bare. The old graph's triangle list
is unchanged.

## 3. Mixed directions

Given the fixed incidences, a decoy sees $O_k(g)$ grid labels and
each grid label sees $O_k(g)$ decoys. The latter follows from the
copy degree bound and the fixed local packet count. Across directions
there is no common decoy neighbour yet. Hence avoiding all common
neighbours rules out $O_k(g^2)$ partners per decoy.

Put $H_g=\lceil n_g/1000\rceil$. Independently sample eligible
cross-direction edges at rate $g^{-19}$. Two $H_g$-sets using disjoint
collections of directions have at least $H_g^2/2$ eligible pairs for
large $g$. Their mean is at least $n_g g/(2\cdot10^6)$. A lower
half-tail $e^{-\mu/8}$ beats even $4^{A n_g}$ choices. A new triangle
has at least two sampled edges and consists entirely of decoys.
There are $O_k(n_g)$ old decoy edges. The expected number of new
triangles is at most
$$
 O_k(n_g^2g^{-38}+n_g^3g^{-57})=O_k(g^2+g^3).
$$
With probability tending to one there are fewer than $g^5$.
Deleting every sampled edge in them costs at most $3g^5=o(n_g g)$
globally and leaves every test positive. This argument conditions
only on the already fixed incidence graph. No independence after
triangle removal is needed.

Given any selection avoiding the new edges, if it has fewer than
$4H_g$ decoys choose any $\psi$. Otherwise some direction has at
least $H_g$ selected decoys. If all had fewer, accumulating whole
directions until reaching $H_g$ would use fewer than $2H_g$ and
leave another $H_g$ in disjoint directions, which is impossible.
Once a direction reaches $H_g$ fewer than $H_g$ lie outside it.
Thus in both cases fewer than $4H_g\le n_g/100$ rivals remain.

Charge the chosen direction in $W$ on its parallel lines. Charge
both triggers, if active, **once** in its own reserved copy outside
$W$. Match the rivals by §2 to distinct nonreserved copies and use
the interval specified for rival against $\psi$ in each one.
These last intervals are pairwise disjoint by copy, avoid $W$ by
level and avoid the trigger by reservation. Even a receiving copy
full of selected $\psi$-decoys presents no problem. With $z$ selected
decoys the private occupancy is at most
$$
 r-\big(z+\mathbf1_{\{e,f\}\text{ selected}}\big)+z .
$$

Finally take a bipartite private set $L$ using at most $k$ grid
labels, with both triggers and anchors absent from the intended
selection. Stack their indices as rows, with repetitions allowed
across copies or parities. Among $d_0$ columns at most $q^k$ patterns
occur. Some $q$ columns coincide, so their sum vanishes on every
listed row. This includes the empty list. In this **single**
direction, in each copy at least one entire packet misses $L$.
Otherwise one representative from each packet forms a five-cycle.
Use the full choice of §1 for a missing packet in each copy.
The deleted level contains every listed grid index. The extra
contacts miss the choices by §2 and no added edge joins decoys of
this same direction. The result has size $r$ and misses $L$.
Fix one successful finite device now, including all its incidence
and edge choices. No probability is spent once per outer block.

## 4. The original slot system

Use $l$ slots with $p_0$ total labels, each a singleton or a bare
pair. A designated signed selection lies in the two old anchor
rows and has one label per slot. The counting argument builds on [02 §3](https://github.com/Drefetr/open-math-agents/blob/f49dc0e4b2eeabeb8659fb96eb4e11c87e9f1237/RamseyRelative/Parallel/02-resilient/Two.md)
and the protected path idea of [10 §3](https://github.com/Drefetr/open-math-agents/blob/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit/OneContact.md).
Each slot has $k$ numbered pools with $u=5(2k+1)$ alternatives per
pool arranged in disjoint bare five-cycles. Insert one private device
per nonadjacent alternative pair with the same number or same slot,
and one per alternative and its own slot label. No other trigger
pairs are used. All alternatives miss both anchors. Private interiors
are disjoint and no triangle uses two interiors. The device count and
budget are
$$
 D_l=k\left[\binom{lu}{2}-lu\right]+l\binom{k}{2}u^2+kup_0,
 \qquad M_l=l+rD_l .
$$
The first term subtracts $lu$ cycle edges **per number**. The second
counts different numbers within a slot, disjoint from the first.
The last accounts for both labels of any paired slot.

If $v$ slots are empty, $a$ alternatives selected and $f$ devices
doubly triggered, the contribution is at most $M_l-v+a-f$.
Strike alternatives whose slots are occupied, paying one distinct
slot conflict each. Strike one endpoint per remaining conflict as
needed. At most $f$ strikes leave at most $\min(v,k)$ alternatives,
because any two selected alternatives are nonadjacent and the
survivors now use different slots and numbers. Thus the loss is at
least $(v-k)_+$. Here only edges of the construction known to be
bare are used for exclusions.

For avoidance take any bipartite $L$ with at most $k$ old labels
in the anchor union. Mark the slot of every slot label of $L$ there.
In a device whose grid meets $L$, mark its slot trigger's slot if
present and forbid its alternative triggers. Every grid label is
an old label. Each charged label marks at most one slot and forbids
at most two alternatives. Thus there are at most $k$ marks and $2k$
forbidden alternatives. Empty the marked slots of the designated
choice, assigning different numbers to those slots. Each assigned
pool has a cycle free of forbidden alternatives, and at least one
point of that cycle is outside $L$. Take it. No device has two
active triggers, and every grid touched by $L$ has neither. There
use §3, elsewhere an available full parity, which uses no decoys.
All kept slot labels avoid $L$ since the designated choice was
inside the old union. A prescribed path singleton remains compatible.
The count is exactly $M_l$. This proves avoidance even when many
releases touch the same device or devices share triggers.

## 5. Two reductions in the construction

These are modifications of the paper proof, separate from the verdict.

* **Two secondary contacts suffice.** Keep only $a=0$ in bands
  $b=1,3$. At most two packets occur on a line by the cycle joins.
  Charge one decoy in $[-5,5]$. Two nonadjacent packet numbers must
  straddle the cut after 2 or after 4, since the successive groups
  $\{1,2\},\{3,4\},\{5\}$ contain only adjacent pairs. Charge a
  second in that cut's band. The new contacts are a subset of the
  old ones. Reapply the same eligibility and sampling proof to this
  prescription. The parity replacement and rival charges are unchanged.
* **One outer cycle per slot and number suffices.** Put $u=5$ and
  recompute all budgets before choosing $h$. A slot label in $L$
  still marks its slot. If $L$ touches $E$ in a device, disable the
  trigger seeing $O$. If it touches $O$, disable the trigger seeing
  $E$. Disable a slot trigger by marking its slot, an alternative
  by forbidding it. With $v$ marked slots and $F$ forbidden alternatives
  we have $v+F\le k$. Each vacancy has at least $k-F\ge v$ numbers
  whose cycle is clean, so assign distinct ones greedily. Choose an
  alternative outside $L$ on each. A singly touched grid can now use
  the untouched parity because its incident trigger was disabled.
  A doubly touched grid can use §3 since both triggers were disabled.
  The others use an available parity. The conflict and loss proof
  is unchanged.

Both avoidance arguments use only the absence of an induced five-cycle
in $L$. The packet representatives have no chords, including after
selection of cross-direction edges. Outer cycles also have no chords.
[Counts §5](Counts.md#5-a-stronger-transversal-statement) uses this
observation for a variant of the whole theorem.
