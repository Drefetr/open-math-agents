# Reserving one colour for unrestricted contacts

Work in the graph of [HubPlacement](HubPlacement.md), with $q$
deletions including the chosen hub, and let $H$ be the intrinsic
remainder. The strict gain below works for any $q$ deletions at
maximum order. Safe sets avoid bare edges and triangles.
Use $m=q+1$ sites, or $m=q$ when the final rows obey the joint
profile rule of HubPlacement. Independent final rows always qualify.

The common allowance $a$ of [SharedTrimming](SharedTrimming.md)
can be exceeded. The extra contacts need not be isolated everywhere.
A single colour can shelter all the requests left over after assigning
the isolated contacts. Failure at the first extra point forces a
rectangle of high **individual** contact degrees into private rows.

## 1. Placement with a final reserve

Let $J$ be triangle-free on $m$ vertices with independence $a$.
Fix a maximum independent set $B$. Properly colour $J-B$ with
$h$ nonempty colours of sizes $c_1,\ldots,c_h$ in any order.
These are the ordinary colours. There is always a choice $h\le a$,
since $\Delta(J)\le a$ and every remaining vertex sees $B$.
The construction is available at the inverse Ramsey scale by taking
$m$ points of an extremizer at the least $a$ with $M(a)\ge m$.

Take an independent pool $P$ of $p\ge m$ requests in $H$. Every
safe set containing any one of them has size at most $C-a$.
Let $D$ contain all points seeing at least two requests. Thus
$R_i=N_H(i)-D$ are pairwise disjoint private rows. We may take
$D$ to consist just of the shared points. Write $s_H$ for safe
rank with tips frozen in $H$.

Call $Z\subseteq D$ sufficient if $s_H(D-Z)\le a$.
Use disjoint sufficient sets $Z_0,Z_1,\ldots,Z_h$. For $j>0$
require $Z_j$ independent. Assign distinct requests to all positions.
A position of ordinary colour $j$ assigned $i$ needs
$Z_j$ anticomplete to $R_i$. There is **no such test** for $B$,
and $Z_0$ need not be independent.

**Theorem.** These data give an installation at cap $C$. For ordinary
positions use $R_i\cup Z_j$, including points even when they did not
see $i$. At positions of $B$ use $R_i\cup(Z_0\cap N_H(i))$.

Adjacent rows are disjoint. Each row is triangle-free and every edge
within it has the original tip $i$. Thus adding the template on these
rows creates no four-clique and leaves exterior safety unchanged.
All pins in an ordinary $Z_j$ are isolated in their row and have bare
site contacts. This distinction is why one may add new contacts there.

Suppose a safe excess has exterior part $T$ and $u>0$ positions.
They are independent, so $u\le a$. No request occurs in $T$ by
$|T|>C-u$. If an ordinary colour $j$ participates, $T$ misses
$Z_j$. Drop $T\cap D$, costing at most $a$. Otherwise drop only
$T\cap(D-Z_0)$, again costing at most $a$. In either case all $u$
represented requests can return together. Outside the drops each
selected bare neighbour would have been a row isolate, and each
selected link edge would have been tested by its site. Requests
are independent. This yields size at least $|T|+u-a>C-a$
through a request, impossible.

Thus at strict gain the assignment cannot exist. At an order tie
the same conclusion requires the stated profile qualification.
In particular the test does not assume that a partial link
automatically preserves a profile.

## 2. A degree obstruction across the whole pool

Suppose $|D|=a+t$, $t\ge1$, so **any** $t$ points are sufficient.
Put
$$
 b(x)=|\{i\in P:N_H(x)\cap R_i\ne\varnothing\}|,\qquad
 L=p-m+a+1.
$$
For strict gain, or when all proposed installations are profile
eligible, we have the following alternative. Either $ht>a$, or
there is a set $E\subseteq D$ with
$$
 |E|\ge a+t-(h-1)t,\qquad
 \sum_{x\in Z} b(x)\ge L
 \quad\text{for every independent }t\text{-set }Z\subseteq E.       \tag{1}
$$

Indeed greedily pack disjoint independent $t$-sets in $D$ each
incompatible with fewer than $L$ requests, where incompatibility
means an edge to the private row. If $h$ are found, at least $t$
points remain for $Z_0$. For each ordinary colour in turn choose
its $c_j$ requests among the unused compatible ones. At least
$m-a$ were compatible initially, enough even at the last ordinary
colour. Any $a$ remaining requests work on $B$. Section 1 excludes
this, so take $E$ to be the rest after a maximal packing.
In fact every tested $Z$ there sees at least $L$ **different**
private rows.

If $H[D]$ is triangle-free, at least
$$
                   a+t-(h-1)t-M(t-1)                             \tag{2}
$$
points have $b(x)\ge\lceil L/t\rceil$, since the low-degree points
of $E$ have independence less than $t$. In general replace $M(t-1)$
by $R(4,t)-1$. These count distinct physical edges at each point
because the private rows are disjoint. Whenever $x$ also sees the
corresponding request $i$, the edge to $R_i$ supplies a triangle
at $ix$. In particular **every charge is a triangle** for a common
core seen by all requests. For a general shared set only the
crossing edges are assured.

At $t=1$ there is no qualification on $H[D]$ or on $ht$. At least
$a+2-h$ points each see $p-m+a+1$ private rows. In fact for **some** $1\le j\le h$ at least
$a+2-j$ points each see $p+1-\sum_{l=1}^j c_l$ private rows.
Take the $h$ most compatible pins and use them in increasing order
of compatibility. If the pin in place $j$ has at least the prefix
size in compatible requests at every step, the assignment succeeds.
At the first failure the first $j$ pins and every unchosen pin obey
the asserted bound. Taking small colours first strengthens the
early failure thresholds.

## 3. Folding private components before testing compatibility

All the assignment and counting arguments above remain valid with
the following stronger compatibility rule for ordinary colours.
Write $K_i=H[R_i]$, and let $X$ be the points of $R_i$ seeing the
proposed independent pin set $Z$. Require

* $X$ contains no bare neighbour of $i$ in $H$,
* every component of $K_i$ meeting $X$ is bipartite with all its
  points of $X$ in one shore.

Keep the untouched components and take just the **opposite** shore
in each touched component. Add the pins. These have no remaining
row neighbours. Each retained shore point is isolated, so a passing
selection avoids it. Every private edge is thus still tested or
has an excluded endpoint. A bare neighbour of $i$ is isolated in
$K_i$ already and stays in the row. This is all the ordinary-site
argument requires once $D$ is dropped. The reserve rows stay full
on their private parts. At an order tie check the modified rows
against the same profile rule.

This test is exact for subrows of $R_i$ keeping the pins isolated
and enforcing all private bare and pair tests on every safe
selection. A dropped bare point itself witnesses failure. Every
private edge at a dropped point must have a retained isolated
other end, since otherwise the two ends alone pass and are safe
in $H$ with tip $i$. Hence from any forced omission the dropped
and isolated states alternate through the entire component.

For $t=1$ replace $b(x)$ throughout by the count of requests
**failing this test**. For a common core, $xi$ is present and a
neighbour of $x$ in $R_i$ cannot be bare at $i$. Failure is
equivalent to a nonbipartite component containing $x$ in
$H[R_i\cup\{x\}]$. Indeed a bipartition of that component is
exactly the required consistent choice of shores. Thus at least
$a+2-h$ different common points each force at least $p-m+a+1$
such nonbipartite components, one per affected request.
For fixed $x$ these contain odd cycles of length at least five,
disjoint outside $x$, each with its actual request as a common
tip. The cycles need not pass through $x$. This is a condition on
the private parts plus **one** point, even if the whole links
are already highly chromatic. For several pins use incompatibility
of the full set in the packing argument, since individually valid
shore choices can disagree.

## 4. A separation at every width

Take any triangle-free template with $m>a=\alpha(J)$. Use $m$
independent requests with a common independent set of $a+1$ neighbours,
and one private leaf each except at a single leafless request.
The rank is $C=m+a$. Indeed all neighbours fit, and a selection
using a request has size at most $m$ by the private edges.
All requests together attain $m$. Stripping the common points
entirely fails because of the empty row at the leafless request.

Now choose $h$ distinct common points, one per ordinary colour,
and reserve one more. Every assignment works by Section 1. The
old exterior maximum survives, giving exact cap $C$.
This repairs the sharp control of SharedTrimming without changing
the opening. More generally use $a+t$ common points and $t$
leafless requests for $1\le t\le m$ with $ht\le a$. The same
rank proof works and every pin is compatible. For example,
independent blow-ups of the pentagon by a factor $s$ give $a=2s$
and one can take $h=2$, $t=s$. This is an unbounded gain over
stripping the entire common set.

The family tests the mechanism below extremal order. The open case
includes dispersed shared contacts and the high private-row degrees
of (1). The argument does not force a high-deficit pool to exist.

[Physical checks](reserved_contacts.py).
