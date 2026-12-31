# A common core of frequently demanded contacts

[Collision recovery](CollisionRecovery.md) pays for overlaps of neighbourhoods. Here we use only contacts appearing in **actual near-maximum selections**. Even exponentially many different selections can be harmless if their demands are locally sparse. The reduction below extracts one family in which every retained contact occurs exponentially often, every retained demand uses many such contacts, and every assignment to them leaves an expensive family of traces. It applies to arbitrary numbers of rows. No residual rank assumption is used.

## 1. Demands and a choice of representatives

Take a four-clique-free $H$ of intrinsic rank $c$. Safe selections exclude its bare edges and triangles. At the least failing cap $C$ take $H=G-Y$ in one maximum-order graph and put $E=|Y|$ if $c=C$, otherwise $E=M(c)-|H|$, where $M(c)=R(3,c+1)-1$. As in [the accounting argument](CollisionRecovery.md#1-a-common-deletion-inside-the-formula), any construction at cap $c$ gaining more than $E$ vertices over $H$ is impossible.

Choose a triangle-free template with $m>E$ sites, independence number at most $t$, and a proper colouring by $p\ge2$ colours. Give colour $i$ a centre $x_i$ of intrinsic deficit
$$
       c-\max_{S\ni x_i}|S|\ge d\ge t
$$
using safe selections in $H$. Repetitions are allowed. A trace is a safe $S$ with $|S|>c-t$. In $S$ a blocker for $i$ is a bare neighbour singleton or a pair completing a triangle at $x_i$. Every transversal of the blockers has size at least $d-t+2$, since removing it permits insertion of the absent centre. Assign points to incident colours, giving disjoint rows in the corresponding neighbourhoods. Owning any whole blocker excludes $S$ from accompanying that colour's sites.

We may first give all points incident to only one colour to that colour. For each colour ignore traces already blocked this way. Project each remaining blocker onto the shared points by removing private points. The projected sets are nonempty and of size at most two. A transversal still meets the original blockers. Hence a maximal disjoint list has at least $r=\lceil(d-t+2)/2\rceil$ members. If all blockers are singletons we may take $r=d-t+2$. Larger uniform lists can be used whenever available.

For each colour separately cover its remaining traces by clusters with representatives among those traces. A record $A$ consists of the colour, its representative $S_A$, a list of $r$ disjoint projected blockers of $S_A$ with original witnesses, and its cluster. Require that for any trace in the cluster at most $h$ listed **original** blockers fail to lie in that trace. Thus owning $h+1$ listed projected blockers suffices. For example choose a maximal packing of link traces $S\cap N_H(x_i)$ at symmetric difference greater than $h$ and use radius-$h$ balls. Distinct representatives of a colour are then separated on the link itself. Alternatively use individual traces with $h=0$.

## 2. Peeling and simultaneous extension

Choose integers $1\le a\le r$, $0\le h<a$, $D\ge1$. Put $z=2$ in general and $z=1$ for singleton projections. Require
$$
   e(zaD+1)\Pr[\operatorname{Bin}(a,p^{-z})\le h]\le1 .                 \tag{1}
$$
Start with all records and all their shared points. Repeat to stability.

1. Count occurrences only in listed projected blockers of remaining records. Retire every still active point occurring at most $D$ times as random. Also retire every other active point demanded by only one colour as fixed to that colour. Never change the type or value of a retired point.
2. Discard any record with at least $a$ blockers lying wholly among retired points. Save $a$ such blockers as its certificate.

Let $U$ be the unretired points and $\mathcal F$ the remaining records. Every point of $U$ occurs in more than $D$ records of $\mathcal F$ and is demanded by **at least two different colours** there. Every record of $\mathcal F$ has at least $r-a+1$ disjoint blockers **meeting** $U$. A mixed pair can have only one endpoint there.

Assign $U$ arbitrarily to incident colours. A listed blocker of a remaining record is viable if all its points in $U$ were assigned to its colour. Set aside a record as **unresolved** precisely if both hold.

* At most $h$ listed blockers are wholly in $U$ and viable.
* Fewer than $a$ listed blockers are viable in total.

**Extension theorem.** There is a single assignment of all retired points satisfying every discarded record and every remaining record outside the unresolved family. Here satisfaction means owning at least $h+1$ listed blockers.

Indeed, records already paid wholly on $U$ need nothing further. For each other resolved record save $a$ viable blockers, and for discarded records use their saved certificates. Fixed retirements agree with all saved uses because all records still present at their retirement agreed, and no earlier discarded certificate used them. Assign the random retirements independently and uniformly among incident colours. The $a$ successes within one list are independent, each of probability at least $p^{-z}$, including deterministic successes. Each failure event uses at most $za$ random variables. A randomly retired point can occur in the saved lists of at most $D$ records **over the entire execution**. At retirement at most $D$ such records remained, and earlier discarded certificates used only previously retired points. Thus each event shares variables with at most $zaD$ other events. The symmetric local lemma gives simultaneous success by (1). For completeness with $L=zaD$, set $u=1/(L+1)$. The probability bound is at most $u(1-u)^L$. Induction on the size of a conditioning list of avoided events bounds conditional failure by $u$, since removing the at most $L$ dependent avoidances from the denominator costs at most $(1-u)^{-L}$ and the remaining events use disjoint variables from the event in question. Multiplying successive avoidance probabilities proves positivity.

In particular this extension does not require every retained pair to be internal to the core. A mixed pair is available for the random completion exactly when its fixed endpoint has the right colour.

## 3. What the same core must support

For an assignment on $U$ let $\mathcal T$ be the union of the actual trace clusters of unresolved records. Then
$$
                  \boxed{\quad \tau(\mathcal T)\ge m-E.\quad}          \tag{2}
$$
Here a transversal is an ordinary set of old vertices meeting each trace. Indeed extend the assignment, attach the sites to their colour rows, then delete a transversal. Adjacent sites have disjoint rows, so template edges remain bare. No four-clique appears and every original bare edge stays bare if retained. A selection exceeding $c$ must have old part a trace in $H$ and use at least one site. For its colour it avoids every owned blocker, so it belongs to an unresolved cluster. It cannot survive the payment. This is the [trace payment argument](TracePayments.md) with a common completion chosen **after** fixing $U$. It works even if the payment removes centres. Thus a payment below $m-E$ yields a genuine gain.

Consequences for **every** assignment of the same $U$ include the following.

* The unresolved family is nonempty. Every unresolved record has at least $r-a+1$ disjoint listed blockers with a wrongly assigned point in $U$.
* After excluding any $Z$ with $|Z|<m-E$, there is an unresolved record with a trace avoiding $Z$. At least $r-a+1-h$ of those wrong points occur together in this trace outside $Z$. Each point occurs in more than $D$ retained records, hence for separated representatives in more than $D/p$ separated representatives of some one colour. The frequent colour can depend on the point. At each such point a second colour also demands it in the retained family, though that second colour need not be frequent.
* Any set meeting at least $h+1$ distinct listed blockers of every unresolved representative is a transversal in (2), by the cluster guarantee. If $r-a+1>h$, taking all but $r-a-h$ points of $U$ suffices. Thus $|U|\ge m-E+r-a-h$. One may first exclude an arbitrary prescribed set of fewer than $m-E$ points and repeat the entire peeling on traces avoiding it with the remaining payment budget.

For example suppose $d\ge\epsilon E$ and $d$ grows. Put $t=\lfloor d/2\rfloor$. For any fixed $A>0$ use a fixed number $p=p(\epsilon,A)$ of colours and a template of order $m>E+Ad$. Such templates exist by blowing up a fixed triangle-free Ramsey graph with sufficiently large order-to-independence ratio by $\lfloor t/\alpha\rfloor$ per vertex, using [classical Ramsey growth](https://arxiv.org/abs/1302.6279). Repeat one eligible centre if needed. Take $a=\lceil r/2\rceil$, $h=\lfloor a/(2p^z)\rfloor$ and $D=\lfloor\exp(a/(16p^z))\rfloor$. The binomial lower tail is at most $\exp(-a/(8p^z))$ by the exponential moment bound, so (1) holds for large $d$.

Hence for every assignment and every further payment of at most $Ad$ points, **one surviving trace contains linearly many wrongly assigned contacts, each itself used by exponentially many separated representatives in the same retained family**. This strengthens a count of separated selections anywhere in the link. The selected trace itself need not be a representative. For arbitrary mixed links the result does not claim that the retained contacts by themselves form entire triangle blockers.

## 4. Why a global count alone can be misleading

There is a control with arbitrarily many separated demands, no retained core, and an actual gain. Use one centre adjacent to $N=gr$ leaves partitioned into $g\ge2$ disjoint groups $B$ of size $r$. For each group add $N-r$ independent selectors adjacent to the leaves outside $B$, with a private three-edge path between each pair of selectors from different groups. Write $q$ for the number of paths. As in [the selector proof](RowHomomorphisms.md#3-realizing-an-arbitrary-target-at-every-depth-through-b), the triangle-free host has rank $c=N+q$ and the centre has deficit $r-1$. All selectors of one group, its leaves and one interior point per path give a maximum.

Take $p=2$, both colours requesting the centre, $t=\lfloor r/8\rfloor$, $h=t-1$, $a=r$ and template $K_{t,t}$. Every trace contains all but at most $h$ leaves of some one group. Indeed the centre is absent, and dropping selectors while two groups occur lets one recover path interiors without losing size or changing the leaves. With one group the assertion follows by counting, and with none at most $h$ leaves in total are missing. Thus the displayed maxima supply $g$ representatives per colour, with pairwise link differences $2r$ within each colour. Use their $r$ singleton blockers. Each point appears in just two records, so $D=2$ empties the core, and (1) holds for large $r$. Directly, give each colour at least $t$ leaves in each group. The output gains $2t$ sites at unchanged rank. An input with just $t$ independent sites on all leaves breaks even by replacing those sites alone and gains $t$ by the split. Taking $g$ arbitrarily large defeats a union bound on the raw number of these records at fixed $r$. The control is far below Ramsey order.

[Checks](trace_core.py) cover the peeling history, mixed pairs, the completion test and the compressed control. What remains open is whether maximum-order graphs force a profitable choice of centres or an assignment violating (2). The theorem uses only guaranteed blockers, so a surviving core is a necessary condition and can overstate the difficulty of actual site recovery.
