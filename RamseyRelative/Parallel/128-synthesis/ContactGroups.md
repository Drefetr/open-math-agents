# One sequence of contact groups for all request sizes

A support deletion can be combined with two simultaneous payments.
Copies are paid when their labels occur. Groups of contacts are paid
when none of their specified obstructions occurs. Use the first
payment to change which selections are tight, then choose the second
greedily **on those tight selections**.

At maximum order this gives a short sequence. Every prefix supplies
actual witnesses for all smaller requests still available, with an
exact accounting of their deficit. A witness at an early step must
also meet every later group. The bound on the length uses the Ramsey
order function, with no assumption on its jumps.

## 1. Two payments in one graph

Let $G$ be four-clique-free of safe rank $C$. Delete $Z$, put
$k=|Z|$ and $H=G-Z$. All safety tests now exclude bare edges
and triangles **in $H$**. In particular losing the last tip counts,
as in [SupportExpansion](SupportExpansion.md). Fix arbitrary
nonnegative integral bonuses $b_x$ of total $p$, subject to
$$
              d(S)=C-|S|-b(S)\ge0
              \qquad(S\text{ safe in }H).
$$
The zero vector always works. Put $h=\min_S d(S)$.

Choose a safe contact set $R$ in $H$. Its tests are singleton
isolates of $H[R]$ and pairs that are edges of $H[R]$. A selection
hits a test if it contains the whole singleton or pair. A group
is a nonempty list of tests. Its support consists of their endpoints.
A selection misses a group if it hits none of its tests. Allow
overlap inside a group. Require disjoint supports between groups.

Suppose $r$ groups satisfy
$$
        h+\#\{\text{groups missed by }S\}\le d(S)
                       \quad\text{for every safe }S.               \tag{1}
$$
Write $u$ for the minimum $d(S)$ over selections missing all tests
of $R$, so $u\ge h+r$. For $M(j)$ the largest triangle-free order
at independence number at most $j$, $M(0)=0$, one can attain
cap at most $C$ and order
$$
       |G|-k+p+M(h+r)-r+u-h-r.                                    \tag{2}
$$

**Proof.** Give $x$ a class of $1+b_x$ independent twins, with
complete adjacency over surviving edges. Safe selections project
to safe selections and lift to full classes. Use the
[reserved labels construction](ReturnSlots.md#2-a-recovery-theorem)
on a triangle-free extremizer of order $M(h+r)$, reserving $r$
independent labels and installing the other vertices as sites.
There are enough independent labels since otherwise an isolate
could be added. Each site sees the **whole classes** of every
support whose label it neighbours. Add $u-h-r$ further independent
sites seeing all classes of $R$ and no other sites.

Each row projects into $R$, so it has no triangle and gives no
bare old edge a tip. Adjacent sites have disjoint rows by the
triangle-free template and disjoint supports. Thus the output
has no four-clique and site edges are bare. A selected site forces
the projected old selection to miss every group it sees. A singleton
contact remains bare even in the union of rows, and both ends of a
pair would form a triangle with the site. This explains the use of
isolates of the **whole** $R$.

If an extra full-row site occurs, the projected selection pays at
least $u$, and there are at most $u$ selected sites. Otherwise
the selected template sites can be extended by all unseen labels,
so their number is at most $h$ plus the number of seen labels.
Now use (1). This proves (2) even if a group contains a copied point.

## 2. Greedy saturation and private witnesses

Begin with no groups. After $i$ groups call $S$ tight when
$$
              d(S)=h+\#\{\text{first }i\text{ groups missed}\}.
                                                                    \tag{3}
$$
Choose a smallest support outside the used endpoints carrying tests
that collectively hit every tight selection. Within that support
take an inclusion-minimal such list as the next group. Stop if
there is no such support. This is an existence argument and needs
no efficient search assumption.

The step preserves (1) exactly by integrality. The tight selections
are nested **increasingly** since every old tight selection hits the
new group. Thus the successive support sizes $a_1,\ldots,a_r$ are
nondecreasing. Take $a_{r+1}=\infty$. Three conclusions hold in
this single sequence.

* After $i$ steps, **any** request of tests on fewer than $a_{i+1}$
  unused endpoints is missed by some tight selection. It hits every
  later group. At termination even the full remaining request works.
* Every test of group $j$ has a private witness tight at step $j-1$
  hitting just that test in its group and hitting every later group.
  This follows by minimality of the list. The witnesses can vary.
* Every tight selection is maximal subject to the exact payment
  rule in the following sense. Inserting $x$ safely must turn at
  least $1+b_x$ missed groups into hits, by (1). Thus outside the
  prefix support no point can be added safely, and even on that
  support a positive-bonus point cannot be added.

In particular, take the union of the following requests within
the unused tests. Ask to avoid specified singleton isolates.
For any number of centres $x$ outside the prefix support ask also
for all their blockers, meaning the singleton bare neighbours of
$x$ in $H$ and the opposite pairs of all triangles through $x$.
This application requires each requested test to be available.
If the combined endpoint count is below the next size then **one**
selection avoids the specified points and contains all the centres.
Indeed any absent centre could be inserted. The equality (3) gives
its exact original size after subtracting $b(S)$ as well.

## 3. What Ramsey order forces

Now suppose $|G|=L(C)$, maximum order at cap at most $C$.
At a least failure $L(C)>M(C)$, with no need to assume unit excess.
By (2),
$$
        M(h+r)-2(h+r)+u+h\le k-p.                                 \tag{4}
$$
In particular $M(h+r)-(h+r)\le k-p$.
Let $f(t)=\max\{j:M(j)-j\le t\}$. The elementary inequality
$M(j+1)\ge M(j)+2$ makes this finite. As in
[PoolOrder §2](PoolOrder.md#2-ramsey-recovery-from-omitted-mass),
$f(t)=O(\sqrt{t\log(2+t)})$ by classical Ramsey growth.
Every witness supplied above has weighted deficit at most $f(k-p)$.

For every positive size $q$ use the prefix ending with the last
$a_j\le q$ (possibly empty), and let $E_q$ be its support.
These exceptional sets are nested. **Every request on at most
$q$ endpoints outside $E_q$** has a witness of (3), and
$$
 |E_q|\le q r,\qquad
 \sum_{j\ge0}\frac{|E_{2^j}|}{2^j}\le 2r\le 2(f(k-p)-h).             \tag{5}
$$
Indeed each support of size $a$ first contributes at the least
power of two at least $a$ and then contributes a geometric tail.
In any $m$ chosen dyadic scales some scale therefore costs at
most $2qr/m$ endpoints. More sharply, if at each scale a set
of at least $e_q$ exceptional endpoints is necessary even allowing
**all** safe witnesses with $d(S)\le f(k-p)$, then
$\sum_q e_q/q\le 2r$ over powers of two. A lower bound on this
sum in excess of the right side forces recovery. Separate
optimizations at each scale would lose this restriction.

There is also an exact endpoint. We have $r=0$ whenever
$k-p<M(h+1)-1$ by (2). In that case one minimum-deficit
selection misses **all** tests of $R$.

The substantive extra constraint over simply deleting a request
is that the witnesses obey the same equality with the same groups,
and no additional deletion is charged. For an independent $R$
the requests are ordinary avoidance. For a marked row one can
ask to avoid completing edges. A vertex isolated only after
restricting to a smaller row cannot automatically be used as a
singleton. Nothing here forces the required lower bound on
exceptional sets in a first failure.

## 4. Pricing shared deletions for simultaneous centres

There is a numerical lower bound suitable for (5). It uses only
deficits through prescribed sets and the original locations of the
contacts. Write $w_x=1+b_x$. For independent $X$ outside $R$ let
$a(X)$ be the minimum $d(S)$ over safe sets containing $X$.
Require all blockers at its centres to be tests of $R$ and put
$B_X=N_H(X)\subseteq R$. For $|B_X|\le q$ and prefix length $i$
at $q$ we have
$$
 a(X)>h+i\quad\Longrightarrow\quad
 \boxed{w(E_q\cap B_X)\ge a(X)-h-i+\min_{x\in X}w_x.}              \tag{6}
$$

Indeed make one request for every blocker of every centre lying
wholly outside $E_q$ (the location restriction is on the blocker).
Let $S$ be its tight witness. All selected blockers meet
$E_q\cap B_X$. Delete a minimum-weight cover $P$ of them within
$S\cap E_q\cap B_X$ and insert $X-S$ together. This works because
$X$ is independent. In particular
$$
           a(X)\le d(S)+w(P)-w(X-S).
$$
If $a(X)>h+i$ then $X-S$ is nonempty, giving (6). The deletion
covers the union of all the actual blockers once. Also any prefix
group hit by $S$ and missed after this exchange consumes one unit
of the difference $w(P)-w(X-S)$ by (1) and tightness. The same
$E_q$ works for all such requests, though the actual cover and
witness may depend on the request.

For example with no bonuses put $f=f(k)$. For each dyadic $q$
choose any family of these requests with $a(X)>f$, $|B_X|\le q$,
and nonnegative coefficients $\lambda_{q,X}$ summing to at most
one at each contact in the sets $B_X$ at that scale. Then
$$
 \sum_{q}\frac1q\sum_X\lambda_{q,X}(a(X)-f+1)
                 \le 2(f-h).                                      \tag{7}
$$
This follows by summing (6) and (5). The coefficients at different
scales can use the same contact at full capacity. With bonuses the
same argument uses $f(k-p)$ and contact capacity $1/w_v$ at $v$
in the coefficient constraint, with the minimum weight in (6).

For a singleton centre its full neighbourhood is a valid $R$.
To combine many centres in (7) one needs **one** valid $R$ for the
entire family. Arbitrary neighbourhood unions need not be safe,
and a bare neighbour in one row can have an edge to another row.
The comparison remains open.

[Checks](contact_groups.py) test the prefix assertions, lift and
order construction on small graphs. The general arguments are
on paper.
