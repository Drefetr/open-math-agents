# Deleting guard edges and splitting a guard

Use the [pair test](../Alternating/Pair.md) on one specified sign,
with $K=H-v$, $E=N_K(p)$, $J=K[P]$ and $b=C-1$. Assume **every
star contains $p$**. An independent set is a star if it hits every
independent $C$-set. Write $D=K-p$. Every independent $C$-set of
$D$ meets each shore and $E$, by safe insertion of $v$ for the shore
condition and independent insertion of $p$ for the guard condition.
Also $\alpha(J)\le b$ by safe insertion of $v$.

The following results concern old edge deletions with $J$ fixed.
They apply separately to both signs. The proofs are mathematical
arguments with executable controls.

## 1. Exact minimum when the deleted edges all meet p

Let $\mathcal M$ and $\mathcal B$ consist of the independent sets of
$D$ of sizes $C$ and $b$, respectively. Minimise $|F|$ over
independent sets $S,T$ of $D$, allowing repetition, subject to
$$
\begin{aligned}
 &M\cap S\ne\varnothing,\quad M\cap T\ne\varnothing
                   &&(M\in\mathcal M),\\
 &B\cap(S\cup T)\ne\varnothing &&(B\in\mathcal B),\\
 &F=(S\cup T)\cap E,\qquad M\cap(E\setminus F)\ne\varnothing
                   &&(M\in\mathcal M).
\end{aligned}
$$
An empty feasible family has minimum $+\infty$. This is the exact
minimum number of old edges at $p$ that must be deleted to replace
$v$ by two vertices with arbitrary new neighbourhoods. In particular,
if $|E|=b$, the objective is at least one since $E\in\mathcal B$.

Indeed, deleting the edges from $p$ to $F'\subseteq E$ violates the
old cap exactly when some $M\in\mathcal M$ has $M\cap E\subseteq F'$.
Every new independent set uses $p$, and its other vertices belong
to $D$. Every new star still contains $p$ since a star missing $p$
would already have been a star originally. Thus adjacent replacement
is impossible. The two neighbourhoods are $\{p\}\cup S$ and
$\{p\}\cup T$, with $F\subseteq F'$. Only sets in $D$ can join
either new vertex. The first two lines test precisely the resulting
cap. The third line still holds on shrinking $F'$ to $F$. Conversely
these conditions give a repair deleting just the edges from $p$ to
$F$. This proof also gives the feasibility test for a prescribed
deletion set $F'$ by checking its own cap and requiring $F\subseteq F'$.

**A row bound.** For $w$ on shore $U$, write $V$ for the other shore
and $A_w=N_K(w)\cap P$. Suppose $A_w$ has no edges to $V$ in $K$.
This holds whenever all contacts of the link with $P$ are bare,
since $w$ is adjacent to all of $V$ in the host. Use
$$
             S=U,\qquad T=V\cup A_w,\qquad F=E\cap A_w .
$$
These sets are independent by triangle-freeness and the compatibility
assumption. A missed independent $b$-set would lie in $P$ and miss
$A_w$. It could take $w$ and then $v$ safely, impossible. Thus only
the final cap test remains. Its failure requires a missing cross pair
through the other member of $U$, with all nonempty guard contacts
confined to $F$. Indeed the offending $M$ contains a neighbour of
$w$ in $F$ and meets both shores. In particular a singleton $F$
gives a one-edge repair unless that one deletion already breaks the
old cap. This sufficient construction does not require that every
star contain $p$.

## 2. What happens after the guard substitution

Use the [guard substitution](../Blockage/Lift.md) at $g\in E$ with
$|E|=b$. The independent copies $X$ of $g$ have size $m\ge2$.
The attached parts have positive caps $d_j$ summing to $m-1$.
Use the hypotheses there, including blockage of each retained part
at $d_j$ and full-coverage inequality (1). Each $x\in X$ meets at
most one vertex in each part. Put $C'=C+m-1$, $b'=C'-1$.
The old cap and the condition that every star contains $p$ transfer
at $C'$ by the projection argument there.

**Cap transfer.** For any one allowed edge deletion after substitution,
map its endpoint in $X$, if present, back to $g$. The edited old graph
overflows its cap after substitution exactly when the corresponding
edit overflowed before substitution.

To project an independent set, drop the parts and replace a nonempty
selection $Y\subseteq X$ by $g$. This preserves independence in the
correspondingly edited graph. If $k=|Y|>0$, fully covered parts of
total rank at least $k-1$ supply no vertices. The loss on projection
is at most $(k-1)+(m-1)-(k-1)=m-1$. For $k=0$ the same bound holds.
Conversely an overflowing old independent set avoiding $g$ can take
a maximum of each part. When using $g$, replace it by the copy on
the deleted edge, or any copy when the edit is elsewhere, and take
a maximum of each part avoiding that copy's contact. Such maxima
exist by blockage, applied to an empty set or singleton.

**Every cap-preserving deletion $px$ gives a repair**, provided $g$
misses an entire shore $U$. This is automatic for a guard with all
contacts bare. The implication needs only the following rank
conditions on the substitution. Write $L$ for the induced graph of
the attached parts together, and $Q$ for the induced graph on
$V(L)\cup X$. Assume $X$ consists of $m$ independent copies with the old
external contacts of $g$, that $L$ has no outside contacts except
into $X$, that $Q$ is triangle-free and that
$$
             \alpha(Q)=m,\qquad \alpha(L)=m-1 .
$$
These hold for the substitution above by full coverage and the
individual ranks. Assume the input and edited side have cap $C'$.
Write $U'=W\setminus U$ and $Z=N_Q(x)\subseteq V(L)$. When $Z\ne\varnothing$
choose $y\in Z$. Use two nonadjacent vertices with neighbourhoods
$$
     \{p,x\}\cup U\cup N_L(y),\qquad
     \{p\}\cup U'\cup Z .
$$
Both are independent after deleting $px$, since $Z$ is independent
and $x$ misses $N_L(y)$. For $Z=\varnothing$ choose any $y$ in $L$
and replace $Z$ in the second neighbourhood by $\{y\}$.

Every independent $C'$-set missing $p$ projects to an independent
$C$-set of the original $D$ and meets both shores. Indeed the two
rank bounds limit the projection loss to $m-1$, according as the set
uses a copy or avoids all copies. A missed $b'$-set would avoid $p$
and the link, so its projection lies in $P$ and has size at most $b$.
It must lose exactly $m-1$ vertices. If using a copy, its part in
$Q$ must be a maximum of $Q$, hence hits $\{x\}\cup N_Q(x)$ by
maximality. Otherwise its part in $L$ must hit $\{y\}\cup N_L(y)$
for the same reason. The proposed union contains both closed
neighbourhoods, proving the repair. This argument allows arbitrary
interactions inside $L$ subject to the rank and triangle conditions.

In particular, splitting a guard whose original $pg$ deletion
preserves the cap forces a one-edge repair at every replacement copy.
Trying to strengthen the obstruction by splitting all guards must
therefore deal with **every** original $pg$ being critical on both
signs, meaning that deleting it increases the independence number.
This necessity concerns the split family.

## 3. Protecting link contacts

For the simplest substitution take two copies $x,y$ and one edge
$ab$ as the attached part, with $xa,yb$ the two contacts. Deleting
a single inherited edge $wx$, $w\in W$, still forces every star to
contain $p$, regardless of what deleting $wg$ would do in the base.

Indeed, any independent set avoiding $p$ that has just become
independent contains $w,x$, so it misses $a$ and cannot contain $y$.
Its old part, dropping the copies and the edge part, is independent
in the unedited $K$ and misses $p$. Take an old independent $C$-set
disjoint from this part. If it avoids $g$, append $a$. If it contains
$g$, replace $g$ by $y,a$. Both outputs avoid the proposed star and
have size $C+1$. Previously independent candidates were already
excluded by the unedited lift. Symmetry gives the same result for
$wy$. The enlarged guard set is independent of size $b'$ and is
missed by every star through $p$, precluding nonadjacent repair too.

For an edit away from the split guard, the usual proof that every
star contains $p$ transfers whenever it held after that edit in the
base. An independent candidate avoiding $p$ projects to such a
candidate. Lift a disjoint maximum by replacing $g$ by all copies
when present, or by adjoining disjoint maxima in the parts otherwise.

Consequently the following is a **sufficient reduction** to a smaller
list of obstructions. Assume the base has $|E|=b$ and all guards have
bare contacts. On each sign suppose that

* all stars contain $p$ and every $pg$ deletion overflows,
* for edits on a retained link edge or between the link and
  $P\setminus E$, either overflow occurs or every star still contains
  $p$.

Then splitting each original guard once by the two-copy construction
blocks every single boundary edge deletion on both signs. No test on
a base link-to-guard deletion is needed. The proof follows by
iterating cap transfer, the preceding protection argument and the
unchanged-edit projection. These hypotheses are a conditional
criterion. The example below fails the condition on $pg$.

## 4. Controls

Run `python3 -B RamseyRelative/Rewire/structure.py` from the repository
root. The [script](structure.py) uses the [22-vertex host](../Blockage/Search.md)
and compares §1 with direct enumeration of stars and pairs after each
of the 64 possible subsets of edges at $p$ is deleted. The empty
deletion is included in both counts.

| Sign | Cap preserved | Repairable | Minimum cost | Critical guards | Usable single rows |
| --- | ---: | ---: | ---: | --- | --- |
| Red | 24 | 23 | 1 | 14 | 1, 2, 3 |
| Blue | 13 | 12 | 1 | 15, 16 | 0, 3 |

Split each guard separately by the two-copy construction, giving six
25-vertex hosts at cap eight. For the twelve possible copy edges at
$p$ on each sign the script checks the edited cap and both new
neighbourhoods directly. There are ten repairs and two overflows on
red, eight repairs and four overflows on blue. For the eight inherited
link-to-copy edges on each sign it verifies that every independent
candidate avoiding $p$ misses an unedited maximum. These finite checks
do not decide the general one-deletion question.
