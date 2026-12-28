# A two-colour floor and the forced traces of a missing pair

Use the [alternating root](../Alternating/Split.md) with an ambient
K₄-free host of safe cap $C=b+1$. Both signed sides on $F$ are
specified. For this note a failure means that neither admits a
repair with its induced exterior $P$ unchanged, allowing arbitrary
boundary contacts. All degree counts below are within $F$, with
bare and marked edges defined in the ambient host.

## 1. Each colour occurs at least twice at every link vertex

At $w$ label the two opposite-shore vertices $c,d$ with $wc$ blue
and $wd$ red. Take $J$ red on the exterior. Let $X,Y,B$ be the
red, blue and bare contacts of $w$ in $P$, respectively. Edges
inside $U=X\cup Y\cup B$ are marked via $w$, so $B$ is isolated
there, and $G[U]$ is triangle-free.

**Theorem.** In a failure, $|X|,|Y|\ge2$. In particular either
chosen side's row at $w$ has size at most $b-4$.

**Proof.** A missing pair with no common contact on its missing
sign already gives the joined-pair repair. Thus there is a shared
red centre at $wc$ and a shared blue centre at $wd$. Suppose $Y$
consists just of $y$. Then $dy$ is blue. By
[Split §3](../Alternating/Split.md#3-where-the-two-signs-must-differ),
a failure of trimming all the shared contacts at $w$ on red
requires some red shared centre $x$ on $wc$ and a blue edge $xy$.
Indeed a missed top or eligible near trace must have a host
triangle at $w$, its exterior edge blue. One contact is in the
trimmed common part, and its partner cannot see $c$ by K₄-freeness.
This partner must be $y$.

Now work on the **blue** side, with $wd$ missing. Use the two
rows
$$
           T=B\cup(N_J(y)\cap U),\qquad T\cup\{x\}.
$$
Both are independent in the host. Every nonbare point in them
sees both $w,y$, so two such points cannot be adjacent and none
can see $d$. A bare point cannot see $d$ either, by the triangle
it would make at $w$. The rows differ because $xy$ is blue.
They include all bare contacts and meet every red edge in $G[U]$,
since every such edge touches $y$ by red triangle-freeness.
Thus each passes the blue top test and the near test with the
unchanged shore mate. The [two-choice repair](../Shared/Opposite.md#1-two-choices-against-one-opposite-row)
applies with $d$ as the avoided opposite row. This contradiction
proves the assertion for $Y$, and exchanging colours proves it for $X$.

Every ambient neighbourhood is safe, since its edges all lie in
triangles and it contains no triangle. Hence
$3+|X|+|Y|+|B|\le C$ counting $v,c,d$.
Dropping either marked colour from the exterior leaves at most
$C-5=b-4$ contacts. This bound does not require singleton
intersections or an outside transversal.

## 2. Four marked exterior contacts are impossible

If $|X|=|Y|=2$ in a failure then all the following hold.

* In $G[X\cup Y]$ the edges form a four-cycle with bipartition
  $X,Y$. The two edge colours alternate.
* The common exterior contacts of $w,c$ in the host are exactly
  $X$. One sees $c$ in red and the other in blue.
* The common exterior contacts of $w,d$ are exactly $Y$. One
  sees $d$ in blue and the other in red.

We first verify this necessary shape from the two-choice test,
then exclude it by the private-top pivot.

**Finite proof.** The exhaustive check is [middle.py](middle.py).
Fix the two red and two blue labels. A pair inside one colour may
be absent or have the opposite colour, and a mixed pair has three
possibilities. Of the $2^2 3^4=324$ assignments, 148 have
triangle-free underlying graph. For each, list every subset $S$
of the four labels that avoids red edges and covers blue edges.
Then $B\cup S$ is a valid red row for the two tests with its
unchanged companion. The blue list consists of the complements
of the same subsets with $B$ included.

For $c$, enumerate disjoint red and blue contacts among the
four labels. Their union must be host-independent, the red ones
must include a point of $X$, and the blue ones are contained in
$X$ because $wc$ is blue. Use the reversed conditions at $d$.
A red candidate missing both opposite red rows suffices, as do
two missing just the red row of $c$. Apply the same rejections
on blue with $d$ in place of $c$. These are exactly the sufficient
implications of Opposite §1. The eight surviving labelled records
all have the stated shape. This is an overapproximation. No
realisability of a surviving record is used.

**The pivot excludes the shape.** Write $X=\{x_0,x_1\}$ with
$cx_0$ red and $cx_1$ blue. Write $Y=\{y_0,y_1\}$ with
$dy_0$ blue and $dy_1$ red. On red, change the exterior row
at $w$ from $B\cup X$ to $T=B\cup Y$. This is independent in
red and covers all blue edges of $G[U]$, so it is a top transversal
and jointly hits all near sets with the unchanged row $R'$ at
the shore mate of $w$. Let $L$ be the original red row of $c$.
It is a top transversal disjoint from $T$ by the shape and from
$R'$ by the retained red matching. In particular $x_0\in L$.

Apply the [private-top pivot](Pivot.md#1-the-private-top-lemma)
to the anchors $T,R'$ and outside transversal $L$, with pivot
$q=x_0$. Take for support the red row of $d$ with $y_1$ removed.
It avoids $T$ because $y_1$ was the sole common red-row point
there, and avoids $q$ since $d$ does not see $x_0$ at all.
If this support misses a private top through $x_0$, that top
must contain $y_1$ since the whole row of $d$ hits every top.
Thus in a failure $x_0y_1$ must be **blue**.

Exchanging the colours and swapping $c,d$ gives that $y_0x_1$
must be **red**. These are opposite edges of the alternating
four-cycle, so have the same colour. This is a contradiction.

Hence each link vertex must have **at least five marked exterior
contacts**, including two of each colour. This gives at least 20
marked incidences between $W$ and $P$, with no singleton-intersection
assumption. Including the root and the two link edges gives at
least eight incident marked edges in $F$ at each link vertex.

## 3. The exterior cost of a missing pair

On the red side write $A,A',D,D'$ for the rows of $a,a',c,c'$
with $ac,a'c'$ missing, and $E$ for the row of $p$. Let $Q$ be
any independent $(b-1)$-set in $J$ missing $A\cup D$. Define
$$
 Z=P-(A\cup A'),\quad U=A'-A,\quad S=Q\cap Z .
$$
Then
$$
 Q=S\cup (U-N_J(S)),\qquad
 |S|-|N_J(S)\cap U|=b-1-|U|\ge3.
$$
Indeed $Q$ decomposes into its parts in $Z$ and $U$. Every
available point of $U$ has to occur, since otherwise it extends
$Q$ to a top still avoiding $A$. The lower bound follows from
§1. More precisely the right side is at least
$1+|Y_{a'}|+|A\cap A'|$, where $Y_{a'}$ counts the blue marked
exterior contacts at $a'$. A slack of $C-\deg_{G[F]}(a')$
can be added as well.

The formula is an exact generation rule. For independent
$S\subseteq Z-D$ the cardinality equality suffices, since $U$
misses $D$ by the retained edge $a'c$. For any independent
$S\subseteq Z$, the left side is at most $b-1-|U|$, by the
top test at $A$. Within any fixed independent subset of $Z-D$,
the maximizers reaching that bound are closed under union and
intersection. Indeed the left side is supermodular by submodularity
of neighbourhood size. Thus all attaining traces there have a
common intersection of at least three points **in $Z$**.

Interchange the shores to obtain a second decomposition of the
same $Q$ outside $D\cup D'$. In particular $Q$ has at least
three points outside each shore individually. This does not
assert three outside their union. If $Q$ contains just one
point of $A'\cup D'$, deleting it leaves a $(b-2)$-set outside
all four rows, so the [opposite-centre condition](../Shared/Completion.md#3-one-outside-transversal-and-the-path)
applies, requiring both retained-edge centres if the remainder
also misses $E$.

## 4. A unique row can defeat the path test

For an abstract example with $b=4$, on $0,\dots,7$ take edges
$$
       01,04,05,12,16,25,36,37,46,47,56,57 .
$$
Use $A=D=\{0,3\}$ and $A'=D'=\{2,4\}$. Both shores pass
the top and joint near tests and the retained matching has disjoint
rows. There is just one independent top transversal outside
$A\cup A'$, namely $L=\{1,7\}$. The troublesome near traces for
the [path test](../Shared/Completion.md#3-one-outside-transversal-and-the-path)
are $145,267,135,067$ in digit notation. They all meet $E=L$.

An independent middle row outside $L$ must take 5 or both 3 and
4, and take 6 or both 0 and 2. All four combinations contain
edges. Thus the path test can fail with a unique exterior
transversal and an independent $E$ covering all the required
traces. This example only concerns abstract data. For instance,
vertex 0 would see three exterior vertices and both $a,c$ at
cap five, leaving no further degree to supply a new contact.
But the top $0267$ meets $A$ in the shared centre 0 alone, so
a blue edge from 0 to a member of this top would be required by
[Split §3](../Alternating/Split.md#3-where-the-two-signs-must-differ).
This excludes host realisability. The obstruction only concerns
this path on abstract trace data.

Run `python3 -B RamseyRelative/Private/middle.py` with Python
3.10 or later from the repository root. The checks use only
the standard library.
