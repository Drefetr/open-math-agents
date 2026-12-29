# Two old changes are necessary on a genuine three-step walk

**One change can fail on both signs.** For any integers $d\ge1$ and $0\le g<d$ there is a finite K₄-free noncolourable host of safe cap $C$ with the following properties.

* Every adaptive route deletes the same $d$ vertices $D$ and stops. Every deletion set of size at most $d$ making the marked graph colourable equals $D$.
* Fix **any** good signing on $F=V(G)-D$ and either side $H$. With at most one changed unordered pair inside $F$, the maximum number of new vertices in a triangle-free extension at independence cap $C$ is exactly $g$. The gain $g$ needs no edits. The upper bound allows arbitrary new rows and internal edges.
* Two old **marked-edge erasures** suffice to gain $d$ vertices, even retaining the exhibited $g$-vertex extension as part of the construction.

Take $d=3,g=2$. The pair uses the same rows on both signs. No re-selection of the pair, sign or signing allows one edit to pay the third vertex. The repair with two erasures need not itself come from a signing. The result covers the adaptive rule and all routes stopping in $d$ steps. We make no claim about longer walks choosing arbitrary live vertices.

The idea is to use the [previous construction](README.md) **at gain zero twice**. An edit inside either copy leaves an intact obstruction in the other. An edit outside both copies requires a separate argument. In particular a single deletion can let a row use three class vertices instead of two.

## 1. What one copy supplies

Use [README §§2–4](README.md#2-a-one-sided-obstruction-from-five-cycles) at debt $d$ and gain zero, including the senders, seed copies and score adjustments. Denote the roots by $D$, the other vertices by $X$, the terminal order by $b$ and the safe cap by $k$. We have $b\ge k+2$ since in the notation there $b-k=2(105d)-45d+|Z|+m$. The roots are pairwise nonadjacent.

1. The safe cap on $X\cup D$ is $k$. On $X$ both sides of every good terminal signing are blocked at $k$. Thus every independent set misses an independent $k$-set on the same sign.
2. For every $x\in X$ there is a **host-independent** $k$-set $T(x)$ containing $x$. There is also a default such set $T^*$ all of whose vertices lie in no host triangle.
3. On either side one can erase one rung and give $d$ mutually nonadjacent new vertices rows in $X$ so that for every selection of $r$ of them at most $k-r$ old vertices can accompany them. This includes $r=0$.

Here (2) needs a little more than blockage. In the inner notation of the README, cover $U_i$ by $U_i\cup T_i^*$ and $y\in Y_i$ by $U_i\cup T_i(y)$. Cover a private target $z_t$ by
$$
           (U_0-\{u_{0,t}\})\cup\{z_t\}\cup B_{1,t}.
$$
The target misses $B_{1,t}$ even in the host and only its own class contact had to be removed. Take $U_0\cup T_0^*$ as default. Inner class vertices and points of classes $2,4,6$ of the seven-cycle blocks are outside every triangle. Fact (3) is precisely the direct count in the one-erasure proof there.

## 2. The host and the route

Take two equal copies indexed by $i=0,1$, with old sets $X_i$, and identify **only corresponding roots**. The reference edges and sender interiors stay separate. There are no edges between $X_0$ and $X_1$. Write $T_i(x),T_i^*$ for the sets in §1(2) on $X_i$. The letters for classes and labels below refer to the outer construction.

Start $Z$ with $b$ disjoint auxiliary edges. Enumerate $X_i$ as $x_{i,1},\ldots,x_{i,b}$. Give every $z_t\in Z$ a different private label $t$, and include $g$ more labels called free. Write $m=|Z|+g$. Make two independent classes
$$
                  U_i=\{u_{i,t}:t\text{ a label}\}.
$$
Join $u_{0,t}$ to $u_{1,s}$ exactly when $t\ne s$. Join each private $u_{i,t}$ to $z_t$. The remaining neighbours of $u_{i,t}$ form $B_{i,t}\subset X_{1-i}$ given by
$$
 B_{i,t}=
 \begin{cases}
 T_{1-i}(x_{1-i,s}) & \text{if }z_t\text{ is an end of auxiliary edge }s,\\
 T_{1-i}^* & \text{otherwise}.
 \end{cases}
$$
Thus all free labels on the same side use **the same set**. There are no $Z$–$X_i$ edges. Each $x\in X_i$ has at least two distinct neighbours in $U_{1-i}$.

Let $h$ count the vertices so far. For each root add $10h$ vertices to $Z$, each seeing just that root before the class incidences. Include their private labels and corresponding class vertices by the same rules, updating $m$. All outer edges are bare. The prescribed sets are independent in the host, the target has no neighbour there, and adjacent opposite-class points share neither a target nor a prescribed point. No root sees a class vertex. There are no mixed triangles between the copies since the roots are independent and there are no edges across copies. The graph is K₄-free and retains the inner markings.

**Cap.** Set $C=m+k$ and $N=2b+|Z|+2m$. For a safe set $S$ meeting only $U_i$ among the two classes let $f_i$ count the free labels absent from $S\cap U_i$. Then
$$
 |S\cap U_i|+|S\cap Z|+|S\cap X_{1-i}|+f_i\le m.                \tag{1}
$$
Each selected target costs its own missing label. Each selected $x_{1-i,s}$ removes both labels of auxiliary edge $s$ and at least one is still uncharged since its ends are adjacent by a bare edge. All charges are distinct. The part in $X_i\cup D$ contributes at most $k$. When both classes or neither occur use
$$
                   2+(|Z|-b)+2k+g\le C.                       \tag{2}
$$
Indeed at most two class vertices occur, the auxiliary edges save $b$ and the sum of the two inner bounds even counts selected roots twice. The $g$ is spare room. The host-independent $U_i\cup T_i^*$ attains the cap. Inequality (1) also applies directly to independent sets after edits retaining the outer edges, since those edges alone prove it.

**Liveness.** Each root surviving a prefix of root deletions is live. Minimise inside one of its intact seed copies to get an edge-minimal noncolourable marked witness. The witness must use the root. Already in one inner construction, $d+1$ otherwise disjoint seeds per root force every deletion set of size at most $d$ giving colourability to contain all roots. Deleting $D$ works by combining the two inner signings. They may flip independently, and only properties valid for both signs of each copy are used.

For the [adaptive rule](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) let $M$ be marked degree into the live set and $B$ bare degree into the remainder. The immediate-payment trial maximises $2M+4B$ and the adaptive trial maximises $3M+2B$, as in [README §3](README.md#live-selection-and-stopping). Root bare degrees are at least $10h$. Every other live vertex has $M,B\le h$. The added class points of the last enlargement contact only the opposite class, their own target and a default set, all outside triangles. No new vertex can be live or increase the degree of a live nonroot. Thus until the last root the first trial fails to stop and the adaptive step deletes a root. On the last root the first trial succeeds. The same unrestricted [witness floors](../../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean) of order 20 and excess 16 apply.

## 3. Every row under every single edit

Fix any signing and side. Let $K$ be the graph on $F$ after at most one old pair change. We need only consider triangle-free $K$ of independence at most $C$. Every new row $R$ must be independent in $K$ and hit every independent $C$-set (top) of $K$. Two intersecting rows cannot be adjacent as new vertices, so they must jointly hit every independent $(C-1)$-set (near). These necessities hold with any number of new vertices.

**Both classes are compulsory.** Whenever $K[X_i]$ is unchanged, inner blockage forces $R$ to meet $U_i$. Indeed every independent $k$-set of this copy still combines with $U_i$. No single legal insertion can spoil this. Two points of $U_i$ have a common opposite-class neighbour since $m\ge3$. For $u_{i,t}$ and $x\in X_i$, one of the two opposite-class neighbours of $x$ has label different from $t$ and hence is a common neighbour. Deletions preserve independence of the combined sets. If $R$ missed $U_i$, a disjoint inner maximum from §1(1) would therefore complete a missed top.

If the edit lies inside $X_i$, apply this argument on $X_{1-i}$ to get $u_{1-i,t}\in R$. Its prescribed set $B_{1-i,t}$ is missed by $R$ and remains independent. An added edge within it would make a triangle at $u_{1-i,t}$. Thus the top $U_i\cup B_{1-i,t}$ forces $R$ to meet $U_i$ as well.

Write $A_i(R)=\{t:u_{i,t}\in R\}$. We now have two nonempty projections.

### 3a. No edge between the classes was erased

The cross edges force $A_0(R)=A_1(R)=\{t\}$ for some label $t$. An added cross edge can only reduce the possibilities. Use the two potential nears
$$
           P_i(t)=(U_i-\{u_{i,t}\})\cup B_{1-i,t}.             \tag{3}
$$
Both remain independent by the common-neighbour checks above. If an incidence from $u_{1-i,t}$ to $B_{1-i,t}$ was erased, use the other direction. At least one direction therefore gives a **common missed near for every row with this label**.

At a private label, $z_t$ is excluded from the row by at least one of the two target contacts. Before editing it can join either near. A single added edge at $z_t$ can spoil at most one completion because the two nears are disjoint. In that case there was no erasure and both nears are missed. Thus a private label always yields a missed top. Only free labels occur and the common contact and common missed near prohibit repeating any one of them.

### 3b. One cross edge was erased

Let the erased edge be $u_{0,p}u_{1,q}$ with $p\ne q$. Besides diagonal possibilities the only pairs $(A_0,A_1)$ are
$$
       (\{p,q\},\{q\}),\qquad(\{p\},\{p,q\}),\qquad(\{p\},\{q\}).
$$
Indeed every pair in $A_0\times A_1$ has equal labels or is $(p,q)$. The three possibilities follow by including $(p,q)$ and excluding $(q,p)$.

If $A_i=\{t\}$ then $t$ must be free. Otherwise take **any** $s\in A_{1-i}$. The row misses the top
$$
         (U_i-\{u_{i,t}\})\cup B_{1-i,s}\cup\{z_t\}.
$$
Here the absence of all outer $Z$–$X_i$ edges matters even when $s\ne t$. Every projection now contains some free label. For each two-element projection, the label of the opposite singleton belongs to both projections. Consequently every row with $A_i=\{t\}$ misses
$$
                    (U_i-\{u_{i,t}\})\cup T_i^*.              \tag{4}
$$
Indeed some opposite contact of the row has a free label and sees the entire default set. Two rows with this same singleton on the same side intersect and miss (4), so they cannot coexist.

Charge a diagonal row to its label, the first exceptional type to $q$, and the other two types to $p$. Every repeated charge gives a common singleton on the same side. For $q$ use side 1, for $p$ use side 0, and for every other label either side works. This injects the new vertices into the free labels.

This exhausts all one-pair changes, including edits at sender interiors. No restriction was placed on other row contacts, the graph among the new vertices or which successful pair to start from.

## 4. Attainment and exact price

For every free label $t$ take row $\{u_{0,t},u_{1,t}\}$ with no edges between the new vertices. Each row is independent. With just class $U_i$ represented every selected new vertex costs a distinct unit of $f_i$ in (1). Inequality (2) handles the other cases. These rows work simultaneously on both original signs. Hence the maximum gain with at most one old change is exactly $g$.

Now erase the one rung of §1(3) **in each** $X_i$ on the chosen sign. For each of the $d$ additional vertices take the union of its two inner rows, with no outer contacts or new edges. Each union is independent since there are no edges between the copies. If $r$ of these vertices are selected at most $k-r$ vertices can accompany them in **each** $X_i$. Thus use (1) with $k-r$ on the other part, or replace $2k$ in (2) by $2(k-r)$. This accommodates the $r$ selected vertices and the original free rows subject to their contacts. The direct count gives gain $g+d$ after two erasures. To obtain exactly $d$ drop surplus vertices, keeping the exhibited pair and just one further vertex when $g=2,d=3$.

**First unresolved implication.** Under the original pair premise, do two old changes always suffice on some sign of a genuine three-step walk? This construction establishes a necessary budget of at least two for a universal result. The unrestricted order comparison remains open.

## 5. Checks and scope

This is a paper construction. The noncolourable seed, the two sorts of senders and the adaptive inputs are the same as in the [first proof](README.md#3-a-noncolourable-host-with-a-prescribed-debt). The remote source `research/rr-24-synthesis` was refreshed and still matched `11e151991283a453d6fa95bc38288f297f328b7a`. This follow-up continues the verified branch head `813acaf313b23edf5f9c168f7fee5a213c4b7a82` without changing the earlier certificates. There is no new Lean result.

[two_edits.py](two_edits.py) checks finite instances using the [block certificate](certificate.json) and [model](model.py) of the first proof. It uses the sender-free model with $d=3$ and zero free labels inside, two outside. The existence, adaptive choices and all-signing quantifiers of the full host rely on the proof. The control checks the following independently of any extension search.

* The inner old order is 2,520 at cap 765. The checker verifies the ambient markings, both inner sign tests, the disjoint-top certificate on the seven-cycle blocks, the 1,260 private replacement tops, coverage of every old vertex by a host-independent top and an inactive default.
* The outer order before deletion is 20,167 with cap 5,807. The two inner copies have offsets 0 and 2,520, the targets start at 5,040 and the classes start at 10,080 and 15,122. The script uses formulas for these classes and checks both near directions at all 5,042 labels. It outputs the actual free rows and a third row after two erasures. This third row uses §1(3) only at one new vertex per copy. The four sign pairs allow independent inversions.
* For the cross-edge deletion it directly enumerates nonempty projection pairs and tests all triples with repetition by the common-singleton restriction (4), without using the injection. Only two private names are needed since any private label other than $p,q$ would be a diagonal singleton, already excluded by its top. For each combination of private or free endpoints, zero triples survive. The script checks this reduced certificate, without enumerating all graphs or all single edits on 20,164 vertices.

Run with standard-library Python (tested with 3.12.16) from the repository root. No external overlay is needed for this control.

```bash
set -euo pipefail
here="$PWD/RamseyRelative/Parallel/32-triple"
tmp=$(mktemp -d)
python3 -B "$here/two_edits.py" > "$tmp/replay"
diff -u "$here/TwoEdits.txt" "$tmp/replay"
```

[TwoEdits.txt](TwoEdits.txt) records all counts, labels and edits.
