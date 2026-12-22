# Simultaneous coverage on 27, 28 and 29 actives

The bounds use the entire exterior, including inactive lows. They apply
before greedy deletion and make no assertion about the length of that
run. Write B for the number of bare edges inside the active set A,
u for the sum of active degree deficits from 13, and c for the number
of marked edges crossing to Y, the complement of A. Thus c+u=D−e and
the total excess of all inner degrees over eight is Z=e+2B.

For the reduced H=38 hosts of this directory, the following inequalities
hold. They are computer-assisted and outside Lean.

| a | t | beta | s | g | RHS |
|---|---:|---:|---:|---:|---:|
| 27 | 1200 | 2040 | 804 | 54 | 45180 |
| 28 | 1240 | 2128 | 820 | 50 | 53240 |
| 29 | 1220 | 2008 | 812 | 10 | 58340 |

Each line means t e + beta B + s u + g c ≤ RHS. In particular at a=29
**e≤46**, so even 140 induced marked edges are impossible. This covers
all six j=3 records independently of the smaller witness population.
At a=28 and e=42 we obtain B=0. Each of the one or two inactive lows
at a=28 or 27 has positive marked degree by reduction. By the
[small-cut theorem](../../simultaneous_selection/transition/SmallCut.md)
we have c≥5 or c≥9 respectively. These cut minima use the reduced
signing hypothesis and r=29−a≤2. The prices themselves require
neither those minima nor exterior purity.

## Hypotheses and score

Assume the K4-free host, degree cap 13, absence of a safe fourteen and
at least eight internal marked neighbours at every vertex of A, as
provided by individual witnesses covering A. Take 27≤a≤29. The exterior
together with any two actives admits a good colouring of the inherited
marked edges, since it has at most four lows here. Any minimal witness
requires at least 27 lows by Round 13 (`critical_transfer/round13/README.md` at Round 17).
The same holds at H=39 when there are at most three such lows.

For a safe set of d anchors in A, let r count reached exterior vertices,
w sum exterior multiplicities clipped at two, and l count exterior
vertices with just one hit, on a marked edge. Use the score
F=60(r+w)−24l. From [Coverage](../../inactive_recurrence/Coverage.md)
and the [private cap audit](../../integration/round3/Private.md) the
score is at least 60 f(d,0), where f(d,z) is the minimum of

    q + max(q, 2q − cap(d,67−a−q+z))

over q from 67−a+z minus the maximum unhit order through 67−a.
Use the audited caps only, in particular 40 at (8,16).
Indeed select a maximum independent set of marked singles at each
anchor, of combined size i≥2l/5. The unreached and selected vertices
form the base set W. Then q=r−i, w≥q and w≥2q−cap by l≤2i+r5,
where r5 counts anchors with five marked singles. The cap bounds the
number of bare singles plus r5. Adding z other vertices to W gives the
displayed bound whenever the comparison on Y and these vertices has
the same private-group independence property. It suffices that any
independent selection in W and any h private groups can be safely
augmented by all d−h other anchors. The comparison consists of bare
edges and the red edges of a good colouring, so it is triangle-free
and its independent sets are safe in the host.

## Joint exchanges

Use the [mixed Hall argument](../../hall/edge110/round5/one_inactive/Hall.md)
with the changed exterior sizes, and charge internal bare edges
separately. At a centre v use L(v), its full inner neighbourhood, as
anchors. It is safe by K4-freeness and because every edge there lies
in a triangle with v. Write d=|L(v)|, and R(v)=F(L(v))−60 f(d,0).
For each exterior y meeting k=2 or 3 actives with at most one marked
spoke, its contacts are pairwise nonadjacent. For v one of them,
call the others partners. At a partner x let p=|L(x)| and
h=|L(v) intersect L(x)|. Flag x if incident to an internal bare edge,
which requires p≥9. Use the following options.

* Add to W every partner with h=0. If all k spokes at y are bare, one
  unflagged partner with h=1 may also be added. For z additions this
  bounds R(v) below by 60 times f(d,z)−f(d,0).
* Insert as anchors any i partners with h=0 or with h=1 and no flag,
  keeping d+i≤13. Each inserted vertex sees at most one old anchor,
  on a marked edge if present. Since the partners are mutually
  nonadjacent, safety holds. F increases by at most 120 per new
  incidence, saving 60(i−1) at y, since y was unreached and is now
  counted only once in r. Even turning a marked singleton into a
  multiple costs at most 84. Thus R(v)/60 is at least
  f(d+i,0)−f(d,0)−2 Σ(13−p)+i−1. Use the largest p first.

For the first option the only issue beyond h=0 is a triangle through
the single retained anchor of x and a selected marked single there.
Force all corresponding edges from x to those singles red in the
comparison. Their endpoints are independent. Since xy is bare, x has at
most four exterior marked neighbours. Their link is triangle-free.
One can properly two-colour it with the prescribed positions red,
unless two prescribed positions are at odd distance three. In this
case the link is a path of length three with the ends prescribed.
Interchange red and blue on Y if necessary so the middle edge is red
and colour the spokes red, blue, blue, red in path order. Other added
partners have h=0, miss each other and x, and their links into Y are
bipartite on at most four positions. When adding only h=0 partners
the ordinary good colouring already suffices. This checks the enlarged
base hypothesis without requiring a common colouring across options.

Pay the largest nonnegative lower bound on R(v) divided by 13−d at
each tested incidence. The sum paid at v is at most R(v), since v
has at most 13−d exterior contacts. A centre of degree 13 makes no
payment.

## Integer certificate

At y let j' be the marked spoke count, p the list of k inner degrees,
L its sum, eta and T the total multiplicities beyond one and two in
these k inner neighbourhoods, and M the number of centres hit just
once at a marked spoke. The contribution to the sum of F over centres
is 120L−loss with loss=60(eta+T)+24M. Use
[CrossingHall](../../integration/round3/CrossingHall.md) for the
following bounds. At most K=a−k+j'[j'≥2] positions are hit, since
any two adjacent contacts must both use marked spokes. Take eta≥(L−K)₊
and T≥(L−2K)₊. For M use the positive part of the sum of the j'
smallest degrees minus 2eta−T, subtracting just eta instead at j'=1.
The resulting loss bound is nondecreasing in both eta and T.

For k=2,3 and j'≤1 the true pair-intersection sum is eta+T.
Clip each pair size at two and take the maximum of their sum and
L−a+k. This lower bound H' gives loss≥60 H'+24 j'(min p−H')₊.
The payment rule needs only these same clipped intersections.
Enumerate every flag allowed by p≥9 and allow a reserve b per flagged
incidence. Total reserve is at most 8bB, since each internal bare
edge has two endpoints with at most four exterior contacts each.

[Hall38.py](Hall38.py) verifies that loss, payments and reserve
at each y total at least Σ P(p)+g j'−R. It checks k through five by
enumeration. For k≥6 average the checks 60(kp−a)≥k(P(p)+g)−R
over the contacts, using eta≥L−a. At each inner degree d and slack
w' it checks

    (13−d−w')(120d−P(d)) + t(d−8) + s w' ≤ C + 60 f(d,0).

Summing cancels the payments against the R(v) allowances, giving
tZ+s u+g c ≤ aC+(67−a)R+8bB. The stated beta is 2t−8b.
Run `python3 -B Hall38.py` with assertions enabled.
