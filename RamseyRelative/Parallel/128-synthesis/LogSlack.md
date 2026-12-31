# Logarithmic rank slack suffices on arbitrary links

The large site selections can be handled **before looking at any maximum**. They only have to cover one member of every possible long list of disjoint blockers. The small site selections then require a comparison with actual witnesses, but only within logarithmic distance of the cap for a linear recovery bill. There is no link degree condition.

## 1. Statement

Take a four-clique-free $H$ of safe rank at most $c$. Safety excludes triangles and bare edges. Set
$$
 N=N_H(x),\quad L=H[N],\quad O=V(H)-(N\cup\{x\}),\qquad
 d=c-\max_{S\ni x}|S|,
$$
over safe selections. Let $B$ count the edges of $L$ plus its isolated vertices. These are the possible pair and singleton blockers at $x$. Write $u=\log(2+B/d)$.

Fix $A>0$. For large $d$ and $u=o(d)$ there are constants $K,\delta>0$ depending only on $A$ with the following alternative. Put $h=\lceil Ku\rceil$. Either one can add more than $Ad$ vertices at cap $c$, or there are at least $\exp(\delta d)$ inclusion-maximal safe sets $T$ with
$$
 c-|T|<h,\qquad |(T\triangle T')\cap N|>\delta d\quad(T\ne T').        \tag{1}
$$
In particular if the actual rank is at most $c-h$ the gain is unconditional. Since $B\le c+c^2$ by neighbourhood safety, $h=O_A(\log c)$. The [previous unrestricted packing](JointShadows.md) allowed deficits up to $d/2$. The [paid stars theorem](PaidStars.md) gives stronger conclusions on exterior patterns under additional link hypotheses.

For $H=G-Y$ at [maximum order](DistanceRecovery.md) in a least failure, use $c=C$ with bill $E=|Y|$, or $c=s(H)<C$ with bill $E=M(c)-|H|$. If $E\le A_0d$, use $A>A_0+R$ for any fixed $R>0$. **For every** common payment $Z\subseteq V(H)$ of size at most $Rd$, (1) holds with the stronger restriction
$$
                        c-|T|+|T\cap Z|<h.                            \tag{2}
$$
These are maximal sets in $H$ itself. Also, for every such payment avoiding $x$, the intrinsic rank of $H-Z$ exceeds $c-h$ (enlarge constants if necessary). Apply the same theorem directly there, with deficit at least $d$, blocker count at most $B+|N|$ and $|N|\le2B$. Thus a cheap logarithmic rank loss anywhere in this remainder would pay for a linear recovery even on a dense link.

## 2. A finite test with growing degree

Use a triangle-free template $Q$ of order $m$, maximum degree at most $a\ge1$, and independence number at most $d/4$. For each contact of $N$ independently mark each site with probability $p=1/(16a)$ and retain marks having no marked template neighbour. Join the contact to its retained sites. Adjacent sites have disjoint rows. As in [JointShadows](JointShadows.md), the output is four-clique-free, old bare edges stay bare, and template edges are bare. A selected site excludes every blocker contained in its row. For an isolated link vertex this uses the absence of a common tip with the site.

For any fixed independent $I$ of $i\ge1$ sites the probability that a specified blocker is missed by **all** rows of $I$ is at most
$$
                              \exp(-b i/a^2)                           \tag{3}
$$
for an absolute $b>0$. Expose marks outside $I$ for the one or two contacts of the blocker. Count each such mark with weight its number of neighbours in $I$. The sum $W$ bounds the disabled sites, has mean at most $i/8$, and each weight is at most $a$. Markov gives $\Pr(W<i/2)\ge3/4$. Also
$$
 \Pr(W\ge i/2)\le\exp(((e-1)/8-1/2)i/a)
$$
by taking the exponential moment at $1/a$ and using convexity of the exponential on $[0,1]$. When $W<i/2$, at least $i/2$ sites still have independent trials with probability at least $p^2$. Thus success has probability at least $(3/4)(1-\exp(-ip^2/2))$, and failure is at most the displayed tail plus $\exp(-ip^2/2)$. The former proves (3) on bounded $i/a^2$, the latter for large $i/a^2$, decreasing $b$ once. Events for disjoint blockers use disjoint bits.

Put $r=\lfloor d/4\rfloor$, $q=1-\exp(-b/a^2)$ and $l=\lfloor qr/4\rfloor$. Choose any integer $h\ge1$. Cover the maximal $T$ satisfying (2) by $F$ balls of radius $l$ on $N$ in symmetric difference, with centres among these sets. Assume $h\le d/4$. Subject to (5) below, a sufficient condition for net gain $m-|Z|$ is
$$
 \boxed{\quad mF\exp(-qr/8)+
 \binom Br\sum_{i=h}^{\lfloor d/4\rfloor}
              \binom mi\exp(-b ir/a^2)<1.\quad}                      \tag{4}
$$
Count impossible binomial coefficients as zero.

Indeed any old safe set of deficit below $d/4$ omits $x$ and contains $r$ disjoint blockers. Otherwise remove the endpoints of a maximal packing and insert $x$, exceeding the permitted size $c-d$ through $x$. For every representative fix one list of $r$. The first term ensures every site covers at least $qr/2$ of its list by the independent lower tail. The second ensures every independent selection of at least $h$ sites covers a blocker in **every** disjoint list of length $r$. This counts lists once, regardless of the number of completions or tip assignments. Lists need not be jointly realizable.

Delete $Z$ after the installation. An excess has safe old part $S$ in $H$ and $i$ independent sites, with $c-|S|<i\le d/4$. For $i\ge h$ its own blocker list gives a contradiction. For $i<h$ extend $S$ to a maximal $T$ in $H$. Since $S$ avoids $Z$, (2) holds. From its representative to $S$ at most $l+i-1$ listed blockers can disappear. For this last comparison require
$$
                             l+h-1<qr/2.                             \tag{5}
$$
Thus even one selected site is impossible. Conditions (4) **and** (5) give the finite test. The next refinement removes (5).

## 3. Charging a whole small selection

For $1\le i<h$ set $q_i=1-\exp(-bi/a^2)$. Replace the first term of (4) by
$$
                    F\sum_{1\le i<h}\binom mi\exp(-q_i r/8).          \tag{6}
$$
Now it suffices that $l+i-1<q_i r/2$ throughout this range. Use (3) on each independent selection and count the union of the disjoint blockers it covers. This allows the size of the selection to exceed the radius.

For clarity, the following uniform regime follows. For sufficiently large $d$ take $a$ a sufficiently large integer with
$$
                       a^2\log d\le \eta d,\qquad a^2 u\le\eta d       \tag{7}
$$
for sufficiently small absolute $\eta$. Use $\lfloor d/(4a)\rfloor$ copies of a triangle-free extremizer of independence $a$. Then $m=\Theta(da/\log a)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279), and degree is at most $a$ by neighbourhood independence. Put $h=\lceil K_0a^2u\rceil$ with $K_0$ a sufficiently large absolute constant. Use $q_i\ge b'\min(i/a^2,1)$ for an absolute $b'>0$. Then $i\le q_i r/8$ for $i<h$ by (7) after decreasing $\eta$, and $l\le q_i r/4$.

For $i\le a^2$, $i\log(em)\le q_i r/32$ by (7). For larger $i$ the same estimate needs more care. In (6) one may replace $\exp(-q_i r/8)$ by $\exp(-b''ir/a^2)$ for an absolute $b''>0$ **for all $i$**. For bounded $i/a^2$ this follows from the old estimate. For large $i/a^2$ fewer than $q_i r/2$ hits imply at least half the list missed, of probability at most $2^r\exp(-bir/(2a^2))$. Hence the improved sum is $o(1)$ for $F\le\exp(\delta_0d/a^2)$ with sufficiently small absolute $\delta_0$, using $\log(em)=O(\log d)$ and (7). For the second term in (4), $\log\binom Br\le O(du)$ is absorbed by $bir/(4a^2)$ at $i\ge h$ by choosing $K_0$ large. The site subset count is absorbed by another quarter via (7). Choose $\eta$ last.

Thus against a bill below $m-|Z|$ a maximal separated list has more than $\exp(\delta_0d/a^2)$ members, separated on $N$ by $\Omega(d/a^2)$, all satisfying (2). For Section 1 choose $a$ fixed large enough that $m>Ad$. This proves (1) and (2).

## 4. Exterior consequence without a link assumption

At linear bills use (2) with $R=2$, initially reserving at most $d$ points for an arbitrary payment. There are $\Omega(d/h)$ exteriors of maximal sets obeying (2) for that payment with **each directed difference at least $h$**. To see this, also pay $4h$ arbitrary points of $N$, possible since (1) gives $|N|\ge d-h$ by removing all contacts from one such set and inserting $x$. Every surviving $T$ then misses over $3h$ points of $N$, so $|T\cap O|>2h$ since $|N|\le c$. Pay $2h$ of each obtained exterior in turn. The new exterior misses more than $h$ of those points in every older exterior. For both directions, order the construction as follows. At each step take a feasible maximal set with **smallest exterior size**. The feasible families shrink, so exterior sizes cannot decrease. The reverse differences are at least as large. Continue while the extra bill stays within $d$.

## 5. A logarithmic window can be necessary

This concerns attachments by rows in $N$ on a triangle-free template with adjacent rows disjoint, keeping all old vertices. Let $n=t^2$, $t$ large. Make $n$ independent contacts adjacent to $x$. Add $n-t$ positions, each with one option for each contact. In an auxiliary graph join options in the same position, join options naming the same contact, and join each option to its named contact. Replace each of these auxiliary edges by a separate path of length three. Keep the edges at $x$ unchanged. The result is triangle-free. Write $P$ for the number of paths.

For fixed selected contacts $D$, omitting $x$, the maximum independent size is
$$
                P+|D|+\min(n-t,n-|D|).
$$
Each path contributes one internal point except when both ends are selected. Remove a conflicting selected option whenever there is a conflict among selected auxiliary endpoints. The lost option refunds at least one path point. The best remaining options are precisely an injection into unused contacts. With $x$ selected the maximum is $P+1+n-t$. Thus at cap $c=P+n+s$ the rank slack is $s$ and $d=t-1+s$. Every $t$-subset of contacts occurs as the exact link trace of a maximum.

Suppose $0\le s\le\lfloor(\log_2 t)/2\rfloor$. No such attachment can gain $4d$ sites at cap $c$. Indeed $\alpha(Q)\le d$ by taking a maximum through $x$, so each contact occurs in at most $d$ rows. Every independent $s+1$ sites must together miss fewer than $t$ contacts, by the realized maxima. Consequently every site of degree at least $s+1$ has row size below $t$, since its neighbours are independent and avoid its row. There cannot be $d+1$ such sites for large $t$. In detail, among $d+1$ sites there are $s+1$ independent ones by the elementary triangle-free bound (a high-degree neighbourhood or greedy selection), and their union of rows has size below $(s+1)t\le n-t$.

If $m\ge4d$ there are at least $3d$ low-degree sites. Greedily pick $s+1$ independent ones, discarding each pick and its neighbours. At every step at least $2d$ candidates remain since $s(s+1)=o(d)$. By averaging some candidate sees at most half the still missed contacts. The final selection misses at least $n/2^{s+1}\ge t$, impossible. Thus a window of order $\log d$ is necessary in general for this attachment method, even with a bare link and polynomial host size. Here $B=n$ and $\log(2+B/d)=\Theta(\log d)$. These controls have order $O(c)$ and fail Ramsey order. They do not preclude other recoveries or prove sharpness under first-failure hypotheses.

[Checks](log_slack.py) verify the path construction, the coverage experiment and the finite bounds. The comparison remains open. Large individual deficits may be absent, or the required almost full selections may exist despite their narrow deficit window.
