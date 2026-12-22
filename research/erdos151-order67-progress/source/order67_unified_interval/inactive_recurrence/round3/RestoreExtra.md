# Eight exterior labels with up to three internal bare edges

Assume G is K₄-free on 67 vertices with no safe fourteen. Let A be
a 25-set of minimum internal degree at least eight. Let B count ambient
bare edges inside A. For any safe exterior eight let w count all its
contacts into A. Then **B≤3 implies w≥17**.

At B=2, cost 17 requires seventeen distinct positions, each seeing
its unique label by a bare edge. The eight positions missed by the
labels contain b=0 or 1 internal bare edge. Deleting one private
endpoint per other internal bare edge must leave exactly 15+b usable
private positions. These conditions leave the cost-17 case open.

## Private groups

Use the definitions and degree tests of
[RestoreOne](../closure43/RestoreOne.md). Write z for the number
missed, P for the number seeing exactly one label and m for the
maximum number of private marked positions that can be moved,
independently within each label, into the missed set. Let F be
this enlarged set of order n=z+m, and b the number of ambient
bare edges inside F. F has no safe six. Drop at most B−b private
members to remove every internal bare pair outside F among the
positions under consideration. Each retained group must be
independent within its label.

The bounds below give the maximum allowed total in at most eight such
groups. The columns b=0 and b=1 are imported from RestoreOne. A dash
indicates that no bound is needed and × that no base is possible.

| n | b=0 | b=1 | b=2 | b=3 |
|---:|---:|---:|---:|---:|
|8|15|16|16|–|
|9|10|11|13|15|
|10|×|8|×|9|
|≥11|×|×|×|×|

We have z≥25−w and P≥2(25−z)−w. If m=0 every private contact
is bare and every group is independent. If m=1 the remaining private
marked positions have to belong to the moved vertex's label and be
adjacent to that vertex. They are independent by K₄-freeness. All
bare private positions are isolated within their own group. Thus in
either case we can retain at least P−m−(B−b) members.

Suppose w≤16. Then z is 9 or 10. At n=9 there are at least
16−(3−b) members, exceeding the entire row. At n=10 there are
at least 14−(3−b) members, again impossible.

Now suppose B=2 and w=17. If z=9 or 10 the same comparisons apply
with one fewer private member and one fewer possible discard. Thus
z=8 and all seventeen contacts are private. If m=1, n=9 with at
least 16−(2−b) usable, impossible. If m=2 then at most five
private contacts are marked by R(3,3)=6 applied to the disjoint
union of within-label marked groups. Keeping only the bare private
positions gives at least 12−(2−b) at n=10, impossible. Hence
m=0. The order-eight row rules out b=2 and gives the stated
equality conditions otherwise.

## Exact verification

[RestoreExtra.cpp](RestoreExtra.cpp) combines the marked base
enumeration from [EightThree](../closure43/EightThree.md) with
the private-group test of RestoreOne. The base prescribes all bare
edges of F. With two, the possibilities are a path on three vertices
or a matching. With three they are a three-leaf star, a path on
four vertices, a two-edge path plus a disjoint edge, or a matching.
Enumerate all extra edges among the prescribed endpoints, preventing
K₄ and any triangle containing a bare edge. Extend by maximum-degree
deletion in reverse order among the other vertices. Every new
neighbourhood must be safe, and a safe five that would extend is
forbidden. Duplicate rejection requires a checked isomorphism
preserving the bare pairs.

Test every safe neighbourhood mask in F for a retained member.
One group's t≥2 members cannot miss a common safe (7−t)-set,
where missing means meeting independently. Otherwise drop their
label and obtain a safe fourteen. This excludes every group of
four. For t≥4 members from two groups require every commonly
missed safe (8−t)-set to meet the union of eligible cross-edge
mask intersections. Indeed, dropping the two labels would give
fourteen and the only possible triangle requires a cross edge
and a common neighbour there. An eligible intersection must be
independent by K₄-freeness.

Use all degree and neighbour-excess budgets from RestoreOne, whose
local degree proof only uses the internal minimum degree and host
conditions. At each base vertex the degree in F plus the sum over
groups of the number of hits beyond one is at most five, by taking
these neighbours and retaining all labels except those supplying a
neighbour. To exceed a table limit L, take a subsystem with exactly
L+1−8 units beyond the first member of each group. Try all choices
of triples and pairs giving this sum, allowing repetition and
testing all pairwise compatibilities. No search reaches zero
outstanding units.

Run with assertions enabled and compare with [RestoreExtra.txt](RestoreExtra.txt).

```bash
g++ -O3 -std=c++17 RestoreExtra.cpp -o /tmp/extra8
/tmp/extra8 | diff -u RestoreExtra.txt -
```
