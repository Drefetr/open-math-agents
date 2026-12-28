# Replaying the old prices with a new energy bound

All results here are exact arithmetic on **unchanged** archived directions.
The control uses the head `ba4f5c67be557c049fca4b239f1557d428ade9cd`. It never
calls a search, creates a selector module or updates a certificate.

## Substitution proof

Let $w=C-8$, $g=s-Q-k$ and here $Q=20,\beta=16$. For a suffix of
$\ell\le k$ preliminary selections, write $e$ for its actual labels. Its
initial live slack is at most $g$. The old price is
$$
 E_i\ge \beta+8\ell+2\sum e-D,\qquad
 D_{\rm old}=w\lfloor g/11\rfloor+(C-16)\lfloor g/19\rfloor .
$$
Use instead any of the following discounts, computed once per $(s,k)$.

* **Scalar.** Use the floor of
  $\min_{\lambda\ge0}\{k(2w-f_\lambda(w))+\lambda g\}$.
  For fixed slope $2e-f_\lambda(e)$ is nonnegative and nondecreasing,
  since the minimum includes $2e$ and all slopes in $e$ are at most
  two. Sum over $\ell$ labels bounded by $w$, then optimise. The left
  side of the discount inequality is integral. All breakpoint
  calculations use rational arithmetic.
* **Joint.** Use $2kw-F_0(g;w,\ldots,w)$ with the four choices in
  [Energy.md](Energy.md). A given suffix has a feasible assignment
  of cost bounds. Its saving is bounded above by assigning the same
  choices to labels $w$, since $2e-v(e)$ is nondecreasing for each
  choice. Pad with zero-saving small choices up to $k$ and maximise
  saving under the single budget $g$.
* **Crossing.** Use the same expression with the refined menu in
  [Energy.md](Energy.md). At each fixed loss size the raw maximum
  before rounding increases by at most two per unit of $e$, and even
  rounding preserves this bound. Thus the same savings proof holds.
  The menu for $w$ includes every listed size for $e\le w$.

The original energy and late-cut terms all use the same conservative
discount. With $m$ the peak, the change to each direction's integer
margin at caps 19 and 20 is exactly
$$
 (D_{\rm old}-D_{\rm new})
 \left(b_{\rm energy}+\sum_{r>m}(b_{cs,r}+b_{ts,r})\right).
$$
The late labels and the six row maxima are unchanged. At 21 **only**
the root energy coefficient multiplies the change. The suffix cuts
already use shared flags and no discount. This is a substitution in
necessary inequalities, with the original prices held fixed. It is
not a test of an optimally re-fitted scalar model. In particular no
claim is made that failure of a particular cover prevents separation.

## Full grids

For each cell take the best margin across all archived directions.
“Better” and “worse” compare that value with the original best margin
at the same cell. A margin of zero is uncovered.

| Cap | Order | Method | Minimum | Limiting $(s,k,m)$ | Better | Worse | Uncovered |
|---:|---:|---|---:|---|---:|---:|---:|
|19|147|61 original directions|27,514|(33,13,−10)|0|0|0|
|19|147|Scalar|−471,577|(40,16,−13)|98,799|108,351|7|
|19|147|Joint|27,514|(33,13,−10)|177,667|0|0|
|19|147|Crossing|27,514|(33,13,−10)|177,667|0|0|
|20|162|81 original directions|35,395|(67,25,−15)|0|0|0|
|20|162|Scalar|−871,439|(62,25,−13)|171,174|118,797|18|
|20|162|Joint|302,591|(55,23,−12)|213,101|0|0|
|20|162|Crossing|302,591|(55,23,−12)|220,624|0|0|
|21|176|90 original directions|113,856|(71,36,−18)|0|0|0|
|21|176|Scalar|−122,099|(72,34,−17)|117,889|86,871|1|
|21|176|Joint|117,581|(92,37,−21)|166,010|0|0|
|21|176|Crossing|117,581|(92,37,−21)|172,151|0|0|

The grids have 255,936, 350,064 and 458,911 cells. Comparing the
crossing menu directly with the joint menu, it improves 0, 21,712 and
37,496 best margins respectively. At cap 19, the maximum label is 11
and $9+11=20$, so a whole loss of size 20 needs no forced crossing.
The controls also recover the earlier 112-direction replay at 176,
with 433,505 covered and 25,406 residual.

## Independent degree check

The script compares the 134, 147 and 160 packed entries of the three
Lean child tables against the pure floor recurrence, using the same
cap-13 seed. It separately checks the sentinel at each stopping point.
For the defect $2(d^2+f_{C-1}(n-d-1))-nd$ the following minima occur at
$d=C$.

| Cap | Order | Minimum |
|---:|---:|---:|
|19|147|19|
|20|162|80|
|21|176|92|
|21|173|1|
|21|172|−30|
|21|171|−55|

A negative minimum only means the strict test fails. It supplies no
triangle-free construction. A price for a noncolourable walk cannot
fix this independent step of the absolute exclusion proof.

## Reproduction

Use Python 3.10 or newer with assertions enabled and NumPy. The runs
here used Python 3.12.16 and NumPy 2.3.5. Run from the repository root.

```sh
python3 -B RamseyRelative/replay.py --originals
python3 -B RamseyRelative/replay.py
python3 -B RamseyRelative/energy.py
python3 -B RamseyRelative/contact.py
python3 -B RamseyRelative/obstruction.py
python3 -B RamseyRelative/glue.py
python3 -B RamseyRelative/selective.py
```

The first command runs the three upstream programs as separate processes.
The second uses their domains and original margin routines directly,
with an explicit bound before the NumPy signed 64-bit adjustment.
The other five scripts need only the standard library. Their constructions,
negative controls and proof boundaries are in the accompanying notes.
The [captured output](Checks.txt) is a convenience for comparison.
