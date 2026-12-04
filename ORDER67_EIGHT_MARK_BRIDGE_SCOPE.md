# Scope of the checked eight-mark graph obstruction

The new graph bridge proves a conditional obstruction for **one specified
fourteen-high profile**. It connects actual independent vertex sets and actual
bare contacts to the existing 77-clause resolution certificate. It does not
prove the whole order-67 theorem or complete the entire case census.

## Exact profile and theorem

`Order67EightMarkFiniteBridge.lean` specifies the high graph by outside masks
`(0,8,16,34,36,24)`, daughter counts `(2,1,1,2,2,0)`, and outside low-spoke counts
`(7,7,7,6,6,7)`. Highs 6 through 13 have eight low spokes. **Highs 3 and 4 have bare
degree 10; the other twelve highs have bare degree 9.** This is a subcase with
exactly eight eight-spoke highs and maximum bare degree 10. It is separate from
the zero-eight-spoke, maximum-degree-9 family of 778 incidence formulas.

The principal declaration is
`Erdos151.Order67.EightMarkBridge.no_eight_mark_diameter_two_configuration`
in `Order67EightMarkGraphBridge.lean`. Its ambient graph is `SimpleGraph (Fin n)`;
the theorem itself does not require `n = 67`. It assumes the exact bare high
graph and spoke counts, bare degree at most 5 outside the fourteen labelled
highs, a `TerminalSystem`, diameter at most 2, and purity at highs 4 and 8. Purity
means every ordinary edge at that high is bare.

The slightly more general
`no_eight_mark_terminal_configuration` replaces diameter and purity by a
physical common bare low of highs 4 and 8. The final theorem derives that witness:
the two highs are nonadjacent and their displayed high neighborhoods are disjoint.

## What remains an input

`TerminalSystem` explicitly supplies eight actual independent twelve-sets.
Their sources are 3, 4, 6, 7, 8, 9, 10, 11. At sources 3 and 4 each set selects eight highs
and four lows; at the other sources it selects seven highs and five lows. Each
set omits its source, retains every old high neighbor of that source, and has
only old bare low neighbors among its selected lows. The system also supplies:

- An effective-contact floor of 84 for each terminal:
  the sum, over vertices outside the terminal, of the minimum of its number
  of bare contacts into the terminal and 2 is at least 84.
- Physical full-swap witnesses: every old bare low is retained or has two
  distinct bare contacts to selected highs.
- The directed exchange inequality: when terminal A selects source B, their
  common selected-high count is at most B's swap-slot count plus A's actual
  remaining excess. The slot counts are 2 at sources 3, 4 and 3 at the others.

These are mathematical hypotheses, not consequences proved by the new bridge.
The theorem assumes actual twelve-set witnesses; it neither takes a global
independence-number hypothesis nor derives those witnesses from one. Applying
the theorem to the research counterexample still needs the predecessor packing and
rank arguments, terminal existence, full-swap witnesses, and directed exchange
bound. It also needs the classification locating this exact profile and the
normal-form/purity inputs. A normal-form argument that can increase the number
of highs does not preserve an arbitrary original graph's exact fourteen-high
classification automatically.

The directed exchange inequality is the closest input to a compatibility
condition. It remains explicit and external. Its conversion to every particular
forbidden pair of options is proved in the bridge; the generic exchange bound
itself is not proved there from a recorded sequence of swaps.

## What the Lean bridge actually proves

The bridge derives raw-degree and remaining-excess bounds from the graph,
uses the existing marked-packing theorem, proves completeness of the 34 support
options and 42 common-low masks by kernel reduction, and interprets each named
Boolean variable as equality to a physical support or neighborhood. It proves
all 77 input clauses and invokes the existing resolution contradiction. There
is no CNF-satisfaction assumption, option-list-membership assumption, assumed
contradiction, custom axiom, `sorry`, or `native_decide` in this chain.

The compiled theorem audit allows only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. The fresh build and axiom audit, rather than
the Python checks below, establish the formal result.

## Focused non-vacuity sanity checks

Run from this repository:

```sh
python Order67EightMarkScopeAudit.py
```

This standard-library-only script reports the current Lean source hashes and
two separate finite witnesses:

1. An explicit triangle-free graph on 67 vertices, given by its 53 physical low
   masks and the displayed high graph. It has the exact required high degrees
   and low-spoke counts, 51 lows of degree 2 and two lows of degree 1, and a common
   bare low of highs 4 and 8. Thus the profile and common-low assumptions are
   consistent. The constructed graph does not have diameter at most 2, and the
   script does not claim that it carries the required terminal system.
2. All 34 listed high supports satisfy the numerical `Terminal` conditions,
   and exactly one eight-row family satisfies all directed overlap inequalities
   before the common-low restrictions are imposed. This checks that the
   contradiction is not caused by an empty support table. The script does not
   assert that this family is realized by terminals in the graph witness.

These Python checks are independent sanity checks, not a formal proof of
non-vacuity and not Lean theorem verification. **They do not assert that all
premises of the exclusion theorem hold simultaneously:** that is precisely
what the checked theorem excludes.
