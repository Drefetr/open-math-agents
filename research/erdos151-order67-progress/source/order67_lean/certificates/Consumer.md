# Separate consumer report

The full consumer produced by `Verify.py` imports `Example`, `Blocks`, `Root`, `H38` and `Full` under `order67_lean.certificates`. It uses `#check` and `#print axioms` on each declaration below. All 42 reports passed. Seven have no dependencies, seven use only `propext`, eighteen use `propext` and `Quot.sound`, and ten also use `Classical.choice`.

The first 35 reports are available without the optional generated column modules. The final seven require those modules. See [reproduction](README.md#reproduction).

```text
Erdos151.Order67.Certificates.equality_rows {n : Nat} (r : Row n) (x : Coeff n) :
  Feasible [r, r.reverse] x ↔ dot r.a x = r.b
'Erdos151.Order67.Certificates.equality_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.check_sound {n : Nat} {rows : List (Row n)} {weights : List Int} {goal : Row n}
  (ok : check rows weights goal = true) {x : Coeff n} (hx : Feasible rows x) : dot goal.a x ≤ goal.b
'Erdos151.Order67.Certificates.check_sound' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.refute_sound {n : Nat} {rows : List (Row n)} {weights : List Int}
  (ok : refute rows weights = true) {x : Coeff n} (hx : Feasible rows x) : False
'Erdos151.Order67.Certificates.refute_sound' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.floor_bound {b scale upper : Int} (pos : 0 < scale) (h : scale * b ≤ upper) :
  b ≤ upper / scale
'Erdos151.Order67.Certificates.floor_bound' depends on axioms: [propext]
Erdos151.Order67.Certificates.covers_sound {K C : Type} {keys : List K} {cases : List C} {hit : K → C → Bool}
  (ok : covers keys cases hit = true) {k : K} (hk : k ∈ keys) : ∃ c, c ∈ cases ∧ hit k c = true
'Erdos151.Order67.Certificates.covers_sound' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.exclude_of_coverage {G C : Type} {eligible : G → Prop} {cases : List C}
  {realizes : G → C → Prop} (bridge : ∀ (g : G), eligible g → ∃ c, c ∈ cases ∧ realizes g c)
  (exclude : ∀ (c : C), c ∈ cases → ∀ (g : G), realizes g c → False) (g : G) : ¬eligible g
'Erdos151.Order67.Certificates.exclude_of_coverage' does not depend on any axioms
Erdos151.Order67.Certificates.exclude_checked {G C : Type} {eligible : G → Prop} {cases : List C} {dim : C → Nat}
  {rows : (c : C) → List (Row (dim c))} {weights : C → List Int}
  (bridge : ∀ (g : G), eligible g → ∃ c, c ∈ cases ∧ ∃ x, Feasible (rows c) x)
  (ok : (cases.all fun c => refute (rows c) (weights c)) = true) (g : G) : ¬eligible g
'Erdos151.Order67.Certificates.exclude_checked' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.Example.valid : check Example.rows [3, 1] Example.target = true
'Erdos151.Order67.Certificates.Example.valid' depends on axioms: [propext]
Erdos151.Order67.Certificates.Example.two {x y : Int} (h : 2 * x - y ≤ 3) (k : 3 * y ≤ 6) : x ≤ 2
'Erdos151.Order67.Certificates.Example.two' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.Example.impossible_sound {x : Coeff 2} (hx : Feasible Example.impossible x) : False
'Erdos151.Order67.Certificates.Example.impossible_sound' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.Sparse.total_priced (xs : List Nat) (n : Nat) (w : Sparse.Rate) (s : Int) :
  Sparse.total xs (Sparse.priced n w s) = Sparse.total xs (Sparse.cut n w) + s * Sparse.entry xs n
'Erdos151.Order67.Certificates.Sparse.total_priced' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.Sparse.upper {n eqs : Nat} {w rhs : Sparse.Rate} {xs : List Nat} {q : Int}
  (hs : Sparse.signs n eqs w = true) (h : Sparse.Matches n eqs rhs q xs) :
  Sparse.total xs (Sparse.cut n w) ≤ Sparse.right w rhs n * q
'Erdos151.Order67.Certificates.Sparse.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.Sparse.lower {xs : List Nat} {w : Sparse.Rate} {lo : Int}
  (h : ∀ (c : Nat), c ∈ xs → lo ≤ Sparse.bill w 13 c) : lo * ↑xs.length ≤ Sparse.total xs w
'Erdos151.Order67.Certificates.Sparse.lower' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.rhs_nine (w : Sparse.Rate) (p : H38.Point) {n : Nat} (hn : 9 ≤ n) :
  Sparse.right w p.rhs n = Sparse.right w p.rhs 9
'Erdos151.Order67.Certificates.H38.rhs_nine' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.adjusted {raw low upper P N b q : Int}
  (ok : check (H38.priceRows raw low) [1, 1, -low] (H38.goal upper) = true) (pos : 0 < q) (price : P ≤ raw * q)
  (leak : low * N ≤ P + H38.scale * (-2 * (b * q))) (size : N ≤ H38.mass * q) : b ≤ upper / (2 * H38.scale)
'Erdos151.Order67.Certificates.H38.adjusted' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.bound {a : H38.Card} {p : H38.Point} {b : Int} {allowed : Nat → Prop}
  (ok : a.test = true) (hp : a.atPoint p = true) (cols : ∀ (c : Nat), allowed c → a.good c = true)
  (h : H38.Realizes a p b allowed) : b ≤ a.nextCap
'Erdos151.Order67.Certificates.H38.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.listed_good {a : H38.Card} (blocks : List (H38.Block a)) (c : Nat)
  (h : H38.Listed blocks c) : a.good c = true
'Erdos151.Order67.Certificates.H38.listed_good' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.mixed_test : H38.mixed22.test = true
'Erdos151.Order67.Certificates.H38.mixed_test' does not depend on any axioms
Erdos151.Order67.Certificates.H38.mixed_point : H38.mixed22.atPoint H38.mixedPoint = true
'Erdos151.Order67.Certificates.H38.mixed_point' depends on axioms: [propext]
Erdos151.Order67.Certificates.H38.mixed_attains :
  H38.mixed22.score H38.mixed22.witness =
      379791145217247616 + -4 * -859944665964414720 + 4 * -394063388506345088 + 96 * -2118509929677646 +
                -52 * -37412113564338656 +
              104 * -2118509929677646 +
            4 * -317044570962657920 +
          9 * 216111808625036320 +
        605992 * -7329918824398 ∧
    H38.mixed22.score H38.mixed22.witness = -290560
'Erdos151.Order67.Certificates.H38.mixed_attains' does not depend on any axioms
Erdos151.Order67.Certificates.H38.mixed_values :
  H38.mixed22.raw H38.mixedPoint = -752414088413696256 ∧
    H38.mixed22.raw H38.mixedPoint - H38.mass * H38.mixed22.low = H38.mixed22.upper ∧
      H38.mixed22.upper = -752414082602496256 ∧
        H38.mixed22.upper / (2 * H38.scale) = -37621 ∧ H38.mixed22.upper % (2 * H38.scale) = 5917397503744
'Erdos151.Order67.Certificates.H38.mixed_values' does not depend on any axioms
Erdos151.Order67.Certificates.H38.mixed_refute :
  refute H38.mixedRows [1, 1, 290560, 20000000000000, 752414082602496256] = true
'Erdos151.Order67.Certificates.H38.mixed_refute' depends on axioms: [propext]
Erdos151.Order67.Certificates.H38.mixed_infeasible {x : Coeff 4} (hx : Feasible H38.mixedRows x) : False
'Erdos151.Order67.Certificates.H38.mixed_infeasible' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.mixed_bound {allowed : Nat → Prop} {b : Int}
  (cols : ∀ (c : Nat), allowed c → H38.mixed22.good c = true) (h : H38.Realizes H38.mixed22 H38.mixedPoint b allowed) :
  b ≤ -37621
'Erdos151.Order67.Certificates.H38.mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.Root.comparison (cs ys : List (Int × Int)) (edges : Int) (hc : cs.length = 26)
  (hy : ys.length = 27) (labels : ∀ (t : Int × Int), t ∈ cs ++ ys → t ∈ H38.Root.table)
  (degrees : sumBy Prod.fst cs + sumBy Prod.fst ys = 2 * edges)
  (neighbourhood : sumBy H38.Root.f cs + sumBy H38.Root.f ys ≤ 0) :
  H38.Root.fee ≤ 1000 * edges + 100 * sumBy Prod.fst cs
'Erdos151.Order67.Certificates.H38.Root.comparison' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.Root.coefficient :
  H38.Root.fee = 218502 ∧
    (26 * 367200 + 27 * 310000) % (2 * 41) = 36 ∧
      1000 * H38.mixed22.u + 200 * H38.mixed22.v - 4 * H38.Root.fee = 605992 ∧
        Sparse.bill (Sparse.unit 557) 13 H38.mixed22.witness = 605992 ∧ H38.mixed22.w 557 = -7329918824398
'Erdos151.Order67.Certificates.H38.Root.coefficient' does not depend on any axioms
Erdos151.Order67.Certificates.H38.Step.valid (s : H38.Step) : s.card.test = true
'Erdos151.Order67.Certificates.H38.Step.valid' does not depend on any axioms
Erdos151.Order67.Certificates.H38.all_chains : (H38.points.all fun p => H38.chain p (14 + 8 * p.m) (H38.route p)) = true
'Erdos151.Order67.Certificates.H38.all_chains' depends on axioms: [propext]
Erdos151.Order67.Certificates.H38.chain_sound {allowed : H38.Step → Nat → Prop}
  (cols : ∀ (s : H38.Step) (c : Nat), allowed s c → s.card.good c = true) {p : H38.Point} {b k : Int}
  {ss : List H38.Step} (ok : H38.chain p k ss = true) (hb : b ≤ k)
  (h : ∀ (s : H38.Step), s ∈ ss → b ≤ s.card.cap → H38.Realizes s.card p b (allowed s)) : b < 0
'Erdos151.Order67.Certificates.H38.chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.exclude_points {allowed : H38.Step → Nat → Prop}
  (cols : ∀ (s : H38.Step) (c : Nat), allowed s c → s.card.good c = true) {p : H38.Point} (hp : p ∈ H38.points)
  {b : Int} (h : H38.Supports allowed p b) : False
'Erdos151.Order67.Certificates.H38.exclude_points' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.live_iff (r : H38.Record) (x : Nat) :
  (r, x) ∈ H38.live ↔ r ∈ H38.records ∧ r.mask.testBit x = true
'Erdos151.Order67.Certificates.H38.live_iff' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.table_size : H38.records.length = 9 ∧ H38.live.length = 83 ∧ H38.points.length = 65
'Erdos151.Order67.Certificates.H38.table_size' depends on axioms: [propext]
Erdos151.Order67.Certificates.H38.table_coverage : covers H38.live H38.points H38.joinKey = true
'Erdos151.Order67.Certificates.H38.table_coverage' depends on axioms: [propext]
Erdos151.Order67.Certificates.H38.point_for_bit {r : H38.Record} {x : Nat} (hr : r ∈ H38.records)
  (hx : r.mask.testBit x = true) : ∃ p, p ∈ H38.points ∧ H38.joinKey (r, x) p = true
'Erdos151.Order67.Certificates.H38.point_for_bit' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.exclude_of_bridge {G : Type} {eligible : G → Prop} {allowed : H38.Step → Nat → Prop}
  (cols : ∀ (s : H38.Step) (c : Nat), allowed s c → s.card.good c = true)
  (bridge : ∀ (g : G), eligible g → ∃ p, p ∈ H38.points ∧ ∃ b, H38.Supports allowed p b) (g : G) : ¬eligible g
'Erdos151.Order67.Certificates.H38.exclude_of_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.columns_checked (s : H38.Step) (c : Nat) (h : H38.enumerated s c) :
  s.card.good c = true
'Erdos151.Order67.Certificates.H38.columns_checked' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.column_count (s : H38.Step) : sumBy (fun r => ↑r.size) (H38.blocks s) = ↑s.card.count
'Erdos151.Order67.Certificates.H38.column_count' does not depend on any axioms
Erdos151.Order67.Certificates.H38.witness_listed (s : H38.Step) : H38.enumerated s s.card.witness
'Erdos151.Order67.Certificates.H38.witness_listed' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.minimum (s : H38.Step) :
  (∀ (c : Nat), H38.enumerated s c → s.card.low ≤ s.card.score c) ∧
    ∃ c, H38.enumerated s c ∧ s.card.score c = s.card.low
'Erdos151.Order67.Certificates.H38.minimum' depends on axioms: [propext, Quot.sound]
Erdos151.Order67.Certificates.H38.mixed_table_bound {b : Int}
  (h : H38.Realizes H38.mixed22 H38.mixedPoint b (H38.enumerated H38.Step.mixed)) : b ≤ -37621
'Erdos151.Order67.Certificates.H38.mixed_table_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.table_exclusion {p : H38.Point} (hp : p ∈ H38.points) {b : Int}
  (h : H38.Supports H38.enumerated p b) : False
'Erdos151.Order67.Certificates.H38.table_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos151.Order67.Certificates.H38.exclude_with_tables {G : Type} {eligible : G → Prop}
  (bridge : ∀ (g : G), eligible g → ∃ p, p ∈ H38.points ∧ ∃ b, H38.Supports H38.enumerated p b) (g : G) : ¬eligible g
'Erdos151.Order67.Certificates.H38.exclude_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
```
