import order67_lean.floor125.Survival
import order67_lean.floor125.Aggregate
import order67_lean.floor125.Numeric
import order67_lean.floor125.Switch

/-! A conditional discharge of the individual order-27 interface.
Graph representation, finite projection and local geometric obligations
are separate. The case T > M never calls the switching lemma. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41

/-- Enumerate the actual labelled links before iterative matching.
An admissible permutation can sort the raw integers. -/
def Places (joint : Bool) (raw : Rows) : Prop :=
  ∀ Q, K4Free Q → Minimal Q → AllCaps40 Q → Screens joint Q →
    ∀ x, support Q x → ∃ r, raw (degree Q x) r ∧ r.Perm ((tickets joint Q x).map pack)

/-- In the preliminary offer check only the larger centres consult
the degree-eight and degree-nine rows. A full reverse offer suffices
both before demand is known and after it has been computed. -/
def initialOffers (rows : Rows) : Rows := fun d r =>
  rows d r ∧ ∀ t ∈ r.map unpack, 10 ≤ d → t.b < 2 →
    ∃ s, rows (8 + t.b) s ∧ ∃ u ∈ s.map unpack, ExactMatch (d-8) t u

theorem initial_survival {Q : Host} {joint : Bool} {rows : Rows}
    (lo : MinEight Q) (bal : Balanced joint Q) (real : Realised rows joint Q) :
    Realised (initialOffers rows) joint Q := by
  intro x hx
  obtain ⟨r,⟨mem,rev⟩,perm⟩ := survives lo bal real 1 x hx
  exact ⟨r,⟨mem,fun t ht _ _ => rev t ht⟩,perm⟩

/-- The remaining finite inclusions after three reverse-offer passes.
The d=12 case asks only for membership, with no payment assumption. -/
structure Census (joint : Bool) (raw : Rows) : Prop where
  twelve : ∀ r, iterate raw 3 12 r → r ∈ twelves joint
  smaller : ∀ d r, iterate raw 3 d r → d ≠ 12 →
    ∀ i : Mode, i.joint = joint → Projected i d r

def Enumeration (joint : Bool) : Prop :=
  ∃ raw, Places joint raw ∧ Census joint (initialOffers raw)

open Switch in
def Reversals (Q : Host) : Prop :=
  (∀ a, Fits Q a → OddCycles Q a) →
    ∃ two : Choice → Set67, ∀ a, Fits Q a →
      (∀ d, Fits Q d → ¬ count (two d) < count (two a)) → ∃ c, Local Q two a c

/-- Only the difficult orders and budgets require local input.
The hypotheses here are for an individual Q, regardless of other cores. -/
structure GraphInputs (G : Host) : Prop where
  private40 : ∀ Q, Witness G Q → order Q = 27 → edges Q ≤ 124 → Private40 G Q
  prescription : ∀ Q, Witness G Q → order Q = 27 → edges Q ≤ 124 →
    AllCaps40 Q → Failure65 Q
  path : ∀ Q, Witness G Q → order Q = 27 → edges Q = 124 →
    AllCaps40 Q → RemainderInput Q
  reversals : ∀ Q, Witness G Q → order Q = 27 → edges Q = 124 →
    triangles Q = edges Q → AllCaps40 Q → Reversals Q

variable {Q G : Host}

theorem realised {raw : Rows} {joint : Bool} (k : K4Free Q) (m : Minimal Q)
    (caps : AllCaps40 Q) (tests : Screens joint Q) (place : Places joint raw) :
    Realised raw joint Q := by
  intro x hx
  obtain ⟨r,mem,p⟩ := place Q k m caps tests x hx
  have perm := p.map unpack
  rw [row_roundtrip joint k m (fun z hz => (caps z hz).range.2) x] at perm
  exact ⟨r,mem,perm⟩

theorem certified (i : Mode) {raw : Rows} (cert : Census i.joint raw) (d r)
    (mem : iterate raw 3 d r) : rowScore i (schedule i) d r ≤ -100 := by
  by_cases hd : d = 12
  · subst d
    exact twelve_bound i (cert.twelve r mem)
  · exact projected_bound (cert.smaller d r mem hd i rfl)

theorem impossible (i : Mode) (k : K4Free Q) (m : Minimal Q)
    (n : order Q = 27) (caps : AllCaps40 Q) (tests : Screens i.joint Q)
    (tables : Enumeration i.joint) (branch : Applies i (edges Q) (triangles Q) (lights Q)) :
    False := by
  obtain ⟨raw,place,cert⟩ := tables
  have lo : MinEight Q := fun x h => (caps x h).range.1
  have placed := initial_survival lo tests.reverse (realised k m caps tests place)
  exact eliminate (i := i) (k := 3) (schedule i) m n lo
    tests.reverse placed branch (certified i cert)

/-- Round 14 needs neither Path17 nor a switch input. -/
theorem floor124 (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (failure : Failure65 Q) (tables : Enumeration false) :
    124 ≤ edges Q := by
  apply Int.le_of_not_gt
  intro lt
  have small : edges Q ≤ 123 := by omega
  exact impossible .early k m n caps (screens (joint := false) k m n caps failure (by simp) small) tables small

theorem strict124 (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (tests : Screens true Q) (tables : Enumeration true)
    (e : edges Q = 124) (t : edges Q < triangles Q) : False :=
  impossible .strict k m n caps tests tables ⟨e,t⟩

theorem equal124 (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (tests : Screens true Q) (tables : Enumeration true)
    (e : edges Q = 124) (t : triangles Q = edges Q) (stars : Reversals Q) : False := by
  have hi (x) : degree Q x ≤ 12 := by
    by_cases hx : support Q x
    · exact (caps x hx).range.2
    · simp [isolated hx]
  obtain a|b := light_gap (lights := lights Q) m n e t
    ⟨rfl,k,fun x hx => (caps x hx).range.1,hi,stars⟩
  · exact impossible .few k m n caps tests tables ⟨e,a⟩
  · exact impossible .many k m n caps tests tables ⟨e,b⟩

theorem branch_split (M : Int) : ¬ 125 ≤ M ↔ M ≤ 123 ∨ M = 124 := by omega

theorem individual (h4 : K4Free G) (cap : Cap G) (h : 33 ≤ highCount G)
    (data : GraphInputs G) (early : Enumeration false) (late : Enumeration true)
    (w : Witness G Q) (n : order Q = 27) : 125 ≤ edges Q := by
  apply Classical.byContradiction
  intro no
  have small : edges Q ≤ 124 := by omega
  have k := h4.mono (w.1.trans (marked_sub G))
  have caps := caps40 h4 cap h w n (data.private40 Q w n small)
  have fail := data.prescription Q w n small caps
  rcases (branch_split _).mp no with lt|e
  · have := floor124 k w.2 n caps fail early
    omega
  · have tests := screens (joint := true) k w.2 n caps fail
      (fun _ => data.path Q w n e caps) (Int.le_of_eq e)
    have rank := (rank_iff Q).mp (triangle_rank w.2)
    by_cases strict : edges Q < triangles Q
    · exact strict124 k w.2 n caps tests late e strict
    · have eq : triangles Q = edges Q := by omega
      exact equal124 k w.2 n caps tests late e eq (data.reversals Q w n e eq caps)

/-- The hypothesis need only supply data at the actual viable high counts.
The upper endpoint is proved here using the support of Q. -/
def HostInput (G : Host) : Prop :=
  K4Free G → Cap G → (∀ v, degree G v ≤ 13) → 33 ≤ highCount G → highCount G ≤ 40 →
    GraphInputs G

theorem floor125 (host : HostInput G) (early : Enumeration false) (late : Enumeration true) :
    Exterior41.Floor125 G := by
  intro h4 cap deg h _ Q w n
  have := order_add_high h4 cap w
  exact individual h4 cap h (host h4 cap deg h (by omega)) early late w n

/-- This is the only step using the two separate downstream fields. -/
theorem exclude (h4 : K4Free G) (cap : Cap G) (diam : Complete G)
    (h : 33 ≤ highCount G) (host : HostInput G)
    (early : Enumeration false) (late : Enumeration true)
    (hall : Hall27 G) (hist : Histogram27 G) (w : Witness G Q) (n : order Q = 27) : False :=
  exclude27 h4 cap diam h (floor125 host early late) hall hist w n

end Erdos151.Order67.Floor125
