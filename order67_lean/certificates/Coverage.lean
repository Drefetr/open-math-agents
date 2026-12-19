import order67_lean.certificates.Core

namespace Erdos151.Order67.Certificates

variable {G K C : Type}

/-- This checks only the supplied keys. The predicate may test a sparse mask. -/
def covers (keys : List K) (cases : List C) (hit : K → C → Bool) : Bool :=
  keys.all fun k => cases.any (hit k)

theorem covers_sound {keys : List K} {cases : List C} {hit : K → C → Bool}
    (ok : covers keys cases hit = true) {k : K} (hk : k ∈ keys) :
    ∃ c ∈ cases, hit k c = true :=
  List.any_eq_true.mp (List.all_eq_true.mp ok k hk)

/-- The graph-to-case implication must be proved independently of table checks. -/
theorem exclude_of_coverage {eligible : G → Prop} {cases : List C} {realizes : G → C → Prop}
    (bridge : ∀ g, eligible g → ∃ c ∈ cases, realizes g c)
    (exclude : ∀ c ∈ cases, ∀ g, realizes g c → False) :
    ∀ g, ¬ eligible g := by
  intro g hg
  obtain ⟨c, hc, h⟩ := bridge g hg
  exact exclude c hc g h

/-- Case-dependent systems can even have different dimensions. -/
theorem exclude_checked {eligible : G → Prop} {cases : List C} {dim : C → Nat}
    {rows : (c : C) → List (Row (dim c))} {weights : C → List Int}
    (bridge : ∀ g, eligible g → ∃ c ∈ cases, ∃ x, Feasible (rows c) x)
    (ok : cases.all (fun c => refute (rows c) (weights c)) = true) :
    ∀ g, ¬ eligible g := by
  apply exclude_of_coverage (realizes := fun _ c => ∃ x, Feasible (rows c) x) bridge
  rintro c hc _ ⟨x, hx⟩
  exact refute_sound (List.all_eq_true.mp ok c hc) hx

end Erdos151.Order67.Certificates
