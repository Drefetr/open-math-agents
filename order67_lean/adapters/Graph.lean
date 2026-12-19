import order67_lean.adapters.Basic
import order67_lean.reduction.NormalForm
import Mathlib.Combinatorics.SimpleGraph.Clique
import Order67BareEdges

/-! Local formulas for the declarations behind the historical reduction imports.
They use the project's actual bare edges and bare degrees. -/

namespace Erdos151.Order67.Adapters

open scoped Classical
variable {n : ℕ}

def SafeOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

def Cap (G : SimpleGraph (Fin n)) : Prop := ∀ S, SafeOn G S → S.card ≤ 13

noncomputable def highCountOn (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun v => 6 ≤ bareDegree G v).card

def Diameter (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ w, G.Adj a w ∧ G.Adj b w

/-- The partial signing convention allows arbitrary nonedge values and positive bare edges. -/
def NoSigning (G : SimpleGraph (Fin n)) : Prop :=
  ∀ sign : Fin n → Fin n → Option Bool, (∀ a b, sign a b = sign b a) →
    (∀ a b, Bare G a b → sign a b ≠ some false) →
    (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      (Reduction.triangleHasColor sign false a b c ↔ Reduction.triangleHasColor sign true a b c)) →
    ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false

variable (G : SimpleGraph (Fin n))

theorem bare_iff (x y : Fin n) : Reduction.Bare (ofSimple G) x y ↔ Bare G x y := Iff.rfl

theorem bareDegree_eq (v : Fin n) : Reduction.bareDegree (ofSimple G) v = bareDegree G v :=
  count_eq_card (Finset.univ.filter (Bare G v)) fun i =>
    ⟨fun e => (Finset.mem_filter.mp e).2, fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ i, e⟩⟩

theorem high_iff (v : Fin n) : 6 ≤ Reduction.bareDegree (ofSimple G) v ↔ 6 ≤ bareDegree G v := by
  rw [bareDegree_eq]

theorem highCount_eq : Reduction.highCount (ofSimple G) = highCountOn G :=
  count_eq_card (Finset.univ.filter fun v => 6 ≤ bareDegree G v) fun i =>
    ⟨fun e => (high_iff G i).mpr (Finset.mem_filter.mp e).2,
      fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (high_iff G i).mp e⟩⟩

theorem safe_iff (T : Finset (Fin n)) :
    Reduction.Safe (ofSimple G) (predOf T) ↔ SafeOn G T :=
  Reduction.safe_iff _

theorem safe_collect_iff (S : Fin n → Prop) :
    SafeOn G (collect S) ↔ Reduction.Safe (ofSimple G) S := by
  rw [← safe_iff, predOf_collect]

theorem cap_iff : Reduction.Cap (ofSimple G) ↔ Cap G := by
  constructor
  · intro cap T h
    rw [← count_predOf]
    exact cap _ ((safe_iff G T).mpr h)
  · intro cap S hs
    rw [← card_collect]
    exact cap _ ((safe_collect_iff G S).mpr hs)

theorem cap_iff_no_fourteen : Cap G ↔ ¬ ∃ S, 14 ≤ S.card ∧ SafeOn G S := by
  constructor
  · rintro c ⟨S, h, s⟩
    exact Nat.not_lt_of_le (c S s) h
  · intro h S hs
    exact Nat.le_of_not_lt fun lt => h ⟨S, lt, hs⟩

theorem k4free_iff : Reduction.K4Free (ofSimple G) ↔ G.CliqueFree 4 := by
  rw [Reduction.k4free_iff]
  constructor
  · intro h T k
    exact h (predOf T) ((count_predOf T).trans k.card_eq)
      (fun _ _ hx hy => k.isClique hx hy)
  · intro h S c k
    apply h (collect S)
    exact ⟨fun _ hx _ hy => k (mem_collect.mp hx) (mem_collect.mp hy), (card_collect S).trans c⟩

theorem complete_iff : Reduction.Complete (ofSimple G) ↔ Diameter G :=
  Reduction.complete_iff

theorem noSigning_iff : Reduction.NoSigning (ofSimple G) ↔ NoSigning G :=
  Reduction.noSigning_iff

end Erdos151.Order67.Adapters
