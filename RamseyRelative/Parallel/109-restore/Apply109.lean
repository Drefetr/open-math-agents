import FromReturn109
import Surplus109

/-! End-to-end tests on one induced remainder. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.DegreeThree (Apart)
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap

variable {V I : Type} {G : Graph V} {R : V → Prop} {d : Enumeration V} {C : Nat}

/-- Exactly the mandatory extra deletions, excluding the roots. -/
def shared (G : Graph V) (R : V → Prop) (v : I → V) (x : V) :=
  R x ∧ ¬ image v allV x ∧ ∃ i j, i ≠ j ∧ G.adj (v i) x ∧ G.adj (v j) x

def canonical {v : I → V} (inj : Function.Injective v) (a : SafeIn G R (image v allV)) :
    Rows G R I where
  T x := R x ∧ ¬ image v allV x ∧ ¬ shared G R v x
  keep _ h := h.1
  root := v
  inj := inj
  out i h := h.2.1 ⟨i, trivial, rfl⟩
  safe := a
  unique i j _ h ix jx := Classical.byContradiction fun ne =>
    h.2.2 ⟨h.1, h.2.1, i, j, ne, ix, jx⟩

theorem canonical_X {v : I → V} (inj : Function.Injective v) (a : SafeIn G R (image v allV)) :
    (canonical inj a).X = shared G R v := by
  funext x
  apply propext
  constructor
  · rintro ⟨rx, off⟩
    exact Classical.byContradiction fun no =>
      off (.inl ⟨rx, fun h => off (.inr h), no⟩)
  · exact fun h => ⟨h.1, fun z => z.elim (fun t => t.2.2 h) h.2.1⟩

/-- A three-rank return at loss fourteen forces three shared exterior
labels for every safe four-set. -/
theorem three_shared (k : K4Free G) (ord : d.card allV = M C + 1)
    (hc : 4 ≤ C) (sm : Smaller C) (c : CapIn G d R (C-3)) (cost : loss d R = 14)
    {v : Fin 4 → V} (inj : Function.Injective v) (a : SafeIn G R (image v allV)) :
    3 ≤ d.card (shared G R v) := by
  rw [← canonical_X inj a]
  exact (canonical inj a).loss_fourteen k ord hc c sm cost

open Erdos151.RamseyRelative.Tips79 (Record Cover Ends Rem)

def pairR (G : Graph V) (x y : V) (H F J : V → Prop) (z : V) :=
  Rem G.adj (Ends x y) H z ∧ ¬ F z ∧ ¬ J z

/-- Same joint hit, both covers, same four roots. No remainder cap
or marking-transfer premise is needed. -/
theorem pair_obstruction (k : K4Free G) (ord : d.card allV = M C + 1)
    (hc : 4 ≤ C) (sm : Smaller C) (mn : Minimum G d C)
    {x y : V} {H F J : V → Prop} (edge : MarkedIn G allV x y)
    (dis : Apart (Ends x y) H)
    (hit : ∀ W, Record G.adj (Ends x y) W → d.card W = C+1 → ∃ z, W z ∧ H z)
    (fx : Cover G.adj x (Rem G.adj (Ends x y) H) F)
    (jy : Cover G.adj y (Rem G.adj (Ends x y) H) J)
    (D : Rows G (pairR G x y H F J) (Fin 4)) :
    let cost := loss d (pairR G x y H F J) + d.card D.X
    11 ≤ cost ∧ (cost ≤ 12 → D.lost d + 5 * (12-cost) ≤ 2 * D.sigma d (indices 4)) := by
  have cap : CapIn G d (pairR G x y H F J) (C-2) :=
    pair_rem_cap (by omega) edge dis hit fx jy
  have bound := D.one_rank (indices 4) k ord hc cap sm
  rw [card_indices] at bound
  exact ⟨bound, D.surplus_test fourProfile k ord cap (by omega) mn⟩

#check canonical_X
#print axioms canonical_X
#check three_shared
#print axioms three_shared
#check pair_obstruction
#print axioms pair_obstruction
end Erdos151.Restore109
