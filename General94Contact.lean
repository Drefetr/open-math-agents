import GeneralInactiveIncidence

/-!
# The two-contact and three-contact rows at cap fifteen

At least 24 target vertices, no bare edge inside the target, and
pure outside vertices with at most two contacts, except for the
full-degree triples. Each full double needs five triples as neighbours,
and each triple needs six. Thus of the twelve positions at a triple,
at most six on average remain for doubles.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

namespace CutRow

def fullPure (x : CutRow) (a : ℕ) : Prop :=
  x.live = false ∧ x.m = 0 ∧ x.b = 15 ∧ x.a = a ∧ x.q = 0

/-- The low rows need not have degree 14. The only conditions on
them are that their contribution above the offset is zero. -/
def lowOrTriple (x : CutRow) : Prop :=
  (x.r = 0 ∧ (if x.live then x.a = 0 else x.a ≤ 2)) ∨ x.fullPure 3

open scoped Classical in
theorem double_charge (x : CutRow) (form : x.lowOrTriple) :
    (if x.fullPure 2 then 10 else 0 : ℤ) - (if x.fullPure 3 then 12 else 0 : ℤ) ≤
      x.demand tripleOffset Direct15.bill 24 - x.supply tripleOffset := by
  by_cases t : x.fullPure 3
  · have d : ¬ x.fullPure 2 := by unfold fullPure at *; omega
    obtain ⟨l,m,b,a,q⟩ := t
    rw [if_neg d,if_pos (show x.fullPure 3 from ⟨l,m,b,a,q⟩)]
    simp [demand,supply,base,h,r,bareAbove,barePrice,tripleOffset,
      Direct15.bill,CutRow.d,l,m,b,a,q]
  by_cases d : x.fullPure 2
  · rw [if_neg t, if_pos d]
    obtain ⟨l,m,b,a,q⟩ := d
    simp [demand,supply,base,h,r,bareAbove,barePrice,tripleOffset,
      Direct15.bill,CutRow.d,l,m,b,a,q]
  obtain ⟨off,low⟩ := form.resolve_right t
  have zero : x.bareAbove tripleOffset = 0 := by
    simp only [bareAbove,barePrice,tripleOffset]
    split_ifs at * <;> omega
  rw [if_neg d,if_neg t,supply,off,zero]
  unfold demand
  split <;> simp

end CutRow

noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {Y : Finset (Fin n)}

def fullCount (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (a : ℕ) : ℕ :=
  (univ.filter fun v => (rowTo G Y v).fullPure a).card

theorem five_twos_le_six_threes (free : G.CliqueFree 4) (cap : graphCap G 15)
    (size : 24 ≤ Y.card) (form : ∀ v, (rowTo G Y v).lowOrTriple) :
    5 * fullCount G Y 2 ≤ 6 * fullCount G Y 3 := by
  have h := demand_le_supply Direct15.covers free cap CutRow.tripleOffset Y
  have localBound := sum_le_sum (s := univ) fun v _ =>
    (CutRow.double_charge _ (form v)).trans
      (sub_le_sub (CutRow.demand_mono (rowTo G Y v)
        CutRow.tripleOffset Direct15.bill size) le_rfl)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at localBound
  unfold fullCount
  omega

theorem histogram94_impossible (free : G.CliqueFree 4) (cap : graphCap G 15)
    (size : 24 ≤ supportSize G) (form : ∀ v, (cutRow G v).lowOrTriple)
    (two : 42 ≤ fullCount G (activeSet G) 2) (three : fullCount G (activeSet G) 3 ≤ 14) :
    False := by
  have h := five_twos_le_six_threes (Y := activeSet G) free cap size
    (fun v => (rowTo_active G v).symm ▸ form v)
  omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
