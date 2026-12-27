import EarlierLoss

namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Marked contacts from live members of U into deletions yet to come. -/
def pending (G : SimpleGraph (Fin n)) (U F P : Finset (Fin n)) :=
  cutMass (markedGraph G) (U ∩ liveSet G P) (P \ F)

/-- The drop consists of all currently paid contacts to U, plus the
    contacts of the extinguished layer with strictly later deletions. -/
theorem pending_drop (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) {F : Finset (Fin n)}
    (hx : x ∈ P \ F) :
    let H := markedGraph G
    let K := layer G U P x
    into H (U ∩ liveSet G P) x + cutMass H K ((P \ F).erase x) =
      pending G U F P - pending G U F (P.erase x) := by
  intro H K
  let R := (P \ F).erase x
  let A := U ∩ liveSet G P
  have er : R = P.erase x \ F := by ext; simp [R]; tauto
  have split : cutMass H K R + pending G U F (P.erase x) = cutMass H A R := by
    unfold pending
    rw [← er]
    exact layer_partition G U P x (into H R)
  have rest : cutMass H A R + into H A x = pending G U F P := by
    unfold pending
    rw [cross_comm H A R,cross_comm (markedGraph G) _ (P \ F)]
    exact sum_erase_add (P \ F) (into H A) hx
  change into H A x + cutMass H K R = _
  omega

theorem delayed_split (G : SimpleGraph (Fin n)) (U P : Finset (Fin n)) (x : Fin n) :
    let H := markedGraph G
    into H (layer G U P x) x + into H (U ∩ liveSet G (P.erase x)) x =
      into H (U ∩ liveSet G P) x :=
  layer_partition G U P x (incidence (markedGraph G) x)

theorem missed_survivors (u : Survivors G T z U) (sub : T ⊆ P) (x : Fin n) :
    let H := markedGraph G
    into H U x - into H (U ∩ liveSet G P) x ≤ missed G P x := by
  intro H
  let S := liveSet G P
  have on : U ⊆ P ∩ activeSet G := u.sub.trans
    (inter_subset_inter ((erase_subset ..).trans sub) Subset.rfl)
  have first : into H (U \ S) x + into H (U ∩ S) x = into H U x := by
    rw [show U \ S = U \ (U ∩ S) by ext; simp]
    exact sum_sdiff inter_subset_left
  have second : into H ((P ∩ activeSet G) \ S) x + into H S x =
      into H (P ∩ activeSet G) x := sum_sdiff live_in_active
  have le := into_mono H (sdiff_subset_sdiff on (Subset.rfl (s:=S))) x
  change into H U x - into H (U ∩ S) x ≤ into H (P ∩ activeSet G) x - into H S x
  omega

/-- A future crossing will be missed. In particular no delayed paid
    contact is counted again as an extra crossing of its later layer. -/
theorem future_contacts (s : Series C q β G T z D univ k p) (u : Survivors G T z U) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let K x := layer G U (D x) x
    let A x := U ∩ liveSet G ((D x).erase x)
    let B x := ((D x) \ T.erase z).erase x
    let J := ∑ x ∈ R, cutMass H (K x) (B x)
    (∑ x ∈ R, into H (K x) x) + (∑ x ∈ R, into H (A x) x) + J = cutMass H U R ∧
      J ≤ ∑ x ∈ R, missed G (D x) x := by
  intro H R K A B J
  have step (x) (hx : x ∈ R) :
      into H (U ∩ liveSet G (D x)) x + cutMass H (K x) (B x) =
      pending G U (T.erase z) (D x) - pending G U (T.erase z) ((D x).erase x) :=
    pending_drop G U (mem_sdiff.mpr ⟨(s.chosen hx).2.mem,(mem_sdiff.mp hx).2⟩)
  have exactSum := sum_congr rfl step
  rw [sum_add_distrib,telescope s] at exactSum
  have top : pending G U (T.erase z) univ = cutMass H U R := by
    rw [pending,root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)]
  have bot : pending G U (T.erase z) (T.erase z) = 0 := by
    simp [pending,cutMass,into]
  rw [top,bot,sub_zero] at exactSum
  constructor
  · rw [← sum_add_distrib]
    exact (congrArg (· + J) (sum_congr rfl fun x _ => delayed_split G U (D x) x)).trans exactSum
  have slack : cutMass H U R - (∑ x ∈ R, into H (U ∩ liveSet G (D x)) x) ≤
      ∑ x ∈ R, missed G (D x) x := by
    rw [cross_comm,cutMass,← sum_sub_distrib]
    exact sum_le_sum fun x hx => missed_survivors u (s.chosen hx).1 x
  unfold J
  omega

#print axioms pending_drop
#print axioms future_contacts
end
end Erdos151.Adaptive.Component
