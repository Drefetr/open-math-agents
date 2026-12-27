import LiveCharge

/-! Crossing edges when the trigger is included on the layer side. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section
variable {n : ℕ} {Q : SimpleGraph (Fin n)} {L R : Finset (Fin n)}

private theorem after_vertex (free : Q.CliqueFree 4) (m : Minimal Q)
    (apart : ∀ ⦃u⦄, u ∈ L → u ∈ R → False) (cover : ∀ u, u ∈ L ∨ u ∈ R)
    (hl : ∃ i ∈ L, i ∈ sites Q) (hr : ∃ j ∈ R, j ∈ sites Q)
    (small : cutMass Q L R < 8) (i) (hi : i ∈ L) :
    5 + into Q R i ≤ cutMass Q L R := by
  have split : cutMass Q (L.erase i) R + into Q R i = cutMass Q L R :=
    sum_erase_add _ _ hi
  have left : ∃ j ∈ L.erase i, j ∈ sites Q := by
    by_contra! none
    obtain ⟨j,hj,sj⟩ := hl
    have : j = i := by_contra fun ne => none j (mem_erase.mpr ⟨ne,hj⟩) sj
    subst j
    have sub : Q.neighborFinset i ⊆ R.filter (Q.Adj i) := by
      intro a ha
      have e := (mem_neighborFinset _ _ _).mp ha
      exact mem_filter.mpr ⟨(cover a).resolve_left fun al =>
        none a (mem_erase.mpr ⟨e.ne.symm,al⟩) (mem_sites.mpr ⟨i,e.symm⟩), e⟩
    have le := card_le_card sub
    rw [card_neighborFinset_eq_degree] at le
    have := Order27.minimum free m sj
    have nn : 0 ≤ cutMass Q (L.erase i) R := sum_nonneg fun _ _ => into_nonneg ..
    rw [into_card] at split
    omega
  have five := Five.witness_five free m (notMem_erase i L) (apart hi)
    (fun _ h => apart (mem_erase.mp h).2)
    (by intro u; have := cover u; simp only [mem_erase]; tauto) left hr
  have bound : 5 ≤ cutMass Q (L.erase i) R := by
    rw [cutMass_card]
    exact_mod_cast five
  omega

/-- A crossing has two triangles. The two other crossing edges are
    distinct, so the two crossing degrees sum to at least four. -/
private theorem two_ends (m : Minimal Q) (cover : ∀ u, u ∈ L ∨ u ∈ R)
    {i j} (hi : i ∈ L) (hj : j ∈ R) (ij : Q.Adj i j) :
    4 ≤ into Q L j + into Q R i := by
  obtain ⟨v,hv,w,hw,ne,jv,jw⟩ := two_iff.mp (two_link m i j ((mem_neighborFinset _ _ _).mpr ij))
  have iv := (mem_neighborFinset _ _ _).mp hv
  have iw := (mem_neighborFinset _ _ _).mp hw
  have sub : ({i,j,v,w} : Finset (Fin n)) ⊆ L.filter (Q.Adj j) ∪ R.filter (Q.Adj i) := by
    have tri (a) (ia : Q.Adj i a) (ja : Q.Adj j a) :
        a ∈ L.filter (Q.Adj j) ∪ R.filter (Q.Adj i) := by
      rcases cover a with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h,ja⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,ia⟩)
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ij.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,ij⟩)
    · exact tri _ iv jv
    · exact tri _ iw jw
  have h := (card_le_card sub).trans (card_union_le ..)
  simp [ij.ne,iv.ne,iw.ne,jv.ne,jw.ne,ne] at h
  rw [into_card,into_card]
  omega

/-- Every bipartition meeting both sides of a minimal witness has at
    least eight crossing edges. Below eight each crossing degree is
    at most two. Two triangles then force every positive degree to
    equal two, ruling out seven by parity. -/
theorem witness_eight (free : Q.CliqueFree 4) (m : Minimal Q)
    (apart : ∀ ⦃u⦄, u ∈ L → u ∈ R → False) (cover : ∀ u, u ∈ L ∨ u ∈ R)
    (hl : ∃ i ∈ L, i ∈ sites Q) (hr : ∃ j ∈ R, j ∈ sites Q) :
    8 ≤ cutMass Q L R := by
  by_contra! small
  have left := after_vertex free m apart cover hl hr small
  have right := after_vertex free m (fun _ a b => apart b a) (fun u => (cover u).symm)
    hr hl (by rw [cross_comm]; exact small)
  have even : cutMass Q L R =
      2 * ∑ i ∈ L, if into Q R i = 0 then (0:ℤ) else 1 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    split
    · omega
    · rename_i nz
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (R.filter (Q.Adj i)).card by
        rw [into_card] at nz; omega)
      obtain ⟨jr,ij⟩ := mem_filter.mp hj
      have := left i hi
      have h := right j jr
      rw [cross_comm] at h
      have := two_ends m cover hi jr ij
      omega
  obtain ⟨i,hi,_⟩ := hl
  have := left i hi
  have := into_nonneg Q R i
  by_cases h : ∀ a ∈ L, into Q R a = 0
  · have z : cutMass Q L R = 0 := sum_eq_zero h
    omega
  push Not at h
  obtain ⟨a,ha,nz⟩ := h
  have := left a ha
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (R.filter (Q.Adj a)).card by
    rw [into_card] at nz; omega)
  obtain ⟨jr,aj⟩ := mem_filter.mp hj
  have h := right j jr
  rw [cross_comm] at h
  have := two_ends m cover ha jr aj
  omega

#print axioms witness_eight
end
end Erdos151.Adaptive.Component
