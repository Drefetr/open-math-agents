import order67_lean.hall27.Ten

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

structure NineData (F : Host) (W T : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : SmallAlpha F W 4
  ht : ∀ C U : Set67, (∀ b, C b → T b) → (∀ y, U y → W y) → Independent F U →
      (∀ b y, C b → U y → ¬ F.adj b y) → count C + count U ≤ 5
  n : count T = 3
  no : ¬ ∃ y, W y ∧ 2 ≤ into F T y
  z : 12 ≤ count W

namespace NineData
variable {F : Host} {W T : Set67} (h : NineData F W T) {t y : V}
include h

theorem mask_size (tt : T t) : count (L F W t) ≤ 3 := by
  let J := fun i => T i ∧ i ≠ t
  have cov := count_cover_le (S := J) (T := fun i => i = t) (U := T)
    (fun i a => (Classical.em (i = t)).symm.imp_left (fun ne => ⟨a,ne⟩))
  rw [count_singleton,h.n] at cov
  have p := h.ht J (L F W t) (fun _ a => a.1) (fun _ a => a.1)
    (fun i j a b e => h.tf t i j ⟨a.2,e,F.symm b.2⟩)
    (fun b y u v e => u.2 (one (A := L F T y)
      (show into F T y ≤ 1 from Nat.le_of_not_lt fun m => h.no ⟨y,v.1,m⟩)
      ⟨u.1,F.symm e⟩ ⟨tt,F.symm v.2⟩))
  omega

theorem missed_small : SmallAlpha F (missed F W T) 2 := by
  intro U sub ind
  have k := h.ht T U (fun _ a => a) (fun i a => (sub i a).1)
    ind (fun i j a b => (sub j b).2 i a)
  rw [h.n] at k
  omega

theorem missed_size : 3 ≤ count (missed F W T) ∧ count (missed F W T) ≤ 5 := by
  have lo : (count W : Int) ≤ (count (missed F W T) : Int) + mass F W T := by
    unfold mass
    rw [← indicator,← indicator,← total_add]
    apply total_le
    intro i
    by_cases wi : W i
    · by_cases m : missed F W T i
      · simp [keep,wi,m]; omega
      · have pos : 0 < into F T i := by
          apply Classical.byContradiction
          intro no
          apply m
          refine ⟨wi,fun t tt e => ?_⟩
          have p : count (fun z => z = t) ≤ into F T i :=
            count_mono (fun _ eq => eq.symm ▸ And.intro tt (F.symm e))
          rw [count_singleton] at p
          omega
        simp only [keep,if_pos wi,if_neg m]
        omega
    · simp [keep,wi,missed]
  have up : mass F W T ≤ (count T : Int)*3 := by
    rw [mass_symm,← total_keep]
    apply total_le
    intro t
    by_cases tt : T t
    · simp only [keep,if_pos tt]
      exact Int.ofNat_le.mpr (h.mask_size tt)
    · simp [keep,tt]
  rw [h.n] at up
  have := h.z
  exact ⟨by omega,alpha_two h.tf _ h.missed_small⟩

theorem regular (my : missed F W T y) : count W = 12 ∧ into F W y = 4 := by
  have deg : into F W y ≤ 4 := h.alpha (L F W y) (fun _ a => a.1)
    (fun i j a b e => h.tf y i j ⟨a.2,e,F.symm b.2⟩)
  have gap := rem_count (F := F) my.1
  have lo := h.z
  by_cases u : 8 ≤ count (remSet F W y)
  · apply False.elim
    apply h.no
    obtain ⟨i,wi,rep⟩ := triple_repeat_eight_core (T := T) h.tf
      (rem_small (r := 3) my.1 h.alpha) u (by
        intro C U ct us ind avoid
        let V' := fun i => i = y ∨ U i
        have ext := h.ht C V' ct
          (fun i hi => hi.elim (fun e => e.symm ▸ my.1) (fun a => (us i a).1))
          (by
            rintro i j (rfl|p) (rfl|q)
            · exact F.loopless _
            · exact (us j q).2.2
            · exact fun e => (us i p).2.2 (F.symm e)
            · exact ind i j p q)
          (fun b i a v => v.elim (fun e => e.symm ▸ my.2 b (ct b a)) (avoid b i a))
        have more : count U < count V' :=
          count_lt (v := y) (fun _ p => .inr p) (.inl rfl) (fun a => (us y a).2.1 rfl)
        omega) h.n
    exact ⟨i,wi.1,rep⟩
  · omega

theorem twelve : count W = 12 := by
  by_cases e : ∃ y, missed F W T y
  · obtain ⟨y,my⟩ := e
    exact (h.regular my).1
  · have emp := count_empty (S := missed F W T) (fun i m => e ⟨i,m⟩)
    have := h.missed_size
    omega

end NineData
end Erdos151.Order67.LocalHall
