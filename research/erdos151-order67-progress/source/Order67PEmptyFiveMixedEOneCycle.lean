import Order67PEmptyFiveMixedEOneTopology

/-! A nonempty marked class with two internal bare neighbors fills an inactive four-cycle. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem noP_five_eone_inactive_cycle
    {G : SimpleGraph (Fin 67)} {F B : Finset (Fin 67)}
    (hF4 : F.card = 4) (hBF : B ⊆ F) (hB : B.Nonempty)
    (hTwo : ∀ x ∈ B, 2 ≤ bareContacts G B x) :
    B = F ∧ ∀ x ∈ F, bareContacts G F x = 2 := by
  have hB4 : 4 ≤ B.card := by
    obtain ⟨a,ha⟩ := hB
    obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp (show 1 < (B.filter (Bare G a)).card from hTwo a ha)
    obtain ⟨hbB,hab⟩ := mem_filter.mp hb
    obtain ⟨hcB,hac⟩ := mem_filter.mp hc
    have hPair : ∃ d ∈ B.filter (Bare G b), d ≠ a := by
      by_contra! hn
      have hh := card_le_card (show B.filter (Bare G b) ⊆ {a} from
        fun d hd => mem_singleton.mpr (hn d hd))
      rw [card_singleton] at hh
      have h := hTwo b hbB
      change bareContacts G B b ≤ 1 at hh
      omega
    obtain ⟨d,hd,hda⟩ := hPair
    obtain ⟨hdB,hbd⟩ := mem_filter.mp hd
    have hdc : d ≠ c := fun he => hab.2 ⟨c,hac.1.symm,(he ▸ hbd.1).symm⟩
    have hSub : ({a,b,c,d} : Finset (Fin 67)) ⊆ B :=
      insert_subset ha (insert_subset hbB (insert_subset hcB (singleton_subset_iff.mpr hdB)))
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hab.1.ne,hac.1.ne,hda.symm]),
      card_insert_of_notMem (by simp [hbc,hbd.1.ne]),card_pair hdc.symm] at hh
    exact hh
  have hEq : B = F := eq_of_subset_of_card_le hBF (by omega)
  have hfTwo : ∀ x ∈ F, 2 ≤ bareContacts G F x := by simpa only [hEq] using hTwo
  refine ⟨hEq,?_⟩
  intro a ha
  have hlo := hfTwo a ha
  have hhi : bareContacts G F a ≤ 2 := by
    by_contra! h
    let N := F.filter (Bare G a)
    have hN : N = F.erase a := by
      apply eq_of_subset_of_card_le
      · exact fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm,(mem_filter.mp hx).1⟩
      · rw [card_erase_of_mem ha,hF4]
        exact h
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < N.card by change 0 < bareContacts G F a; omega)
    obtain ⟨hbF,hab⟩ := mem_filter.mp hb
    have hSub : F.filter (Bare G b) ⊆ {a} := by
      intro x hx
      obtain ⟨hxF,hbx⟩ := mem_filter.mp hx
      by_cases he : x = a
      · exact mem_singleton.mpr he
      · have hax := (mem_filter.mp (show x ∈ N from hN.symm ▸ mem_erase.mpr ⟨he,hxF⟩)).2
        exact (hab.2 ⟨x,hax.1.symm,hbx.1.symm⟩).elim
    have hh := card_le_card hSub
    rw [card_singleton] at hh
    change bareContacts G F b ≤ 1 at hh
    have hb2 := hfTwo b hbF
    omega
  omega

#print axioms noP_five_eone_inactive_cycle

open Classical in
theorem noP_five_eone_cycle_opposite
    {G : SimpleGraph (Fin 67)} {F : Finset (Fin 67)}
    (hF4 : F.card = 4) (hTwo : ∀ x ∈ F, bareContacts G F x = 2)
    {a : Fin 67} (ha : a ∈ F) :
    ∃ o ∈ F.erase a,
      F.erase a = insert o (F.filter (Bare G a)) ∧ o ∉ F.filter (Bare G a) ∧
      ∀ b ∈ F.filter (Bare G a), Bare G b o := by
  let N := F.filter (Bare G a)
  let R := F.erase a
  have hN2 : N.card = 2 := hTwo a ha
  have hR3 : R.card = 3 := by rw [card_erase_of_mem ha,hF4]
  have hNR : N ⊆ R := by
    intro x hx
    obtain ⟨hxF,hax⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hax.1.ne.symm,hxF⟩
  have hRem1 : (R \ N).card = 1 := by rw [card_sdiff_of_subset hNR,hR3,hN2]
  obtain ⟨o,hoEq⟩ := card_eq_one.mp hRem1
  obtain ⟨hoR,hoN⟩ := mem_sdiff.mp (show o ∈ R \ N from hoEq.symm ▸ mem_singleton_self _)
  have hCover : R = insert o N := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hoR hNR)
    rw [card_insert_of_notMem hoN,hN2,hR3]
  refine ⟨o,hoR,hCover,hoN,?_⟩
  intro b hb
  have hbF := (mem_filter.mp hb).1
  have hab := (mem_filter.mp hb).2
  by_contra hbo
  have hSub : F.filter (Bare G b) ⊆ {a} := by
    intro x hx
    obtain ⟨hxF,hbx⟩ := mem_filter.mp hx
    by_cases hxa : x = a
    · exact mem_singleton.mpr hxa
    · have hxR : x ∈ R := mem_erase.mpr ⟨hxa,hxF⟩
      rw [hCover] at hxR
      rcases mem_insert.mp hxR with he | hxN
      · exact (hbo (he ▸ hbx)).elim
      · exact (hab.2 ⟨x,(mem_filter.mp hxN).2.1.symm,hbx.1.symm⟩).elim
  have hh := card_le_card hSub
  rw [card_singleton] at hh
  change bareContacts G F b ≤ 1 at hh
  have hb2 := hTwo b hbF
  omega

#print axioms noP_five_eone_cycle_opposite
end Erdos151.Order67.ThirteenHighThirteen
