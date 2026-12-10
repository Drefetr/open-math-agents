import Order67PEmptyFiveMixedEOneCycle

/-! The inactive cycle has four distinct active attachments. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_five_eone_cycle_attachments
    {G : SimpleGraph (Fin 67)} {H F Q : Finset (Fin 67)}
    (hF4 : F.card = 4) (hQ4 : Q.card = 4) (hFQ : Disjoint F Q)
    (hFH : F ⊆ H)
    (hTwo : ∀ x ∈ F, bareContacts G F x = 2)
    (hARows : ∀ a ∈ F, ∃ (p : Fin 67) (J : Finset (Fin 67)),
      p ∈ Q ∧ Bare G a p ∧ bareDegree G p = 10 ∧ spokes G H p = 7 ∧
      G.IsIndepSet J ∧ p ∈ J ∧ F.filter (Bare G a) ⊆ J ∧
      ∀ y ∈ H, y ∉ J → y ≠ a → bareContacts G J y ≤ 2) :
    ∃ g : Fin 67 → Fin 67, Set.InjOn g (↑F : Set (Fin 67)) ∧ F.image g = Q ∧
      ∀ a ∈ F, g a ∈ Q ∧ bareDegree G (g a) = 10 ∧ spokes G H (g a) = 7 ∧
        F.filter (Bare G (g a)) = {a} := by
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hOne (a : Fin 67) (ha : a ∈ F) :
      ∃ p ∈ Q, bareDegree G p = 10 ∧ spokes G H p = 7 ∧ F.filter (Bare G p) = {a} := by
    obtain ⟨p,J,hpQ,hap,hp10,hp7,hJ,hpJ,hNJ,hCap⟩ := hARows a ha
    obtain ⟨o,ho,hEq,hoN,hON⟩ := noP_five_eone_cycle_opposite hF4 hTwo ha
    obtain ⟨hoa,hoF⟩ := mem_erase.mp ho
    refine ⟨p,hpQ,hp10,hp7,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxF,hpx⟩ := mem_filter.mp hx
      by_cases hxa : x = a
      · exact mem_singleton.mpr hxa
      · have hxF' : x ∈ F.erase a := mem_erase.mpr ⟨hxa,hxF⟩
        rw [hEq] at hxF'
        rcases mem_insert.mp hxF' with he | hxN
        · have hpo : Bare G p o := he ▸ hpx
          have hoJ : o ∉ J := fun h => hJ hpJ h hpo.1.ne hpo.1
          let N := F.filter (Bare G a)
          have hpN : p ∉ N := fun h => disjoint_left.mp hFQ (mem_filter.mp h).1 hpQ
          have hSub : insert p N ⊆ J.filter (Bare G o) := by
            apply insert_subset (mem_filter.mpr ⟨hpJ,hSym hpo⟩)
            intro y hy
            exact mem_filter.mpr ⟨hNJ hy,hSym (hON y hy)⟩
          have hh := card_le_card hSub
          rw [card_insert_of_notMem hpN,show N.card = 2 from hTwo a ha] at hh
          change 3 ≤ bareContacts G J o at hh
          have hcap := hCap o (hFH hoF) hoJ hoa
          omega
        · exact (hJ hpJ (hNJ hxN) hpx.1.ne hpx.1).elim
    · rintro hx
      rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨ha,hSym hap⟩
  let g (a : Fin 67) := if ha : a ∈ F then Classical.choose (hOne a ha) else a
  have hg (a : Fin 67) (ha : a ∈ F) :
      g a ∈ Q ∧ bareDegree G (g a) = 10 ∧ spokes G H (g a) = 7 ∧
        F.filter (Bare G (g a)) = {a} := by
    simpa only [g,dif_pos ha] using Classical.choose_spec (hOne a ha)
  have hgInj : Set.InjOn g (↑F : Set (Fin 67)) := by
    intro a ha b hb he
    have hA := (hg a ha).2.2.2
    have hB := (hg b hb).2.2.2
    rw [he,hB] at hA
    have h : a ∈ ({a} : Finset (Fin 67)) := mem_singleton_self _
    rw [←hA] at h
    exact mem_singleton.mp h
  refine ⟨g,hgInj,?_,hg⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (hg a ha).1
  · rw [card_image_of_injOn hgInj,hF4,hQ4]

#print axioms noP_five_eone_cycle_attachments
end Erdos151.Order67.ThirteenHighThirteen
