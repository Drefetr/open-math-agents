import Order67BarePacking

/-! Removing the isolated edge on the two leaves leaves eight actual highs of bare degree two. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem leaf_core_remove_leaf_edge {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hIso : ∀ y ∈ M, ∀ z ∈ H, ¬ Bare G y z)
    (hU : (H \ M).card = 10)
    (hL : ((H \ M).filter (fun z => bareContacts G H z = 1)).card=2)
    (hD : ∀ y ∈ H \ M, bareContacts G H y=1 ∨ bareContacts G H y=2)
    {v w : Fin 67} (hv : v ∈ H \ M) (hw : w ∈ H \ M)
    (hv1 : bareContacts G H v=1) (hw1 : bareContacts G H w=1) (hb : Bare G v w) :
    let F := (H \ M).filter (fun z => bareContacts G H z=2)
    F.card=8 ∧ ∀ z ∈ F, bareContacts G F z=2 := by
  intro F
  have flipBare {a b : Fin 67} (he : Bare G a b) : Bare G b a :=
    ⟨he.1.symm, fun ⟨t,h₁,h₂⟩ => he.2 ⟨t,h₂,h₁⟩⟩
  let L := (H \ M).filter (fun z => bareContacts G H z=1)
  have hLsub : L ⊆ H \ M := filter_subset _ _
  have hLvw : ({v,w} : Finset (Fin 67)) = L := by
    apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hv,hv1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,hw1⟩)))
    simpa [L,hb.1.ne] using hL.le
  have heq : F = (H \ M) \ L := by
    ext z
    simp only [F,L,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hz,h2⟩
      exact ⟨hz,fun ht => (by omega : bareContacts G H z ≠ 1) ht.2⟩
    · rintro ⟨hz,hn⟩
      rcases hD z (mem_sdiff.mpr hz) with h1 | h2
      · exact (hn ⟨hz,h1⟩).elim
      · exact ⟨hz,h2⟩
  have hOnly {a b : Fin 67} (hd : bareContacts G H a=1) (hbH : b ∈ H) (hab : Bare G a b) :
      H.filter (Bare G a) = {b} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbH,hab⟩))
    rw [card_singleton]
    exact hd.le
  refine ⟨?_,?_⟩
  · rw [heq,card_sdiff_of_subset hLsub,hU]
    change 10-((H \ M).filter _).card=8
    omega
  intro z hz
  obtain ⟨hzU,hz2⟩ := mem_filter.mp hz
  have hzH := (mem_sdiff.mp hzU).1
  have hNe {t : Fin 67} (htH : t ∈ H) (hzt : Bare G z t) : t ∈ F := by
    have htU := mem_sdiff.mpr ⟨htH,fun ht => hIso t ht z hzH (flipBare hzt)⟩
    apply mem_filter.mpr
    refine ⟨htU,?_⟩
    rcases hD t htU with ht1 | ht2
    · have htL : t ∈ L := mem_filter.mpr ⟨htU,ht1⟩
      rw [← hLvw] at htL
      rcases mem_insert.mp htL with htv | htw
      · subst t
        have hh : z ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hzH,flipBare hzt⟩
        rw [hOnly hv1 (mem_sdiff.mp hw).1 hb,mem_singleton] at hh
        subst z
        omega
      · have htw' : t=w := mem_singleton.mp htw
        subst t
        have hh : z ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hzH,flipBare hzt⟩
        rw [hOnly hw1 (mem_sdiff.mp hv).1 (flipBare hb),mem_singleton] at hh
        subst z
        omega
    · exact ht2
  have hN : F.filter (Bare G z) = H.filter (Bare G z) := by
    ext t
    exact ⟨fun hh => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hh).1).1).1,
      (mem_filter.mp hh).2⟩,fun hh => mem_filter.mpr ⟨hNe (mem_filter.mp hh).1 (mem_filter.mp hh).2,
      (mem_filter.mp hh).2⟩⟩
  exact (congrArg card hN).trans hz2

#print axioms leaf_core_remove_leaf_edge
end Erdos151.Order67.AfterIsolation
