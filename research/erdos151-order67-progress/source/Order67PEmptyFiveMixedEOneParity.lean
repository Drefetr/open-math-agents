import Order67PEmptyFiveMixedEOneCycle

/-! Opposite inactive parities force two high excesses in each leaf terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem noP_five_eone_leaf_two_high_excesses
    {G : SimpleGraph (Fin 67)} {F J C : Finset (Fin 67)} {p q d e v : Fin 67}
    (hF4 : F.card = 4) (hTwo : ∀ x ∈ F, bareContacts G F x = 2)
    (hd : d ∈ F) (he : e ∈ F) (hpF : p ∉ F) (hvF : v ∉ F) (hpv : p ≠ v)
    (hpd : Bare G p d) (hpq : Bare G p q) (hqe : Bare G q e) (hqv : Bare G q v)
    (hCF : C ⊆ F) (hC2 : C.card = 2) (hdC : d ∈ C) (hCI : G.IsIndepSet C)
    (hMiss : ∀ x ∈ C, ¬ G.Adj q x)
    (hJ : G.IsIndepSet J) (hpJ : p ∈ J) (hvJ : v ∈ J) (hJF : (J ∩ F).card = 2) :
    d ∉ J ∧ q ∉ J ∧ 3 ≤ bareContacts G J d ∧ 3 ≤ bareContacts G J q := by
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  obtain ⟨o,ho,hCover,hoN,hON⟩ := noP_five_eone_cycle_opposite hF4 hTwo hd
  let N := F.filter (Bare G d)
  have hN2 : N.card = 2 := hTwo d hd
  have hNC : N ⊆ F := filter_subset _ _
  have hCO : C ⊆ {d,o} := by
    intro x hx
    by_cases hxd : x = d
    · exact mem_insert.mpr (Or.inl hxd)
    · have hxF : x ∈ F.erase d := mem_erase.mpr ⟨hxd,hCF hx⟩
      rw [hCover] at hxF
      rcases mem_insert.mp hxF with hxo | hxN
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hxo))
      · have hdx := (mem_filter.mp hxN).2.1
        exact (hCI hdC hx hdx.ne hdx).elim
  have hCE : C = {d,o} := eq_of_subset_of_card_le hCO (by rw [card_pair (ne_of_mem_erase ho).symm,hC2])
  have heC : e ∉ C := fun h => hMiss e h hqe.1
  have hed : e ≠ d := fun h => heC (h.symm ▸ hdC)
  have heN : e ∈ N := by
    have he' : e ∈ F.erase d := mem_erase.mpr ⟨hed,he⟩
    rw [hCover] at he'
    rcases mem_insert.mp he' with heo | heN
    · exact (heC (hCE.symm ▸ mem_insert.mpr (Or.inr (mem_singleton.mpr heo)))).elim
    · exact heN
  have hdJ : d ∉ J := fun h => hJ hpJ h hpd.1.ne hpd.1
  have hqJ : q ∉ J := fun h => hJ hpJ h hpq.1.ne hpq.1
  have hoJ : o ∉ J := by
    intro h
    have hSub : J ∩ F ⊆ {o} := by
      intro x hx
      obtain ⟨hxJ,hxF⟩ := mem_inter.mp hx
      have hxR : x ∈ F.erase d := mem_erase.mpr ⟨fun he => hdJ (he ▸ hxJ),hxF⟩
      rw [hCover] at hxR
      rcases mem_insert.mp hxR with he | hxN
      · exact mem_singleton.mpr he
      · have hb := (hON x hxN).1
        exact (hJ hxJ h hb.ne hb).elim
    have hh := card_le_card hSub
    rw [card_singleton,hJF] at hh
    omega
  have hJN : J ∩ F = N := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxJ,hxF⟩ := mem_inter.mp hx
      have hxR : x ∈ F.erase d := mem_erase.mpr ⟨fun he => hdJ (he ▸ hxJ),hxF⟩
      rw [hCover] at hxR
      rcases mem_insert.mp hxR with hxo | hxN
      · exact (hoJ (hxo ▸ hxJ)).elim
      · exact hxN
    · rw [hN2,hJF]
  have hDJ : insert p N ⊆ J.filter (Bare G d) :=
    insert_subset (mem_filter.mpr ⟨hpJ,hSym hpd⟩) (fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp (hJN.symm ▸ hx)).1,(mem_filter.mp hx).2⟩)
  have hd3 := card_le_card hDJ
  rw [card_insert_of_notMem (fun h => hpF (hNC h)),hN2] at hd3
  have heJ := (mem_inter.mp (show e ∈ J ∩ F from hJN.symm ▸ heN)).1
  have hQJ : ({p,e,v} : Finset (Fin 67)) ⊆ J.filter (Bare G q) :=
    insert_subset (mem_filter.mpr ⟨hpJ,hSym hpq⟩)
      (insert_subset (mem_filter.mpr ⟨heJ,hqe⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvJ,hqv⟩)))
  have hpe : p ≠ e := fun h => hpF (h.symm ▸ he)
  have hev : e ≠ v := fun h => hvF (h ▸ he)
  have hq3 := card_le_card hQJ
  rw [card_insert_of_notMem (by simp [hpe,hpv]),card_pair hev] at hq3
  exact ⟨hdJ,hqJ,hd3,hq3⟩

#print axioms noP_five_eone_leaf_two_high_excesses
end Erdos151.Order67.ThirteenHighThirteen
