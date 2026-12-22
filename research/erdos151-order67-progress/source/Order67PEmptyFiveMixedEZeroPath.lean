import Order67PEmptyFiveMixedEZeroRows
import Order67PEmptyFiveGradeCap

/-! Two inactive bare edges are incompatible with the zero-exceptional leaf rows. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_five_ezero_inactive_path_impossible
    {G : SimpleGraph (Fin 67)} {H U X F : Finset (Fin 67)}
    {f : Fin 67 → Fin 67}
    (hU5 : U.card = 5) (hX : X = H \ U)
    (hCover : H = U ∪ U.image f ∪ F) (hFX : F ⊆ X)
    (hSpokes : ∀ x ∈ X, spokes G H x ≤ 7)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hLeaf : ∀ u ∈ U, H.filter (G.Adj u) = {f u})
    (hFQ : Disjoint F (U.image f))
    (hRows : ∀ u ∈ U, ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      f u ∈ J ∩ X ∧ (J ∩ X).card = 3 ∧ (J ∩ F).card = 2 ∧
      27 ≤ ∑ x ∈ J ∩ X, bareDegree G x)
    {a b c : Fin 67} (hF : F = {a,b,c}) (hac : a ≠ c)
    (hab : Bare G a b) (hbc : Bare G b c) : False := by
  have haF : a ∈ F := hF.symm ▸ mem_insert_self _ _
  have hbF : b ∈ F := hF.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hcF : c ∈ F := hF.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hEnds (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJF : (J ∩ F).card = 2) :
      J ∩ F = {a,c} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxJ,hxF⟩ := mem_inter.mp hx
      have hbJ : b ∉ J := by
        intro hh
        have hSub : J ∩ F ⊆ {b} := by
          intro z hz
          obtain ⟨hzJ,hzF⟩ := mem_inter.mp hz
          rw [hF] at hzF
          simp only [mem_insert,mem_singleton] at hzF ⊢
          rcases hzF with rfl | rfl | rfl
          · exact (hJ hzJ hh hab.1.ne hab.1).elim
          · rfl
          · exact (hJ hh hzJ hbc.1.ne hbc.1).elim
        have h := card_le_card hSub
        rw [card_singleton,hJF] at h
        omega
      rw [hF] at hxF
      simp only [mem_insert,mem_singleton] at hxF ⊢
      exact hxF.elim Or.inl (fun h => h.elim (fun he => (hbJ (he ▸ hxJ)).elim) Or.inr)
    · rw [card_pair hac,hJF]
  have hAvoid (x : Fin 67) (hx : x ∈ ({a,c} : Finset (Fin 67))) (u : Fin 67) (hu : u ∈ U) :
      ¬ G.Adj x (f u) := by
    obtain ⟨J,hJ,hp,_,hJF,_⟩ := hRows u hu
    have hxJ := (mem_inter.mp (show x ∈ J ∩ F from (hEnds J hJ hJF).symm ▸ hx)).1
    intro h
    exact hJ hxJ (mem_inter.mp hp).1 h.ne h
  have hEndGrade (x : Fin 67) (hx : x ∈ ({a,c} : Finset (Fin 67))) : bareDegree G x ≤ 8 := by
    have hxF : x ∈ F := by rw [hF]; simp only [mem_insert,mem_singleton] at hx ⊢; tauto
    have hxX := hFX hxF
    have hxH := (mem_sdiff.mp (show x ∈ H \ U from hX ▸ hxX)).1
    have hSub : H.filter (Bare G x) ⊆ {b} := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      rw [hCover] at hyH
      rcases mem_union.mp hyH with hy | hyF
      · rcases mem_union.mp hy with hyU | hyQ
        · have he : x ∈ H.filter (G.Adj y) := mem_filter.mpr ⟨hxH,hxy.1.symm⟩
          rw [hLeaf y hyU] at he
          have hxQ : x ∈ U.image f := mem_image.mpr ⟨y,hyU,(mem_singleton.mp he).symm⟩
          exact (disjoint_left.mp hFQ hxF hxQ).elim
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp hyQ
          exact (hAvoid x hx u hu hxy.1).elim
      · rw [hF] at hyF
        simp only [mem_insert,mem_singleton] at hx hyF ⊢
        rcases hyF with rfl | rfl | rfl
        · rcases hx with rfl | rfl
          · exact (hxy.1.ne rfl).elim
          · exact (hxy.2 ⟨b,hbc.1,hab.1.symm⟩).elim
        · rfl
        · rcases hx with rfl | rfl
          · exact (hxy.2 ⟨b,hab.1.symm,hbc.1⟩).elim
          · exact (hxy.1.ne rfl).elim
    have h := card_le_card hSub
    rw [card_singleton] at h
    change bareContacts G H x ≤ 1 at h
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [he'] at he
    have hs := hSpokes x hxX
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨J,hJ,hp,hJX,hJF,hRaw⟩ := hRows u hu
  have hE := hEnds J hJ hJF
  have hAX : a ∈ J ∩ X := mem_inter.mpr
    ⟨(mem_inter.mp (show a ∈ J ∩ F from hE.symm ▸ mem_insert_self _ _)).1,hFX haF⟩
  have hCX : c ∈ J ∩ X := mem_inter.mpr
    ⟨(mem_inter.mp (show c ∈ J ∩ F from hE.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1,hFX hcF⟩
  have hPNe (x : Fin 67) (hx : x ∈ F) : f u ≠ x := fun he =>
    disjoint_left.mp hFQ hx (he ▸ mem_image.mpr ⟨u,hu,rfl⟩)
  have hJXEq : J ∩ X = {f u,a,c} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hp (insert_subset hAX (singleton_subset_iff.mpr hCX))
    · rw [card_insert_of_notMem (by simp [hPNe a haF,hPNe c hcF]),card_pair hac,hJX]
  have ha8 := hEndGrade a (mem_insert_self _ _)
  have hc8 := hEndGrade c (mem_insert_of_mem (mem_singleton_self _))
  have hpH := (mem_sdiff.mp (show f u ∈ H \ U from hX ▸ (mem_inter.mp hp).2)).1
  have hp10 := hGrade (f u) hpH
  rw [hJXEq,sum_insert (by simp [hPNe a haF,hPNe c hcF]),sum_pair hac] at hRaw
  omega

#print axioms noP_five_ezero_inactive_path_impossible
end Erdos151.Order67.ThirteenHighThirteen
