import Order67PEmptyFiveMixedEZeroPath
import Order67PEmptyFiveMixedEZeroNoA
import Order67PEmptyFiveMixedEZeroEdgeless
import Order67PEmptyFiveMixedEZeroSingle

/-! Empty P and five mixed hubs require an exceptional hub. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_mixed_zero_exceptional_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hNoExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 0) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  obtain ⟨f,hQX,hQ5,hF3,hLeaf,hRows⟩ :=
    noP_five_mixed_zero_exceptional_rows hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed hNoExceptional
  let Q := U.image f
  let F := X \ Q
  change Q ⊆ X at hQX
  change F.card = 3 at hF3
  have hU5 : U.card = 5 := hCount
  have hFQ : Disjoint F Q := disjoint_left.mpr (fun _ hf hq => (mem_sdiff.mp hf).2 hq)
  have hFX : F ⊆ X := sdiff_subset
  have hCover : H = U ∪ Q ∪ F := by
    ext x
    have hh := fun hx : x ∈ Q => hQX hx
    have hUH : x ∈ U → x ∈ H := fun hx => (mem_filter.mp hx).1
    simp only [F,X,mem_union,mem_sdiff] at *
    tauto
  have hS7 (x : Fin 67) (hx : x ∈ X) : spokes G H x ≤ 7 := by
    have hh := hSpokes x (mem_sdiff.mp hx).1
    have hn : spokes G H x ≠ 8 := fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    omega
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 :=
    noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have h3Eq {a b c : Fin 67} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : F = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc,hF3]
  have hPathRows (u : Fin 67) (hu : u ∈ U) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ f u ∈ J ∩ X ∧ (J ∩ X).card = 3 ∧
        (J ∩ F).card = 2 ∧ 27 ≤ ∑ x ∈ J ∩ X, bareDegree G x := by
    obtain ⟨J,hJ,_,hp,hT,hF,hRaw,_⟩ := hRows u hu
    exact ⟨J,hJ,hp,hT,hF,hRaw⟩
  have hFdeg (b : Fin 67) (hb : b ∈ F) : bareContacts G F b ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha',c,hc',hac⟩ :=
      one_lt_card.mp (show 1 < (F.filter (Bare G b)).card from h)
    obtain ⟨ha,hba⟩ := mem_filter.mp ha'
    obtain ⟨hc,hbc⟩ := mem_filter.mp hc'
    exact noP_five_ezero_inactive_path_impossible hU5 rfl hCover hFX hS7 hGrade
      (fun u hu => (hLeaf u hu).2) hFQ hPathRows
      (h3Eq ha hb hc hba.1.ne.symm hac hbc.1.ne) hac (hSym hba) hbc
  have ⟨hTopology,hInject⟩ := noP_five_mixed_zero_exceptional_topology hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hMixed hNoExceptional
  have hInj : Set.InjOn f (↑U : Set (Fin 67)) := fun u hu v hv he =>
    hInject u hu v hv (f u)
      (hQX (mem_image.mpr ⟨u,hu,rfl⟩)) (hLeaf u hu).1 (he.symm ▸ (hLeaf v hv).1)
  have hComp (u : Fin 67) (hu : u ∈ U) : ∃ C ⊆ F, C.card = 2 ∧ ∀ x ∈ C, ¬ G.Adj (f u) x := by
    obtain ⟨J,hJ,hp,_,hF,_⟩ := hPathRows u hu
    exact ⟨J ∩ F,inter_subset_right,hF,fun x hx he =>
      hJ (mem_inter.mp hp).1 (mem_inter.mp hx).1 he.ne he⟩
  have hNoA (x : Fin 67) (hx : x ∈ X) (hx7 : spokes G H x = 7) : bareDegree G x ≤ 9 := by
    have hxH := (mem_sdiff.mp hx).1
    have h10 := hGrade x hxH
    have hn : bareDegree G x ≠ 10 := fun he =>
      noP_five_ezero_no_type_a hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hQX hF3 hInj (fun u hu => ⟨(hTopology u hu).1,hLeaf u hu⟩) hComp hFdeg x hxH he hx7
    omega
  by_cases hEmpty : ∀ x ∈ F, ∀ y ∈ F, ¬ Bare G x y
  · exact noP_five_ezero_inactive_edgeless_impossible hU5 hF3 rfl hCover hFX hFQ
      hS7 hNoA hLeaf hEmpty hRows
  · push Not at hEmpty
    obtain ⟨a,ha,b,hb,hab⟩ := hEmpty
    let R := F \ {a,b}
    have hR1 : R.card = 1 := by
      rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),hF3,card_pair hab.1.ne]
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨hcF,hcne⟩ := mem_sdiff.mp hc
    have hca : c ≠ a := fun h => hcne (mem_insert.mpr (Or.inl h))
    have hcb : c ≠ b := fun h => hcne (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
    have hEq := h3Eq ha hb hcF hab.1.ne hca.symm hcb.symm
    have hcZero (z : Fin 67) (hz : z ∈ F) : ¬ Bare G c z := by
      intro hcz
      rw [hEq] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with he | he | he
      · have hcaBare : Bare G c a := he ▸ hcz
        exact hcb ((card_le_one.mp (hFdeg a ha) c (mem_filter.mpr ⟨hcF,hSym hcaBare⟩)
          b (mem_filter.mpr ⟨hb,hab⟩)))
      · have hcbBare : Bare G c b := he ▸ hcz
        exact hca ((card_le_one.mp (hFdeg b hb) c (mem_filter.mpr ⟨hcF,hSym hcbBare⟩)
          a (mem_filter.mpr ⟨ha,hSym hab⟩)))
      · exact hcz.1.ne he.symm
    apply noP_five_ezero_inactive_single_impossible hU5 rfl hCover hFX hFQ hS7 hGrade hNoA
      (fun u hu => (hLeaf u hu).2) _ hEq hab hcZero
    intro u hu
    obtain ⟨J,hJ,_,hp,hT,hF,hRaw,hBudget⟩ := hRows u hu
    exact ⟨J,hJ,hp,hT,hF,hRaw,by omega⟩

#print axioms noP_five_mixed_zero_exceptional_impossible
end Erdos151.Order67.ThirteenHighThirteen
