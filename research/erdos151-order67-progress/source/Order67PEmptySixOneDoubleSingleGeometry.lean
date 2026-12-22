import Order67PEmptySixSingleOwnership

/-! A single-center terminal chooses the opposite inactive center and retains its leaves. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_one_double_single_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u p d r : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) (hpd : Bare G p d) (hdr : d ≠ r) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let S := X.filter fun x => bareContacts G U x = 1
    let D := X.filter fun x => bareContacts G U x = 0
    S.card = 4 → A.card = 1 → p ∈ S → D = {d,r} →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      p ∈ J ∧ r ∈ J ∧ u ∉ J ∧ d ∉ J ∧ J.card = 12 ∧
      (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      J ∩ X = insert r (J ∩ S) ∧
      (∀ x ∈ U, ∀ s ∈ S, Bare G x s → Bare G s r → x ∈ J) ∧
      (∀ x ∈ U, ∀ t ∈ A, Bare G x t → x ∈ J) ∧
      ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
        ≤ 2 * (J ∩ U).card := by
  intro U X A S D hS4 hA1 hpS hD
  obtain ⟨_,hMate,_⟩ := noP_six_one_double_centers_skeleton hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hS4 hA1
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hCap : ∀ x ∈ X, bareContacts G U x ≤ 2 :=
    (noP_six_mixed_leaf_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount).2.2.1
  obtain ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hRet,hk,hBudget⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hp hup
  have hdJ : d ∉ J := fun h => hJ hpJ h hpd.1.ne hpd.1
  have hOmitted := card_sdiff_add_card_inter U J
  rw [inter_comm U J,show U.card = 6 from hCount] at hOmitted
  have hO2 : (U \ J).card ≤ 2 := by
    change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
    omega
  have hNoA (x : Fin 67) (hx : x ∈ J ∩ X) : bareContacts G U x ≠ 2 := by
    intro hx2
    have hxne : x ≠ p := by
      intro he
      have hp1 := (mem_filter.mp hpS).2
      rw [he,hp1] at hx2
      contradiction
    have hNu : u ∉ U.filter (Bare G x) := by
      intro h
      exact hxne (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes
        hAlpha hP hu hu8 hp hup x (mem_sdiff.mp (mem_inter.mp hx).2).1 (mem_filter.mp h).2.1.symm)
    have hSub : insert u (U.filter (Bare G x)) ⊆ U \ J := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_sdiff.mpr ⟨huU,huJ⟩
      · obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
        exact mem_sdiff.mpr ⟨hyU,fun h => hJ (mem_inter.mp hx).1 h hxy.1.ne hxy.1⟩
    have hh := (card_le_card hSub).trans hO2
    rw [card_insert_of_notMem hNu] at hh
    change bareContacts G U x + 1 ≤ 2 at hh
    omega
  have hNonUcard : (J ∩ X).card + (J ∩ U).card = 7 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rwa [hEq,hDiff,ht] at hPart
  have hClass (x : Fin 67) (hx : x ∈ J ∩ X) : x ∈ J ∩ S ∨ x = r := by
    obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
    have hx2 := hCap x hxX
    have hxne := hNoA x hx
    by_cases hx1 : bareContacts G U x = 1
    · exact Or.inl (mem_inter.mpr ⟨hxJ,mem_filter.mpr ⟨hxX,hx1⟩⟩)
    have hxD : x ∈ D := mem_filter.mpr ⟨hxX,by omega⟩
    rw [hD] at hxD
    rcases mem_insert.mp hxD with rfl | hh
    · exact (hdJ hxJ).elim
    · exact Or.inr (mem_singleton.mp hh)
  have hSingle := noP_six_selected_singles_own_omitted_hubs hG hNo14 hH hLow hSpokes hAlpha hP hCount hJ
  have hBound : (J ∩ S).card ≤ (U \ J).card := hSingle.1
  have hrJ : r ∈ J := by
    by_contra hn
    have hSub : J ∩ X ⊆ J ∩ S := by
      intro x hx
      rcases hClass x hx with hh | rfl
      · exact hh
      · exact (hn (mem_inter.mp hx).1).elim
    have hh := card_le_card hSub
    omega
  have hrD : r ∈ D := hD.symm ▸ (by simp)
  have hrS : r ∉ S := fun h => by
    have h1 := (mem_filter.mp h).2
    have h0 := (mem_filter.mp hrD).2
    omega
  have hSel : J ∩ X = insert r (J ∩ S) := by
    apply Subset.antisymm
    · intro x hx
      rcases hClass x hx with hs | he
      · exact mem_insert_of_mem hs
      · exact mem_insert.mpr (Or.inl he)
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hrJ,(mem_filter.mp hrD).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hEq : (J ∩ S).card = (U \ J).card := by
    rw [hSel,card_insert_of_notMem (fun h => hrS (mem_inter.mp h).2)] at hNonUcard
    omega
  refine ⟨J,hJ,hLocal,hpJ,hrJ,huJ,hdJ,hn,ht,hRet,hSel,?_,?_,hk,hBudget⟩
  · intro x hx s hs hxs hsr
    by_contra hxJ
    have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨hx,hxJ⟩
    obtain ⟨q,hq⟩ := card_pos.mp (hSingle.2 hEq x hxO)
    obtain ⟨hqS,hxq⟩ := mem_filter.mp hq
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes
      hAlpha hP hxH hx8 (mem_sdiff.mp (mem_filter.mp hs).1).1 hxs
        q (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hqS).2).1).1 hxq.1
    have hsJ : s ∈ J := he ▸ (mem_inter.mp hqS).1
    exact hJ hsJ hrJ hsr.1.ne hsr.1
  · intro x hx t ht hxt
    by_contra hxJ
    obtain ⟨q,hq⟩ := card_pos.mp (hSingle.2 hEq x (mem_sdiff.mpr ⟨hx,hxJ⟩))
    obtain ⟨hqS,hxq⟩ := mem_filter.mp hq
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hxH hx8 (mem_sdiff.mp (mem_filter.mp ht).1).1 hxt q
      (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hqS).2).1).1 hxq.1
    have htS : t ∈ S := he ▸ (mem_inter.mp hqS).2
    have h1 := (mem_filter.mp htS).2
    have h2 := (mem_filter.mp ht).2
    omega

#print axioms noP_six_one_double_single_terminal
end Erdos151.Order67.ThirteenHighThirteen
