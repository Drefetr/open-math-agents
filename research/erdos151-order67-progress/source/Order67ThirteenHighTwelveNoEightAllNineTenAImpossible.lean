import Order67ThirteenHighTwelveNoEightTenAReachability

/-! Ten seven-spoke highs contradict the high supports forced by their own probes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_ten_a_with_six_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6)
    (hA10 : (H.filter (fun v => spokes G H v = 7)).card = 10) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  obtain ⟨y, hyH, z, hzH, hxy, hxz, hyz, hy6, hz5, hD, hAdj⟩ :=
    rank_twelve_no_eight_all_nine_ten_a_types ctx hH hAlpha hSp hB hxH hx6 hA10
  let P := H.erase z
  change H \ A = {x, y, z} at hD
  have hxP : x ∈ P := mem_erase.mpr ⟨hxz, hxH⟩
  have hyP : y ∈ P := mem_erase.mpr ⟨hyz, hyH⟩
  have hzD : z ∈ H \ A := hD.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨a, ha, hza⟩ := hAdj z hzD
  obtain ⟨haH, ha7⟩ := mem_filter.mp ha
  obtain ⟨R, hRH, hRInd, hR6, _, hKeep, hRDef, hRCols⟩ :=
    rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
  have hzR : z ∈ R := hKeep (mem_filter.mpr ⟨hzH, flipBare hza⟩)
  have hEdges {S : Finset (Fin 67)} (hSH : S ⊆ H) (hInd : G.IsIndepSet S) (hS6 : S.card = 6)
      (hDef : (∑ v ∈ S, (7 - spokes G H v)) ≤ 2) (hCols : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) :=
    all_nine_ten_a_support_edges hB hSp hxH hyH hzH hx6 hy6 hz5 hA10 hD hxy hxz hyz hSH hInd hS6 hDef hCols
  obtain ⟨hxR, hyR, hBare, hR⟩ := (hEdges hRH hRInd hR6 hRDef hRCols).1 hzR
  have hRA (v : Fin 67) (hvP : v ∈ P) (hvR : v ∈ R) : v ∈ A := by
    obtain ⟨hvz, hvH⟩ := mem_erase.mp hvP
    by_contra hv
    have h : v ∈ ({x,y,z} : Finset _) := hD ▸ mem_sdiff.mpr ⟨hvH, hv⟩
    simp only [mem_insert, mem_singleton] at h
    exact h.elim (fun e => hxR (e ▸ hvR)) (fun h => h.elim (fun e => hyR (e ▸ hvR)) hvz)
  have hRef (u : Fin 67) (hu : u ∈ P) (v : Fin 67) (hv : v ∈ P) (he : bareExceptPair G x y u v) :=
    hR u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) he
  have hRefZ (v : Fin 67) (_ : v ∈ P) (he : Bare G z v) : v ∉ R :=
    fun h => hRInd hzR h he.1.ne he.1
  have hN (u : Fin 67) (hu : u ∈ P) : ∃ v ∈ P, bareExceptPair G x y u v := by
    obtain ⟨huz, huH⟩ := mem_erase.mp hu
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    rw [(bare_row_cut (G := G) (H := H) u).2, hB u huH] at hCut
    by_contra! h
    have hOnly (v : Fin 67) (hv : v ∈ H.filter (Bare G u)) : v = z ∨ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
      obtain ⟨hvH, huv⟩ := mem_filter.mp hv
      by_cases hvz : v = z
      · exact Or.inl hvz
      · exact Or.inr (by by_contra hn; exact h v (mem_erase.mpr ⟨hvz, hvH⟩) ⟨huv, hn⟩)
    by_cases hux : u = x
    · have hs : H.filter (Bare G u) ⊆ {z,y} := by
        intro v hv
        simpa [hux, hxy] using hOnly v hv
      have hc := card_le_card hs
      rw [card_pair hyz.symm] at hc
      change bareContacts G H u ≤ 2 at hc
      rw [hux] at hc
      rw [hux, hx6] at hCut
      omega
    · by_cases huy : u = y
      · have hs : H.filter (Bare G u) ⊆ {z,x} := by
          intro v hv
          simpa [huy, hxy.symm] using hOnly v hv
        have hc := card_le_card hs
        rw [card_pair hxz.symm] at hc
        change bareContacts G H u ≤ 2 at hc
        rw [huy] at hc
        rw [huy, hy6] at hCut
        omega
      · have hs : H.filter (Bare G u) ⊆ {z} := by
          intro v hv
          simpa [hux, huy] using hOnly v hv
        have hc := card_le_card hs
        rw [card_singleton] at hc
        change bareContacts G H u ≤ 1 at hc
        have h7 := hSp u huH
        omega
  apply ten_a_reachable_supports_impossible hxP hyP hBare hxR hyR hRA hRef hRefZ hN
  intro v hv
  obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
  obtain ⟨S, hSH, hSInd, hS6, hvS, _, hDef, hCols⟩ :=
    rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB hvH hv7
  have hE := hEdges hSH hSInd hS6 hDef hCols
  refine ⟨S, hvS, ?_, ?_, ?_⟩
  · intro u hu w hw he
    by_cases hzS : z ∈ S
    · exact (hE.1 hzS).2.2.2 u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) he
    · exact (hE.2 hBare hzS).2.1 u (mem_of_mem_erase hu) w (mem_of_mem_erase hw)
        (mem_erase.mp hu).1 (mem_erase.mp hw).1 he
  · intro hzS
    exact ⟨⟨(hE.1 hzS).1, (hE.1 hzS).2.1⟩, fun w _ b h => hSInd hzS h b.1.ne b.1⟩
  · intro hzS
    exact (hE.2 hBare hzS).2.2

#print axioms rank_twelve_no_eight_all_nine_ten_a_with_six_impossible
end Erdos151.Order67
