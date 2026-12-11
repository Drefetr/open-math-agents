import Order67ThirteenHighTwelveNoEightAllNineExteriorTypes

/-! Selecting one of three five-spoke highs forces a path on the two other fives and the two sixes. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem eight_a_three_fives_omitted_pair
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {r u v : Fin 67}
    (hH : H.card = 13) (hB : ∀ x ∈ H, bareDegree G x = 9) (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hA : H \ H.filter (fun x => spokes G H x = 7) =
      H.filter (fun x => spokes G H x = 6) ∪ H.filter (fun x => spokes G H x = 5))
    (hT2 : (H.filter (fun x => spokes G H x = 6)).card = 2)
    (hR : H.filter (fun x => spokes G H x = 5) = {r, u, v})
    (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
    (hSH : S ⊆ H) (hInd : G.IsIndepSet S) (hS6 : S.card = 6) (hrS : r ∈ S)
    (hDef : (∑ x ∈ S, (7 - spokes G H x)) ≤ 2) (hCols : ∀ x ∈ H \ S, bareContacts G S x ≤ 2) :
    let T := H.filter (fun x => spokes G H x = 6)
    Bare G u v ∧ bareContacts G T u = 1 ∧ bareContacts G T v = 1 := by
  intro T
  let R := H.filter (fun x => spokes G H x = 5)
  let O := H \ S
  change R = {r,u,v} at hR
  change T.card = 2 at hT2
  have hrR : r ∈ R := hR.symm ▸ mem_insert_self _ _
  have huR : u ∈ R := hR.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hvR : v ∈ R := hR.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hr5 := (mem_filter.mp hrR).2
  have hδ2 : (∑ x ∈ S, (7 - spokes G H x)) = 2 := by
    have h := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hrS
    omega
  have hRNot (x : Fin 67) (hx : x ∈ R) (hxr : x ≠ r) : x ∉ S := by
    intro h
    have hx5 := (mem_filter.mp hx).2
    have hc := pair_spoke_deficit_le_sum (G := G) (H := H) h hrS hxr
    omega
  have hTNot (x : Fin 67) (hx : x ∈ T) : x ∉ S := by
    intro h
    have hx6 := (mem_filter.mp hx).2
    have hxr : x ≠ r := fun h => by rw [h] at hx6; omega
    have hc := pair_spoke_deficit_le_sum (G := G) (H := H) h hrS hxr
    omega
  have huO : u ∈ O := mem_sdiff.mpr ⟨(mem_filter.mp huR).1, hRNot u huR hru.symm⟩
  have hvO : v ∈ O := mem_sdiff.mpr ⟨(mem_filter.mp hvR).1, hRNot v hvR hrv.symm⟩
  have hTO : T ⊆ O := fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hTNot x hx⟩
  have hSat := all_nine_six_high_saturated_columns hH hB hSp hSH hInd hS6 hδ2 hCols
  have hOR2 {x : Fin 67} (hxR : x ∈ R) (hxO : x ∈ O) : bareContacts G O x = 2 := by
    obtain ⟨hxH, hx5⟩ := mem_filter.mp hxR
    have h := bareContacts_selected_add_omitted (G := G) hSH x
    change bareContacts G S x + bareContacts G O x = _ at h
    have h4 := all_nine_bare_degree_cut hB hxH
    have h2 := hSat x hxO
    omega
  have hOT1 {x : Fin 67} (hxT : x ∈ T) : bareContacts G O x = 1 := by
    obtain ⟨hxH, hx6⟩ := mem_filter.mp hxT
    have h := bareContacts_selected_add_omitted (G := G) hSH x
    change bareContacts G S x + bareContacts G O x = _ at h
    have h3 := all_nine_bare_degree_cut hB hxH
    have h2 := hSat x (hTO hxT)
    omega
  have hRow {x y : Fin 67} (hxO : x ∈ O) (hyO : y ∈ O) (hPair : ({r,u,v} : Finset _) = {r,x,y}) :
      O.filter (Bare G x) = (T ∪ {y}).filter (Bare G x) := by
    apply subset_antisymm
    · intro a ha
      obtain ⟨haO, hxa⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨?_, hxa⟩
      have ha7 := all_nine_saturated_omitted_edges_miss_a hB hSH hSat hxO haO hxa
      have hd : a ∈ H \ H.filter (fun z => spokes G H z = 7) :=
        mem_sdiff.mpr ⟨(mem_sdiff.mp haO).1, fun h => ha7 (mem_filter.mp h).2⟩
      rw [hA] at hd
      rcases mem_union.mp hd with haT | haR
      · exact mem_union_left _ haT
      · change a ∈ R at haR
        rw [hR, hPair] at haR
        simp only [mem_insert, mem_singleton] at haR
        rcases haR with e | e | e
        · exact ((mem_sdiff.mp haO).2 (e.symm ▸ hrS)).elim
        · exact (hxa.1.ne e.symm).elim
        · exact mem_union_right _ (mem_singleton.mpr e)
    · apply filter_subset_filter
      exact union_subset hTO (singleton_subset_iff.mpr hyO)
  have hUV := hRow huO hvO rfl
  have hVU := hRow hvO huO (by ext q; simp only [mem_insert, mem_singleton]; tauto)
  have hu2 := hOR2 huR huO
  have hv2 := hOR2 hvR hvO
  have hSum {x y : Fin 67} (hy : y ∈ R)
      (he : O.filter (Bare G x) = (T ∪ {y}).filter (Bare G x)) :
      bareContacts G O x = bareContacts G T x + bareContacts G {y} x := by
    have hn : y ∉ T := fun h => by have h5 := (mem_filter.mp hy).2; have h6 := (mem_filter.mp h).2; omega
    have hd : Disjoint T {y} := by simpa using hn
    have h := bareContacts_union_disjoint (G := G) hd x
    change bareContacts G O x = _
    change (O.filter (Bare G x)).card = _
    rw [he]
    exact h
  have hUs := hSum hvR hUV
  have hVs := hSum huR hVU
  have hSing (x y : Fin 67) : bareContacts G {y} x = if Bare G x y then 1 else 0 := by
    unfold bareContacts
    rw [filter_singleton]
    split <;> simp
  rw [hSing u v] at hUs
  rw [hSing v u] at hVs
  have he : Bare G u v := by
    by_contra hn
    have hn' : ¬ Bare G v u := fun h => hn (flipBare h)
    rw [if_neg hn] at hUs
    rw [if_neg hn'] at hVs
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card from by omega)
    have hUT : T.filter (Bare G u) = T := eq_of_subset_of_card_le (filter_subset _ _) (by
      change T.card ≤ bareContacts G T u
      omega)
    have hVT : T.filter (Bare G v) = T := eq_of_subset_of_card_le (filter_subset _ _) (by
      change T.card ≤ bareContacts G T v
      omega)
    have hua := (mem_filter.mp (hUT.symm ▸ ha)).2
    have hva := (mem_filter.mp (hVT.symm ▸ ha)).2
    have hs : ({u,v} : Finset _) ⊆ O.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨huO, flipBare hua⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvO, flipBare hva⟩))
    have hc := card_le_card hs
    rw [card_pair huv] at hc
    change 2 ≤ bareContacts G O a at hc
    have h1 := hOT1 ha
    omega
  rw [if_pos he] at hUs
  rw [if_pos (flipBare he)] at hVs
  exact ⟨he, by omega, by omega⟩

#print axioms eight_a_three_fives_omitted_pair
end Erdos151.Order67.RankTwelveCrossing
