import Order67ThirteenHighTwelveNoEightAllNineTenACounts

/-! The high support cuts every edge away from the degree-four high and the six-spoke pair. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open ThirteenHighThirteen (bareContacts_union_disjoint)

def bareExceptPair (G : SimpleGraph (Fin 67)) (x y u v : Fin 67) : Prop :=
  Bare G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

open Classical in
theorem all_nine_ten_a_support_edges
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {x y z : Fin 67}
    (hB : ∀ v ∈ H, bareDegree G v = 9) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hxH : x ∈ H) (hyH : y ∈ H) (hzH : z ∈ H)
    (hx6 : spokes G H x = 6) (hy6 : spokes G H y = 6) (hz5 : spokes G H z = 5)
    (hA10 : (H.filter (fun v => spokes G H v = 7)).card = 10)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hSH : S ⊆ H) (hSInd : G.IsIndepSet S) (hS6 : S.card = 6)
    (hDef : (∑ v ∈ S, (7 - spokes G H v)) ≤ 2)
    (hCols : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) :
    (z ∈ S → x ∉ S ∧ y ∉ S ∧ Bare G x y ∧
      ∀ u ∈ H, ∀ v ∈ H, bareExceptPair G x y u v → (u ∈ S ↔ v ∉ S)) ∧
    (Bare G x y → z ∉ S → bareContacts G S z = 2 ∧
      (∀ u ∈ H, ∀ v ∈ H, u ≠ z → v ≠ z → bareExceptPair G x y u v → (u ∈ S ↔ v ∉ S)) ∧
      (x ∈ S → Bare G y z) ∧ (y ∈ S → Bare G x z)) := by
  let O := H \ S
  let U := O.erase z
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have hDefEq : δ = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) + (if z ∈ S then 2 else 0) :=
    ten_a_spoke_deficit_count hx6 hy6 hz5 hD hxy hxz hyz hSH
  change δ ≤ 2 at hDef
  obtain ⟨hH30, hDsum⟩ := all_nine_ten_a_high_degree_sums hB hSp hx6 hy6 hz5 hA10 hD hxy hxz hyz hSH
  have hInt := bareContacts_omitted_degree_sum hSInd hSH
  rw [hH30, hDsum, hS6] at hInt
  change (∑ v ∈ O, bareContacts G O v) + 2 * (2 * 6 + δ) = 30 at hInt
  have hCut (v : Fin 67) (hv : v ∈ H) : bareContacts G H v + spokes G H v = 9 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at h
  have hx3 : bareContacts G H x = 3 := by have h := hCut x hxH; omega
  have hy3 : bareContacts G H y = 3 := by have h := hCut y hyH; omega
  have hz4 : bareContacts G H z = 4 := by have h := hCut z hzH; omega
  have hd : Disjoint S O := disjoint_left.mpr fun v hv h => (mem_sdiff.mp h).2 hv
  have hUnion : S ∪ O = H := union_sdiff_of_subset hSH
  have hRow (v : Fin 67) : bareContacts G H v = bareContacts G S v + bareContacts G O v := by
    have hc := bareContacts_union_disjoint (G := G) hd v
    rwa [hUnion] at hc
  have hOutside (u : Fin 67) (hu : u ∈ H) (huS : u ∉ S) : u ∈ O := mem_sdiff.mpr ⟨hu, huS⟩
  have hCross (u v : Fin 67) (hu : u ∈ H) (hv : v ∈ H) (huv : Bare G u v)
      (hNo : u ∈ O → v ∈ O → False) : u ∈ S ↔ v ∉ S := by
    exact ⟨fun huS hvS => hSInd huS hvS huv.1.ne huv.1,
      fun hvS => by by_contra huS; exact hNo (hOutside u hu huS) (hOutside v hv hvS)⟩
  constructor
  · intro hz
    have hxS : x ∉ S := by intro h; rw [if_pos hz, if_pos h] at hDefEq; omega
    have hyS : y ∉ S := by intro h; rw [if_pos hz, if_pos h] at hDefEq; omega
    have hδ2 : δ = 2 := by rw [hDefEq, if_pos hz, if_neg hxS, if_neg hyS]
    have hxO := hOutside x hxH hxS
    have hyO := hOutside y hyH hyS
    have hxCols := hCols x hxO
    have hyCols := hCols y hyO
    have hxPos : 0 < bareContacts G O x := by have h := hRow x; omega
    have hyPos : 0 < bareContacts G O y := by have h := hRow y; omega
    have hSum : (∑ v ∈ O, bareContacts G O v) ≤ 2 := by omega
    obtain ⟨he, heOnly⟩ := bare_pair_from_two_internal_incidences hxO hyO hxy hxPos hyPos hSum
    exact ⟨hxS, hyS, he, fun u hu v hv huv =>
      hCross u v hu hv huv.1 (fun huO hvO => huv.2 (heOnly u huO v hvO huv.1))⟩
  · intro he hzS
    have hzO := hOutside z hzH hzS
    have hzCols := hCols z hzO
    have hzRow := hRow z
    have hZinternal : 2 ≤ bareContacts G O z := by omega
    have hSplit := bareContacts_internal_erase_sum (G := G) hzO
    change (∑ v ∈ O, bareContacts G O v) = (∑ v ∈ U, bareContacts G U v) + 2 * bareContacts G O z at hSplit
    have hVanish (v : Fin 67) (hv : v ∈ U) (hSum : (∑ v ∈ U, bareContacts G U v) = 0) :
        bareContacts G U v = 0 := by
      have h := single_le_sum (s := U) (f := bareContacts G U) (fun _ _ => Nat.zero_le _) hv
      omega
    have hUVanish (hδ : δ = 1) : (∑ v ∈ U, bareContacts G U v) = 0 := by omega
    have hNeighbourZ (v : Fin 67) (hv : v ∈ U) (hδ : δ = 1) (hv3 : bareContacts G H v = 3) : Bare G v z := by
      have hvO := (mem_erase.mp hv).2
      have hvCols := hCols v hvO
      have hvRow := hRow v
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (O.filter (Bare G v)).card from by
        change 0 < bareContacts G O v; omega)
      obtain ⟨hwO, hvw⟩ := mem_filter.mp hw
      have hwz : w = z := by
        by_contra hn
        have hp : 0 < bareContacts G U v := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hn, hwO⟩, hvw⟩⟩
        have h0 := hVanish v hv (hUVanish hδ)
        omega
      exact hwz ▸ hvw
    have hCrossNone (hδ : δ = 1) :
        ∀ u ∈ H, ∀ v ∈ H, u ≠ z → v ≠ z → bareExceptPair G x y u v → (u ∈ S ↔ v ∉ S) := by
      intro u hu v hv huz hvz huv
      apply hCross u v hu hv huv.1
      intro huO hvO
      have huU : u ∈ U := mem_erase.mpr ⟨huz, huO⟩
      have hvU : v ∈ U := mem_erase.mpr ⟨hvz, hvO⟩
      have hp : 0 < bareContacts G U u := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvU, huv.1⟩⟩
      have h0 := hVanish u huU (hUVanish hδ)
      omega
    by_cases hxS : x ∈ S
    · have hyS : y ∉ S := fun h => hSInd hxS h he.1.ne he.1
      have hδ : δ = 1 := by rw [hDefEq, if_pos hxS, if_neg hyS, if_neg hzS]
      exact ⟨by omega, hCrossNone hδ, fun _ => hNeighbourZ y (mem_erase.mpr ⟨hyz, hOutside y hyH hyS⟩) hδ hy3,
        fun h => (hyS h).elim⟩
    · by_cases hyS : y ∈ S
      · have hδ : δ = 1 := by rw [hDefEq, if_neg hxS, if_pos hyS, if_neg hzS]
        exact ⟨by omega, hCrossNone hδ, fun h => (hxS h).elim,
          fun _ => hNeighbourZ x (mem_erase.mpr ⟨hxz, hOutside x hxH hxS⟩) hδ hx3⟩
      · have hδ : δ = 0 := by rw [hDefEq, if_neg hxS, if_neg hyS, if_neg hzS]
        have hxU : x ∈ U := mem_erase.mpr ⟨hxz, hOutside x hxH hxS⟩
        have hyU : y ∈ U := mem_erase.mpr ⟨hyz, hOutside y hyH hyS⟩
        have hxPos : 0 < bareContacts G U x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hyU, he⟩⟩
        have hyPos : 0 < bareContacts G U y := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxU, flipBare he⟩⟩
        have hlower : 2 ≤ ∑ v ∈ U, bareContacts G U v := by
          have h := sum_le_sum_of_subset_of_nonneg (s := ({x,y} : Finset _)) (t := U)
            (f := bareContacts G U) (insert_subset hxU (singleton_subset_iff.mpr hyU)) (fun _ _ _ => Nat.zero_le _)
          rw [sum_insert (by simp [hxy]), sum_singleton] at h
          omega
        obtain ⟨_, hOnly⟩ := bare_pair_from_two_internal_incidences hxU hyU hxy hxPos hyPos (by omega)
        exact ⟨by omega, fun u hu v hv huz hvz huv => hCross u v hu hv huv.1 (fun huO hvO =>
          huv.2 (hOnly u (mem_erase.mpr ⟨huz, huO⟩) v (mem_erase.mpr ⟨hvz, hvO⟩) huv.1)),
          fun h => (hxS h).elim, fun h => (hyS h).elim⟩

#print axioms all_nine_ten_a_support_edges
end Erdos151.Order67.RankTwelveCrossing
