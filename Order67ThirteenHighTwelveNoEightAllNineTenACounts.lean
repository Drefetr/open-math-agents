import Order67ThirteenHighTwelveNoEightAllNineTenATypes
import Order67ThirteenHighThirteenQEmpty

/-! Counting all omitted bare high incidences and the contribution of a single omitted vertex. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem bare_pair_from_two_internal_incidences
    {G : SimpleGraph (Fin 67)} {O : Finset (Fin 67)} {x y : Fin 67}
    (hx : x ∈ O) (hy : y ∈ O) (hxy : x ≠ y)
    (hxPos : 0 < bareContacts G O x) (hyPos : 0 < bareContacts G O y)
    (hSum : (∑ v ∈ O, bareContacts G O v) ≤ 2) :
    Bare G x y ∧ ∀ v ∈ O, ∀ w ∈ O, Bare G v w → (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
  have hx' : x ∈ O.erase y := mem_erase.mpr ⟨hxy, hx⟩
  have h₁ := sum_erase_add O (bareContacts G O) hy
  have h₂ := sum_erase_add (O.erase y) (bareContacts G O) hx'
  have hZero : (∑ v ∈ (O.erase y).erase x, bareContacts G O v) = 0 := by omega
  have hOne (v : Fin 67) (hv : v ∈ O) (hPos : 0 < bareContacts G O v) : v = x ∨ v = y := by
    by_contra! hn
    have hm : v ∈ (O.erase y).erase x := mem_erase.mpr ⟨hn.1, mem_erase.mpr ⟨hn.2, hv⟩⟩
    have h := (single_le_sum (s := (O.erase y).erase x) (f := bareContacts G O) (fun _ _ => Nat.zero_le _) hm).trans hZero.le
    omega
  have hOnly (v : Fin 67) (hv : v ∈ O) (w : Fin 67) (hw : w ∈ O) (h : Bare G v w) :
      (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
    have hvPos : 0 < bareContacts G O v := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, h⟩⟩
    have hwPos : 0 < bareContacts G O w := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, flipBare h⟩⟩
    have hne := h.1.ne
    rcases hOne v hv hvPos with e | e <;> rcases hOne w hw hwPos with e' | e' <;>
      first | exact False.elim (hne (e.trans e'.symm)) | exact Or.inl ⟨e, e'⟩ | exact Or.inr ⟨e, e'⟩
  obtain ⟨v, hv⟩ := card_pos.mp hxPos
  obtain ⟨hvO, hxv⟩ := mem_filter.mp hv
  exact ⟨((hOnly x hx v hvO hxv).resolve_right (fun h => hxy h.1)).2 ▸ hxv, hOnly⟩

open Classical in
theorem bareContacts_internal_erase_sum
    {G : SimpleGraph (Fin 67)} {O : Finset (Fin 67)} {z : Fin 67} (hz : z ∈ O) :
    (∑ v ∈ O, bareContacts G O v) =
      (∑ v ∈ O.erase z, bareContacts G (O.erase z) v) + 2 * bareContacts G O z := by
  let U := O.erase z
  have he : U ∪ {z} = O := by
    ext v
    simp only [U, mem_union, mem_erase, mem_singleton]
    constructor
    · rintro (⟨_, h⟩ | rfl)
      · exact h
      · exact hz
    · intro h
      by_cases e : v = z
      · exact Or.inr e
      · exact Or.inl ⟨e, h⟩
  have hd : Disjoint U {z} := disjoint_left.mpr fun v hv h => (mem_erase.mp hv).1 (mem_singleton.mp h)
  have hRow (v : Fin 67) : bareContacts G O v = bareContacts G U v + bareContacts G {z} v := by
    have h := bareContacts_union_disjoint (G := G) hd v
    rwa [he] at h
  have hZero : bareContacts G {z} z = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro v hv h
    exact h.1.ne (mem_singleton.mp hv).symm
  have hsum := sum_erase_add O (bareContacts G O) hz
  have hpart : (∑ v ∈ U, bareContacts G O v) = (∑ v ∈ U, bareContacts G U v) + bareContacts G O z := by
    rw [sum_congr rfl (fun v _ => hRow v), sum_add_distrib, sum_bareContacts_comm U {z}, sum_singleton,
      hRow z, hZero, add_zero]
  change (∑ v ∈ U, bareContacts G O v) + _ = _ at hsum
  change _ = (∑ v ∈ U, bareContacts G U v) + _
  omega

open Classical in
theorem bareContacts_omitted_degree_sum
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hInd : G.IsIndepSet S) (hSH : S ⊆ H) :
    (∑ v ∈ H \ S, bareContacts G (H \ S) v) + 2 * (∑ v ∈ S, bareContacts G H v) =
      ∑ v ∈ H, bareContacts G H v := by
  have he : S ∪ (H \ S) = H := union_sdiff_of_subset hSH
  have hd : Disjoint S (H \ S) := disjoint_left.mpr fun v hv h => (mem_sdiff.mp h).2 hv
  have hRow (v : Fin 67) : bareContacts G H v = bareContacts G S v + bareContacts G (H \ S) v := by
    have h := bareContacts_union_disjoint (G := G) hd v
    rwa [he] at h
  have hc := sum_sdiff (f := bareContacts G H) hSH
  have hr : (∑ v ∈ H \ S, bareContacts G H v) = (∑ v ∈ H \ S, bareContacts G S v) +
      ∑ v ∈ H \ S, bareContacts G (H \ S) v := by
    rw [show (∑ v ∈ H \ S, bareContacts G H v) = ∑ v ∈ H \ S, (bareContacts G S v + bareContacts G (H \ S) v) from
      sum_congr rfl (fun v _ => hRow v), sum_add_distrib]
  rw [hr, sum_outside_contacts hInd] at hc
  omega

open Classical in
theorem all_nine_ten_a_high_degree_sums
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {x y z : Fin 67}
    (hB : ∀ v ∈ H, bareDegree G v = 9) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hx6 : spokes G H x = 6) (hy6 : spokes G H y = 6) (hz5 : spokes G H z = 5)
    (hA10 : (H.filter (fun v => spokes G H v = 7)).card = 10)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hSH : S ⊆ H) :
    (∑ v ∈ H, bareContacts G H v) = 30 ∧
      (∑ v ∈ S, bareContacts G H v) = 2 * S.card + ∑ v ∈ S, (7 - spokes G H v) := by
  let A := H.filter (fun v => spokes G H v = 7)
  change A.card = 10 at hA10
  change H \ A = {x, y, z} at hD
  have hCut (v : Fin 67) (hv : v ∈ H) : bareContacts G H v + spokes G H v = 9 := by
    have he := (bare_row_cut (G := G) (H := H) v).1
    rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at he
  have hA20 : (∑ v ∈ A, bareContacts G H v) = 20 := by
    rw [show (∑ v ∈ A, bareContacts G H v) = ∑ _v ∈ A, (2 : ℕ) from sum_congr rfl (by
      intro v hv
      obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
      have h := hCut v hvH
      omega), sum_const, smul_eq_mul, hA10]
  constructor
  · have hxH := (mem_sdiff.mp (hD.symm ▸ mem_insert_self x {y,z})).1
    have hyH := (mem_sdiff.mp (hD.symm ▸ mem_insert_of_mem (mem_insert_self y {z}))).1
    have hzH := (mem_sdiff.mp (hD.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))).1
    have hxC := hCut x hxH
    have hyC := hCut y hyH
    have hzC := hCut z hzH
    have h := sum_sdiff (f := bareContacts G H) (filter_subset _ _ : A ⊆ H)
    rw [hD, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton, hA20] at h
    omega
  · have he : (∑ v ∈ S, bareContacts G H v) = ∑ v ∈ S, (2 + (7 - spokes G H v)) := by
      apply sum_congr rfl
      intro v hv
      have h := hCut v (hSH hv)
      have hs := hSp v (hSH hv)
      omega
    rw [he, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm S.card 2]

open Classical in
theorem ten_a_spoke_deficit_count
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {x y z : Fin 67}
    (hx6 : spokes G H x = 6) (hy6 : spokes G H y = 6) (hz5 : spokes G H z = 5)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hSH : S ⊆ H) :
    (∑ v ∈ S, (7 - spokes G H v)) =
      (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) + (if z ∈ S then 2 else 0) := by
  have he (v : Fin 67) (hv : v ∈ S) : 7 - spokes G H v =
      (if v = x then 1 else 0) + (if v = y then 1 else 0) + (if v = z then 2 else 0) := by
    by_cases hvx : v = x
    · subst v; simp [hx6, hxy, hxz]
    · by_cases hvy : v = y
      · subst v; simp [hy6, hvx, hyz]
      · by_cases hvz : v = z
        · subst v; simp [hz5, hvx, hvy]
        · have hv7 : spokes G H v = 7 := by
            by_contra hn
            have h : v ∈ ({x,y,z} : Finset _) := hD ▸ mem_sdiff.mpr ⟨hSH hv, fun h => hn (mem_filter.mp h).2⟩
            simpa [hvx, hvy, hvz] using h
          simp [hv7, hvx, hvy, hvz]
  rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']

#print axioms bareContacts_internal_erase_sum
#print axioms bareContacts_omitted_degree_sum
end Erdos151.Order67.RankTwelveCrossing
