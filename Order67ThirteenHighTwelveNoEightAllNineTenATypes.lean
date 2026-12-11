import Order67ThirteenHighTwelveNoEightAllNinePureProbe
import Order67BareContactParity

/-! The three non-A highs at the ten-A count have bare high degrees three, three, and four. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_ten_a_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6)
    (hA10 : (H.filter (fun v => spokes G H v = 7)).card = 10) :
    let A := H.filter (fun v => spokes G H v = 7)
    ∃ y ∈ H, ∃ z ∈ H, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ spokes G H y = 6 ∧ spokes G H z = 5 ∧
      H \ A = {x, y, z} ∧ (∀ v ∈ H \ A, ∃ a ∈ A, Bare G v a) := by
  intro A
  let D := H \ A
  change A.card = 10 at hA10
  have hAH : A ⊆ H := filter_subset _ _
  have hD3 : D.card = 3 := by change (H \ A).card = 3; rw [card_sdiff_of_subset hAH, hH, hA10]
  have hxA : x ∉ A := fun h => by have hh := (mem_filter.mp h).2; omega
  have hxD : x ∈ D := mem_sdiff.mpr ⟨hxH, hxA⟩
  have hCut (v : Fin 67) (hv : v ∈ H) : bareContacts G H v + spokes G H v = 9 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at h
  have hAdj (v : Fin 67) (hv : v ∈ D) : ∃ a ∈ A, Bare G v a := by
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    have h6 : spokes G H v ≤ 6 := by
      have h := hSp v hvH
      by_contra! hn
      exact hvA (mem_filter.mpr ⟨hvH, by omega⟩)
    have hc := hCut v hvH
    by_contra! hn
    have hs : H.filter (Bare G v) ⊆ D.erase v := by
      intro w hw
      obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨hvw.1.ne.symm, mem_sdiff.mpr ⟨hwH, fun hwA => hn w hwA hvw⟩⟩
    have hh := card_le_card hs
    rw [card_erase_of_mem hv, hD3] at hh
    change bareContacts G H v ≤ 2 at hh
    omega
  have hDSp (v : Fin 67) (hv : v ∈ D) : 5 ≤ spokes G H v ∧ spokes G H v ≤ 6 := by
    obtain ⟨a, ha, hva⟩ := hAdj v hv
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, _, _, _, _, hKeep, hDef, _⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    have hvS := hKeep (mem_filter.mpr ⟨hvH, flipBare hva⟩)
    have h := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hvS
    have hn : spokes G H v ≠ 7 := fun e => hvA (mem_filter.mpr ⟨hvH, e⟩)
    have h7 := hSp v hvH
    omega
  obtain ⟨y, z, hyz, hPair⟩ := card_eq_two.mp (show (D.erase x).card = 2 from by rw [card_erase_of_mem hxD, hD3])
  have hyE : y ∈ D.erase x := hPair.symm ▸ mem_insert_self _ _
  have hzE : z ∈ D.erase x := hPair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hyx, hyD⟩ := mem_erase.mp hyE
  obtain ⟨hzx, hzD⟩ := mem_erase.mp hzE
  have hDxyz : D = {x, y, z} := by rw [← hPair, insert_erase hxD]
  have hyH := (mem_sdiff.mp hyD).1
  have hzH := (mem_sdiff.mp hzD).1
  have hyCut := hCut y hyH
  have hzCut := hCut z hzH
  have hxCut := hCut x hxH
  have hyR := hDSp y hyD
  have hzR := hDSp z hzD
  have hA20 : (∑ v ∈ A, bareContacts G H v) = 20 := by
    rw [show (∑ v ∈ A, bareContacts G H v) = ∑ _v ∈ A, (2 : ℕ) from sum_congr rfl (by
      intro v hv
      obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
      have h := hCut v hvH
      omega), sum_const, smul_eq_mul, hA10]
  have hSum := sum_sdiff (f := bareContacts G H) hAH
  change (∑ v ∈ D, bareContacts G H v) + _ = _ at hSum
  rw [hDxyz, sum_insert (by simp [hyx.symm, hzx.symm]), sum_insert (by simp [hyz]), sum_singleton, hA20] at hSum
  obtain ⟨k, hk⟩ := even_sum_bareContacts_self (G := G) H
  by_cases hy6 : spokes G H y = 6
  · exact ⟨y, hyH, z, hzH, hyx.symm, hzx.symm, hyz, hy6, by omega, hDxyz, hAdj⟩
  · have hSwap : ({x, y, z} : Finset _) = {x, z, y} := by ext v; simp only [mem_insert, mem_singleton]; tauto
    exact ⟨z, hzH, y, hyH, hzx.symm, hyx.symm, hyz.symm, by omega, by omega, hDxyz.trans hSwap, hAdj⟩

#print axioms rank_twelve_no_eight_all_nine_ten_a_types
end Erdos151.Order67
