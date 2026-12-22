import Order67PEmptyEightOnePairLowProjection
import Order67PEmptyEightOnePairTerminal

/-! The named one-pair terminal rows yield the discarded-low contradiction. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_named_incidence
    {G : SimpleGraph (Fin 67)} {H J Jb Jc Jd : Finset (Fin 67)}
    {u p b c d : Fin 67} {f : Fin 8 → Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H)
    (hbH : b ∈ H) (hcH : c ∈ H) (hdH : d ∈ H)
    (hup : Bare G u p) (hJ : G.IsIndepSet J) (hRet : bareContacts G (J \ H) u = 5)
    (hf : Function.Injective f) (hfH : ∀ i, f i ∈ H)
    (hfU : ∀ i, f i ≠ u) (hfP : ∀ i, f i ≠ p) (hMiss : ∀ i, ¬ G.Adj p (f i))
    (hPure : ∀ x ∈ H, ∀ y, G.Adj x y → Bare G x y)
    (hSel : ∀ i ∈ ({3,4,5,6,7} : Finset (Fin 8)), f i ∈ J)
    (hCross : ∀ i ∈ ({0,1,2} : Finset (Fin 8)), 2 ≤ bareContacts G (J ∩ H) (f i))
    (hSelB : ∀ i ∈ ({0,3,6,7} : Finset (Fin 8)), f i ∈ Jb)
    (hSelC : ∀ i ∈ ({1,4,5} : Finset (Fin 8)), f i ∈ Jc)
    (hSelD : ∀ i ∈ ({2,4,5} : Finset (Fin 8)), f i ∈ Jd)
    (huB : u ∈ Jb) (huC : u ∈ Jc) (huD : u ∈ Jd)
    (hCap : ∀ x, x ≠ u → bareContacts G J x ≤ 2)
    (hCapB : ∀ x, x ≠ b → bareContacts G Jb x ≤ 2)
    (hCapC : ∀ x, x ≠ c → bareContacts G Jc x ≤ 2)
    (hCapD : ∀ x, x ≠ d → bareContacts G Jd x ≤ 2)
    (h04 : Bare G (f 0) (f 4)) (h05 : Bare G (f 0) (f 5))
    (h13 : Bare G (f 1) (f 3)) (h23 : Bare G (f 2) (f 3))
    (h16 : Bare G (f 1) (f 6)) (h27 : Bare G (f 2) (f 7)) : False := by
  let C := (lows H).filter (Bare G u)
  let D := C \ J
  have hC8 : C.card = 8 := hu8
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    have he : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp [C,lows]
      tauto
    rw [he,hC8] at hh
    change D.card + bareContacts G (J \ H) u = 8 at hh
    omega
  refine eight_one_pair_low_masks_impossible (G := G) (f := f) hD3 ?_ ?_
  · intro i
    have hEither : f i ∈ J ∨ 2 ≤ bareContacts G (J ∩ H) (f i) := by
      fin_cases i
      all_goals first | exact Or.inl (hSel _ (by decide)) | exact Or.inr (hCross _ (by decide))
    exact noP_eight_pure_witness_meets_discarded hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
      hpH hup (hfH i) (hfU i) (hfP i) (hMiss i) (hPure _ (hfH i)) hJ (hCap _ (hfU i)) hEither
  · intro x hx
    have ⟨hxC,_⟩ := mem_sdiff.mp hx
    have ⟨hxLow,hux⟩ := mem_filter.mp hxC
    have hxH := (mem_sdiff.mp hxLow).2
    have hxu : Bare G x u :=
      ⟨hux.1.symm,fun ⟨w,hw₁,hw₂⟩ => hux.2 ⟨w,hw₂,hw₁⟩⟩
    have hA := (eight_one_pair_mask_cap (G := G) (x := x) hf {3,4,5,6,7} hSel).trans
      (hCap x (fun he => hxH (he.symm ▸ huH)))
    have hB := eight_one_pair_mask_cap_add_one hf {0,3,6,7} hSelB huB hxu (fun i _ => hfU i)
    have hC := eight_one_pair_mask_cap_add_one hf {1,4,5} hSelC huC hxu (fun i _ => hfU i)
    have hD := eight_one_pair_mask_cap_add_one hf {2,4,5} hSelD huD hxu (fun i _ => hfU i)
    have hB2 := hCapB x (fun he => hxH (he.symm ▸ hbH))
    have hC2 := hCapC x (fun he => hxH (he.symm ▸ hcH))
    have hD2 := hCapD x (fun he => hxH (he.symm ▸ hdH))
    exact ⟨hA,by omega,by omega,by omega,eight_one_pair_mask_bare_pair_cap h04,
      eight_one_pair_mask_bare_pair_cap h05,eight_one_pair_mask_bare_pair_cap h13,
      eight_one_pair_mask_bare_pair_cap h23,eight_one_pair_mask_bare_pair_cap h16,
      eight_one_pair_mask_bare_pair_cap h27⟩

#print axioms noP_eight_one_pair_named_incidence
end Erdos151.Order67.ThirteenHighThirteen
