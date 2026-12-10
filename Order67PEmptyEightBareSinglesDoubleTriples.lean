import Order67PEmptyEightBareSinglesDiscardedTriple
import Order67PEmptyEightBareSinglesDoubleRetention
import Order67PEmptyEightBareSinglesLowCap

/-! Each double leaf has a low witness contacting one leaf at each double centre. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_bare_singles_double_triples
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let K := (X.erase a).erase b
    let F := fun p => U.filter (Bare G p)
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b →
    bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    ∀ p ∈ K, ∀ u ∈ F p, ∀ q ∈ K, ∀ r ∈ K, p ≠ q → p ≠ r → q ≠ r →
      ∃ x ∉ H, Bare G x u ∧ ∃ v ∈ F q, Bare G x v ∧ ∃ w ∈ F r, Bare G x w := by
  intro U X K F hOne hNo ha hb hab ha1 hb1 hD p hp u hu q hq r hr hpq hpr hqr
  have hUH : U ⊆ H := filter_subset _ _
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hK (s : Fin 67) (hs : s ∈ K) : s ∈ X ∧ s ≠ a ∧ s ≠ b := by
    obtain ⟨hsb,hs'⟩ := mem_erase.mp hs
    obtain ⟨hsa,hsX⟩ := mem_erase.mp hs'
    exact ⟨hsX,hsa,hsb⟩
  have hF (s : Fin 67) (hs : s ∈ K) : (F s).card = 2 := by
    obtain ⟨hsX,hsa,hsb⟩ := hK s hs
    exact hD s hsX hsa hsb
  have hOnly (s z : Fin 67) (hs : s ∈ X) (hz : z ∈ F s) :
      ∀ t ∈ H, G.Adj z t → t = s := by
    obtain ⟨hzU,hsz⟩ := mem_filter.mp hz
    obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
    exact noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hzH hz8 (mem_sdiff.mp hs).1 (hSym hsz)
  have hKeep (s z : Fin 67) (hs : s ∈ K) (hz : z ∈ F s) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ bareContacts G (J \ H) z = 5 ∧
        (∀ x ∉ H, bareContacts G J x ≤ 2) ∧
        ∀ t ∈ K, t ≠ s → F t ⊆ J := by
    obtain ⟨hsX,hsa,hsb⟩ := hK s hs
    obtain ⟨hzU,hsz⟩ := mem_filter.mp hz
    obtain ⟨J,hJ,hsJ,_,_,ht,hRet,hCases,hBudget,hCap,_⟩ :=
      noP_eight_bare_singles_leaf_low_cap hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hOne hNo ha hb hab ha1 hb1 hD z hzU s hsX (hSym hsz)
    refine ⟨J,hJ,hRet,hCap,?_⟩
    intro t htK hts w hw
    obtain ⟨htX,hta,htb⟩ := hK t htK
    obtain ⟨hwU,htw⟩ := mem_filter.mp hw
    exact zero_pair_bare_singles_double_retention hCount hJ ht hOne hNo ha hb hab hD hzU
      (mem_inter.mpr ⟨hsJ,hsX⟩) (hSym hsz) hsa hsb hCases hBudget w hwU t htX hts hta htb (hSym htw)
  have hDF (s t : Fin 67) (hs : s ∈ X) (ht : t ∈ X) (hst : s ≠ t) :
      Disjoint (F s) (F t) := by
    apply Finset.disjoint_left.mpr
    intro z hzs hzt
    exact hst (hOnly s z hs hzs t (mem_sdiff.mp ht).1 (mem_filter.mp hzt).2.1.symm).symm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (F q).card by rw [hF q hq]; decide)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F r).card by rw [hF r hr]; decide)
  obtain ⟨J,hJ,hRet,_,hJKeep⟩ := hKeep p u hp hu
  obtain ⟨JL,_,_,hJLC,hJLKeep⟩ := hKeep r w hr hw
  obtain ⟨JM,_,_,hJMC,hJMKeep⟩ := hKeep q v hq hv
  have hpX := (hK p hp).1
  have hqX := (hK q hq).1
  have hrX := (hK r hr).1
  have hOther (z : Fin 67) (hz : z ∈ F q ∪ F r) :
      z ∈ H ∧ spokes G H z = 8 ∧ p ≠ z ∧ ¬G.Adj z p := by
    obtain ⟨s,hsX,hzs,hps⟩ : ∃ s ∈ X, z ∈ F s ∧ p ≠ s := by
      rcases mem_union.mp hz with h | h
      · exact ⟨q,hqX,h,hpq⟩
      · exact ⟨r,hrX,h,hpr⟩
    obtain ⟨hzH,hz8⟩ := mem_filter.mp (mem_filter.mp hzs).1
    exact ⟨hzH,hz8,fun he => (mem_sdiff.mp hpX).2 (he.symm ▸ (mem_filter.mp hzs).1),
      fun he => hps (hOnly s z hsX hzs p (mem_sdiff.mp hpX).1 he)⟩
  obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
  exact zero_pair_double_discarded_triple hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
    (mem_sdiff.mp hpX).1 (hSym (mem_filter.mp hu).2) hJ hRet
    (hF q hq) (hF r hr) (hDF q r hqX hrX hqr)
    (fun h => Finset.disjoint_left.mp (hDF p q hpX hqX hpq) hu h)
    (fun h => Finset.disjoint_left.mp (hDF p r hpX hrX hpr) hu h)
    (union_subset (hJKeep q hq hpq.symm) (hJKeep r hr hpr.symm)) hOther
    (hJLKeep p hp hpr hu) (hJMKeep p hp hpq hu)
    (hJLKeep q hq hqr) (hJMKeep r hr hqr.symm) hJLC hJMC

#print axioms zero_pair_bare_singles_double_triples
end Erdos151.Order67.ThirteenHighThirteen
