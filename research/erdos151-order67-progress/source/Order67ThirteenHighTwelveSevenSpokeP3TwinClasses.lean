import Order67ThirteenHighTwelveSevenSpokeP3SingletonTerminal
import Order67ThirteenHighTwelveEightTenSixIsolateProbes

/-! Four isolates with these pair constraints split into two classes of size two. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem two_double_fibres_of_four {V K : Type*} [DecidableEq V] [DecidableEq K]
    (A : Finset V) (R : V → K) (hA : A.card = 4)
    (hCap : ∀ x ∈ A, (A.filter (fun y => R y = R x)).card ≤ 2)
    (hSame : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ R x = R y)
    (hSolo : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (∀ z ∈ A, z ≠ x → R z ≠ R x) → (∀ z ∈ A, z ≠ y → R z ≠ R y) → False) :
    ∃ u ∈ A, ∃ v ∈ A, R u ≠ R v ∧
      (A.filter (fun y => R y = R u)).card = 2 ∧
      (A.filter (fun y => R y = R v)).card = 2 ∧
      A = A.filter (fun y => R y = R u) ∪ A.filter (fun y => R y = R v) := by
  obtain ⟨u,hu,w,hw,huw,he⟩ := hSame
  let C (x : V) := A.filter (fun y => R y = R x)
  have huC : u ∈ C u := mem_filter.mpr ⟨hu,rfl⟩
  have hwC : w ∈ C u := mem_filter.mpr ⟨hw,he.symm⟩
  have hUW : ({u,w} : Finset V).card = 2 := by
    rw [card_insert_of_notMem (fun h => huw (mem_singleton.mp h)),card_singleton]
  have hCeq : ({u,w} : Finset V) = C u := eq_of_subset_of_card_le
    (insert_subset huC (singleton_subset_iff.mpr hwC)) (by rw [hUW]; exact hCap u hu)
  have hU2 : (C u).card = 2 := hCeq ▸ hUW
  let T := A \ C u
  have hT : T.card = 2 := by
    change (A \ C u).card = 2
    rw [card_sdiff_of_subset (filter_subset _ _),hA,hU2]
  obtain ⟨v,z,hvz,hVZ⟩ := card_eq_two.mp hT
  have hvT : v ∈ T := hVZ.symm ▸ mem_insert_self _ _
  have hzT : z ∈ T := hVZ.symm ▸ mem_insert_of_mem (mem_singleton_self z)
  obtain ⟨hv,hvc⟩ := mem_sdiff.mp hvT
  obtain ⟨hz,hzc⟩ := mem_sdiff.mp hzT
  have hvu : R v ≠ R u := fun h => hvc (mem_filter.mpr ⟨hv,h⟩)
  have hzu : R z ≠ R u := fun h => hzc (mem_filter.mpr ⟨hz,h⟩)
  have hvzR : R v = R z := by
    by_contra hn
    apply hSolo v hv z hz hvz
    · intro x hx hxv hxR
      have hxT : x ∈ T := mem_sdiff.mpr ⟨hx,fun h => hvu (hxR.symm.trans (mem_filter.mp h).2)⟩
      rw [hVZ,mem_insert,mem_singleton] at hxT
      exact hxT.elim hxv (fun h => hn (hxR.symm.trans (congrArg R h)))
    · intro x hx hxz hxR
      have hxT : x ∈ T := mem_sdiff.mpr ⟨hx,fun h => hzu (hxR.symm.trans (mem_filter.mp h).2)⟩
      rw [hVZ,mem_insert,mem_singleton] at hxT
      exact hxT.elim (fun h => hn ((congrArg R h).symm.trans hxR)) hxz
  have hTC : T = C v := by
    apply eq_of_subset_of_card_le _ (hT.symm ▸ hCap v hv)
    rw [hVZ]
    exact insert_subset (mem_filter.mpr ⟨hv,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,hvzR.symm⟩))
  have hCover : A = C u ∪ T := (union_sdiff_of_subset (show C u ⊆ A from filter_subset _ _)).symm
  refine ⟨u,hu,v,hv,hvu.symm,hU2,?_,?_⟩
  · change (C v).card = 2
    rw [← hTC,hT]
  · change A = C u ∪ C v
    rw [← hTC]
    exact hCover

open Classical in
noncomputable def sevenTenP3IsolateClass
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ} (F : SevenTenP3Frame G H k)
    (u : Fin 67) : Finset (Fin 67) :=
  (univ.map F.isolates).filter (fun x => isolateExterior G H x = isolateExterior G H u)

open Classical in
theorem seven_ten_p3_two_isolate_classes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k) :
    ∃ u ∈ univ.map F.isolates, ∃ v ∈ univ.map F.isolates,
      isolateExterior G H u ≠ isolateExterior G H v ∧
      (sevenTenP3IsolateClass F u).card = 2 ∧ (sevenTenP3IsolateClass F v).card = 2 ∧
      univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v := by
  let A := univ.map F.isolates
  let R := isolateExterior G H
  apply two_double_fibres_of_four A R F.isolates_card
  · intro x hx
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    exact seven_ten_p3_isolate_pair_class_card_le_two ctx hH hAlpha F p
  · by_contra! hn
    apply seven_ten_p3_four_distinct_isolate_pairs_impossible ctx hH hAlpha F
    intro p q hpq
    have hp : F.isolates p ∈ A := mem_map.mpr ⟨p,mem_univ _,rfl⟩
    have hq : F.isolates q ∈ A := mem_map.mpr ⟨q,mem_univ _,rfl⟩
    exact hn (F.isolates p) hp (F.isolates q) hq (fun he => hpq (congrArg Subtype.val (F.isolates.injective he)))
  · intro u hu v hv huv hU hV
    obtain ⟨p,_,rfl⟩ := mem_map.mp hu
    obtain ⟨q,_,rfl⟩ := mem_map.mp hv
    apply seven_ten_p3_two_singleton_pair_classes_impossible ctx hH hAlpha F p q
      (fun he => huv (congrArg F.isolates (Subtype.ext he)))
    · intro r hr he
      exact hU (F.isolates r) (mem_map.mpr ⟨r,mem_univ _,rfl⟩)
        (fun h => hr (congrArg Subtype.val (F.isolates.injective h))) he.symm
    · intro r hr he
      exact hV (F.isolates r) (mem_map.mpr ⟨r,mem_univ _,rfl⟩)
        (fun h => hr (congrArg Subtype.val (F.isolates.injective h))) he.symm

#print axioms seven_ten_p3_two_isolate_classes
end Erdos151.Order67.RankTwelveCrossing
