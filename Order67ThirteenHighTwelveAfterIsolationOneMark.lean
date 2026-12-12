import Order67ThirteenHighTwelveAfterIsolationOneMarkFinish

/-! The one-mark complementary-support contradiction in the ambient graph. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem one_mark_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : (H.filter fun u => spokes G H u = 8).card = 1)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) : False := by
  let U := H.filter fun u => spokes G H u = 8
  let X := H \ U
  let A := X.filter fun u => bareDegree G u = 10 ∧ spokes G H u = 6
  let B := X.filter fun u => bareDegree G u = 9 ∧ spokes G H u = 7
  have hX : X.card = 12 := by
    change (H \ U).card = 12
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 1 from hCount]
  have hA : A.Nonempty := by
    have hxU : x ∉ U := fun h => by have := (mem_filter.mp h).2; omega
    exact ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH,hxU⟩,hx10,hx6⟩⟩
  have hChoose (u : Fin 67) (hu : u ∈ A) :=
    one_mark_ten_six_support ctx hH hAlpha hIso hCount hGrade hTight
      (mem_sdiff.mp (mem_filter.mp hu).1).1 (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
  let T (u : Fin 67) : Finset (Fin 67) := if hu : u ∈ A then (hChoose u hu).choose else ∅
  have hProfiles (u : Fin 67) (hu : u ∈ A) : T u ⊆ X ∧ G.IsIndepSet (T u) ∧ u ∉ T u ∧ (T u).card = 5 ∧
      bareRow G u ∩ H ⊆ T u ∧
      (∀ y ∈ (X \ T u).erase u, bareContacts G (T u) y = 2) ∧
      (∀ y ∈ T u, (bareDegree G y = 10 ∧ spokes G H y = 6) ∨ (bareDegree G y = 9 ∧ spokes G H y = 7)) ∧
      ((T u).filter (fun y => bareDegree G y = 10)).card = 3 ∧
      ((T u).filter (fun y => bareDegree G y = 9)).card = 2 := by
    simpa only [T,dif_pos hu] using (hChoose u hu).choose_spec
  have hContact (u : Fin 67) (huH : u ∈ H) : bareContacts G X u = bareContacts G H u := by
    apply congrArg card
    apply Subset.antisymm (filter_subset_filter _ sdiff_subset) _
    intro v hv
    obtain ⟨hvH,huv⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvH,fun hvU => ?_⟩,huv⟩
    have hp : 0 < bareContacts G H v := card_pos.mpr ⟨u,mem_filter.mpr ⟨huH,flipBare huv⟩⟩
    rw [hIso v hvH (mem_filter.mp hvU).2] at hp
    exact (Nat.lt_irrefl 0) hp
  have hTS (u : Fin 67) (hu : u ∈ A) : T u ⊆ A ∪ B := by
    intro y hy
    obtain ⟨hSub,_,_,_,_,_,hType,_,_⟩ := hProfiles u hu
    rcases hType y hy with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hSub hy,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hSub hy,h⟩)
  have hB (u : Fin 67) (hu : u ∈ A) : (B ∩ T u).card = 2 := by
    obtain ⟨hSub,_,_,_,_,_,hType,_,hc⟩ := hProfiles u hu
    have he : B ∩ T u = (T u).filter (fun y => bareDegree G y = 9) := by
      ext y
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_inter.mp h).2,(mem_filter.mp (mem_inter.mp h).1).2.1⟩
      · intro h
        obtain ⟨hyT,hy9⟩ := mem_filter.mp h
        rcases hType y hyT with h | h
        · omega
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hSub hyT,h⟩,hyT⟩
    rw [he,hc]
  let s : OneMarkCut.Supports G X A B :=
    { T := T
      aSub := filter_subset _ _
      bSub := filter_subset _ _
      typesDisjoint := Finset.disjoint_left.mpr (fun u huA huB => by
        have h10 := (mem_filter.mp huA).2.1
        have h9 := (mem_filter.mp huB).2.1
        omega)
      supportSub := fun u hu => (hProfiles u hu).1
      supportTypes := hTS
      independent := fun u hu => (hProfiles u hu).2.1
      rootOut := fun u hu => (hProfiles u hu).2.2.1
      width := fun u hu => (hProfiles u hu).2.2.2.1
      countB := hB
      rootDegree := fun u hu => by
        obtain ⟨huX,h10,h6⟩ := mem_filter.mp hu
        have huH := (mem_sdiff.mp huX).1
        obtain ⟨hh,he⟩ := bare_row_cut (G := G) (H := H) u
        rw [he,h10,h6,← hContact u huH] at hh
        omega
      bDegree := fun u hu => by
        obtain ⟨huX,h9,h7⟩ := mem_filter.mp hu
        have huH := (mem_sdiff.mp huX).1
        obtain ⟨hh,he⟩ := bare_row_cut (G := G) (H := H) u
        rw [he,h9,h7,← hContact u huH] at hh
        omega
      keeps := fun u hu y hy => by
        obtain ⟨hyX,huy⟩ := mem_filter.mp hy
        exact (hProfiles u hu).2.2.2.2.1
          (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,huy⟩,(mem_sdiff.mp hyX).1⟩)
      outside := fun u hu => (hProfiles u hu).2.2.2.2.2.1 }
  exact s.impossible hX hA

#print axioms one_mark_no_ten_six
end Erdos151.Order67.AfterIsolation
