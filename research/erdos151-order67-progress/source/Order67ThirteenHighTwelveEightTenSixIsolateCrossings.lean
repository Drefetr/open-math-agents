import Order67ThirteenHighTwelveEightTenSixIsolateGroups
import Order67ThirteenHighTwelveEightTenIsolateResidualLink
import Order67ThirteenHighTwelveEightSpokesCrossing

/-! The seventh exterior vertex links the three isolate pairs and forces low crossings. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem isolate_residual_misses_family {z u v w : Fin 67}
    (hzX : z ∈ H \ eightTenHighs G H)
    (hz : z ∉ (isolateExterior G H u ∪ isolateExterior G H v) ∪ isolateExterior G H w)
    (hCover : eightTenHighs G H = (isolateGroup G H u ∪ isolateGroup G H v) ∪ isolateGroup G H w) :
    ∀ x ∈ eightTenHighs G H, ¬ Bare G z x := by
  have hMiss (x p : Fin 67) (hx : x ∈ isolateGroup G H p) (hp : z ∉ isolateExterior G H p) :
      ¬ Bare G z x := by
    intro h
    have hxQ : isolateExterior G H x = isolateExterior G H p := (mem_filter.mp hx).2
    exact hp (hxQ ▸ show z ∈ isolateExterior G H x from mem_filter.mpr ⟨hzX,flipBare h⟩)
  intro x hx
  rw [hCover] at hx
  rcases mem_union.mp hx with huv | hw
  · rcases mem_union.mp huv with hu | hv
    · exact hMiss x u hu (fun he => hz (mem_union_left _ (mem_union_left _ he)))
    · exact hMiss x v hv (fun he => hz (mem_union_left _ (mem_union_right _ he)))
  · exact hMiss x w hw (fun he => hz (mem_union_right _ he))

open Classical in
theorem isolate_group_residual_links_and_purity {u z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hu : u ∈ eightTenHighs G H) (hu0 : bareContacts G (eightTenHighs G H) u = 0)
    (hCycle : BareFourCycle G (isolateGroup G H u) (isolateExterior G H u))
    (hzX : z ∈ H \ eightTenHighs G H) (hzMiss : ∀ x ∈ eightTenHighs G H, ¬ Bare G z x) :
    ∀ x ∈ isolateExterior G H u, Bare G x z ∧ PureAt G x := by
  have hTwo (x : Fin 67) (hx : x ∈ isolateExterior G H u) :
      2 ≤ bareContacts G (eightTenHighs G H) x := by
    rw [← hCycle.left_card]
    exact card_le_card (fun y hy => mem_filter.mpr ⟨isolate_group_sub u hy,flipBare (hCycle.cross y hy x hx)⟩)
  exact rank_twelve_eight_ten_isolate_pure_residual_pair ctx hH hAlpha hu hu0 hzX
    (fun huz => hzMiss u hu (flipBare huz)) hzMiss hTwo

open Classical in
theorem isolate_cycle_crosses_other {u v z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hu : u ∈ eightTenHighs G H) (hv : v ∈ eightTenHighs G H) (K : SixIsolateProbe G H u)
    (hAll : ∀ p ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) p = 0)
    (hUV : isolateExterior G H u ≠ isolateExterior G H v)
    (hU : BareFourCycle G (isolateGroup G H u) (isolateExterior G H u))
    (hULinks : ∀ y ∈ isolateExterior G H u, Bare G y z)
    (hVLinks : ∀ y ∈ isolateExterior G H v, Bare G y z ∧ PureAt G y) :
    ∀ x ∈ isolateGroup G H v ∪ isolateExterior G H v, ∃ l ∈ bareRow G u \ H, Bare G x l := by
  let P := eightTenHighs G H
  let Q := isolateExterior G H u
  have hPH : P ⊆ H := filter_subset _ _
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp hU.right_card
  have ha : a ∈ Q := by change a ∈ isolateExterior G H u; rw [hAB]; exact mem_insert_self _ _
  have hb : b ∈ Q := by change b ∈ isolateExterior G H u; rw [hAB]; simp
  have hQH : Q ⊆ H := (SixIsolateProbe.pair_outside u).trans sdiff_subset
  have hUrow (y : Fin 67) (hy : y ∈ Q) : Bare G u y := (mem_filter.mp hy).2
  have hD := isolate_pair_cycles_disjoint K hu hv hAll hUV
  obtain ⟨huH,hu8,_⟩ := mem_filter.mp hu
  intro x hx
  have hXH : x ∈ H := (mem_union.mp hx).elim (fun h => hPH (isolate_group_sub v h))
    (fun h => (mem_sdiff.mp (SixIsolateProbe.pair_outside v h)).1)
  have hNe (y : Fin 67) (hy : y ∈ Q) : x ≠ y := fun he =>
    Finset.disjoint_left.mp hD (mem_union_right _ hy) (he ▸ hx)
  have hXmiss (y : Fin 67) (hy : y ∈ Q) : ¬ G.Adj x y := by
    intro hxy
    rcases mem_union.mp hx with h | h
    · have hxJ : x ∈ K.anchors := by
        by_contra hn
        have hxu : x ∈ isolateGroup G H u :=
          (isolate_group_complement K hu hAll).symm ▸ mem_sdiff.mpr ⟨isolate_group_sub v h,hn⟩
        exact Finset.disjoint_left.mp (isolate_group_disjoint hUV) hxu h
      exact K.indep hxJ (K.pair_selected hy) (hNe y hy) hxy
    · exact (hVLinks x h).1.2 ⟨y,hxy.symm,(hULinks y hy).1⟩
  have hPure : PureAt G x := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp (isolate_group_sub v h)
      exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
    · exact (hVLinks x h).2
  obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha huH hu8
    (hQH ha) (hQH hb) hXH hab (hNe a ha) (hNe b hb) (hUrow a ha) (hUrow b hb)
    (hXmiss a ha) (hXmiss b hb)
  exact ⟨l,hl,hPure l hxl⟩

open Classical in
theorem six_ten_all_isolates_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6)
    (hAll : ∀ p ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) p = 0) : False := by
  let P := eightTenHighs G H
  let X := H \ P
  let A := isolateGroup G H
  let R := isolateExterior G H
  have hPH : P ⊆ H := filter_subset _ _
  obtain ⟨u,hu,v,hv,w,hw,hUV,hUW,hVW,hCover⟩ := six_ten_isolate_groups_cover ctx hH hAlpha hP6 hAll
  obtain ⟨U⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha hu (hAll u hu)
  obtain ⟨V⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha hv (hAll v hv)
  obtain ⟨W⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha hw (hAll w hw)
  have hU := isolate_group_bare_cycle U hu hP6 hAll
  have hV := isolate_group_bare_cycle V hv hP6 hAll
  have hW := isolate_group_bare_cycle W hw hP6 hAll
  have hX7 : X.card = 7 := by
    change (H \ P).card = 7
    rw [card_sdiff_of_subset hPH,hH,hP6]
  have hRsub (x : Fin 67) : R x ⊆ X := SixIsolateProbe.pair_outside x
  have hUnion : ((R u ∪ R v) ∪ R w).card ≤ 6 := by
    have h1 := card_union_le (R u) (R v)
    have h2 := card_union_le (R u ∪ R v) (R w)
    have hu2 : (R u).card = 2 := hU.right_card
    have hv2 : (R v).card = 2 := hV.right_card
    have hw2 : (R w).card = 2 := hW.right_card
    omega
  have hPos : 0 < (X \ ((R u ∪ R v) ∪ R w)).card := by
    rw [card_sdiff_of_subset (union_subset (union_subset (hRsub u) (hRsub v)) (hRsub w)),hX7]
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hPos
  obtain ⟨hzX,hzOut⟩ := mem_sdiff.mp hz
  have hzMiss := isolate_residual_misses_family hzX hzOut hCover
  have hUL := isolate_group_residual_links_and_purity ctx hH hAlpha hu (hAll u hu) hU hzX hzMiss
  have hVL := isolate_group_residual_links_and_purity ctx hH hAlpha hv (hAll v hv) hV hzX hzMiss
  have hWL := isolate_group_residual_links_and_purity ctx hH hAlpha hw (hAll w hw) hW hzX hzMiss
  have hHigh (p : Fin 67) : A p ∪ R p ⊆ H :=
    union_subset ((isolate_group_sub p).trans hPH) ((hRsub p).trans sdiff_subset)
  have huA : u ∈ A u := mem_filter.mpr ⟨hu,rfl⟩
  have hvA : v ∈ A v := mem_filter.mpr ⟨hv,rfl⟩
  refine rank_twelve_eight_ten_two_pair_cycles_impossible ctx huA hvA
    (mem_filter.mp hu).2.1 (mem_filter.mp hv).2.1 U.six_exclusive V.six_exclusive hU hV hW
    (hHigh u) (hHigh v) (hHigh w)
    (isolate_pair_cycles_disjoint U hu hv hAll hUV)
    (isolate_pair_cycles_disjoint U hu hw hAll hUW)
    (isolate_pair_cycles_disjoint V hv hw hAll hVW) ?_ ?_
  · intro x hx
    exact (mem_union.mp hx).elim
      (isolate_cycle_crosses_other ctx hH hAlpha hu hv U hAll hUV (hU) (fun y hy => (hUL y hy).1) hVL x)
      (isolate_cycle_crosses_other ctx hH hAlpha hu hw U hAll hUW (hU) (fun y hy => (hUL y hy).1) hWL x)
  · intro x hx
    exact (mem_union.mp hx).elim
      (isolate_cycle_crosses_other ctx hH hAlpha hv hu V hAll hUV.symm (hV) (fun y hy => (hVL y hy).1) hUL x)
      (isolate_cycle_crosses_other ctx hH hAlpha hv hw V hAll hVW (hV) (fun y hy => (hVL y hy).1) hWL x)

#print axioms six_ten_all_isolates_impossible
end Erdos151.Order67.RankTwelveCrossing
