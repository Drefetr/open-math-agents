import Order67ThirteenHighTwelveEightTenSixIsolateProbes
import Order67ThirteenHighTwelveEightTenCycleLows

/-! Six isolated family highs would form three disjoint four-cycles. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def isolateGroup (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u : Fin 67) : Finset (Fin 67) :=
  (eightTenHighs G H).filter (fun v => isolateExterior G H v = isolateExterior G H u)

theorem isolate_group_sub (u : Fin 67) : isolateGroup G H u ⊆ eightTenHighs G H := filter_subset _ _

open Classical in
theorem isolate_group_complement {u : Fin 67} (f : SixIsolateProbe G H u)
    (hu : u ∈ eightTenHighs G H)
    (hAll : ∀ v ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) v = 0) :
    isolateGroup G H u = eightTenHighs G H \ f.anchors := by
  ext v
  change (v ∈ (eightTenHighs G H).filter (fun x => isolateExterior G H x = isolateExterior G H u)) ↔ _
  rw [mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨hv,fun h => ((f.selected_iff_pair_different hu hv (hAll u hu) (hAll v hv)).mp h) he.symm⟩
  · rintro ⟨hv,hn⟩
    exact ⟨hv,((f.pair_cases hu hv (hAll u hu) (hAll v hv)).2 hn).symm⟩

open Classical in
theorem isolate_group_bare_cycle {u : Fin 67} (f : SixIsolateProbe G H u)
    (hu : u ∈ eightTenHighs G H) (hP6 : (eightTenHighs G H).card = 6)
    (hAll : ∀ v ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) v = 0) :
    BareFourCycle G (isolateGroup G H u) (isolateExterior G H u) := by
  refine ⟨?_,rank_twelve_eight_ten_isolate_neighbor_pair_card hu (hAll u hu),?_,?_⟩
  · rw [isolate_group_complement f hu hAll,f.complement_card hP6]
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (SixIsolateProbe.pair_outside u hy)).2 (isolate_group_sub u hx)
  · intro v hv x hx
    have hvEq := (mem_filter.mp hv).2
    exact (mem_filter.mp (show x ∈ isolateExterior G H v from hvEq.symm ▸ hx)).2

open Classical in
theorem isolate_group_disjoint {u v : Fin 67}
    (hne : isolateExterior G H u ≠ isolateExterior G H v) :
    Disjoint (isolateGroup G H u) (isolateGroup G H v) :=
  Finset.disjoint_left.mpr fun _ hx hy => hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

open Classical in
theorem isolate_pair_cycles_disjoint {u v : Fin 67} (f : SixIsolateProbe G H u)
    (hu : u ∈ eightTenHighs G H) (hv : v ∈ eightTenHighs G H)
    (hAll : ∀ w ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) w = 0)
    (hne : isolateExterior G H u ≠ isolateExterior G H v) :
    Disjoint (isolateGroup G H u ∪ isolateExterior G H u) (isolateGroup G H v ∪ isolateExterior G H v) := by
  have hV := (f.selected_iff_pair_different hu hv (hAll _ hu) (hAll _ hv)).mpr hne
  have hE := (f.pair_cases hu hv (hAll _ hu) (hAll _ hv)).1 hV
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact Finset.disjoint_left.mp (isolate_group_disjoint hne) hx hy
  · exact (mem_sdiff.mp (SixIsolateProbe.pair_outside v hy)).2 (isolate_group_sub u hx)
  · exact (mem_sdiff.mp (SixIsolateProbe.pair_outside u hx)).2 (isolate_group_sub v hy)
  · exact Finset.disjoint_left.mp hE hx hy

open Classical in
theorem six_ten_isolate_groups_cover
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6)
    (hAll : ∀ w ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) w = 0) :
    ∃ u ∈ eightTenHighs G H, ∃ v ∈ eightTenHighs G H, ∃ w ∈ eightTenHighs G H,
      isolateExterior G H u ≠ isolateExterior G H v ∧
      isolateExterior G H u ≠ isolateExterior G H w ∧
      isolateExterior G H v ≠ isolateExterior G H w ∧
      eightTenHighs G H = (isolateGroup G H u ∪ isolateGroup G H v) ∪ isolateGroup G H w := by
  let P := eightTenHighs G H
  let A := isolateGroup G H
  let E := isolateExterior G H
  have hCount (x : Fin 67) (hx : x ∈ P) : (A x).card = 2 := by
    obtain ⟨f⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha hx (hAll x hx)
    exact (isolate_group_bare_cycle f hx hP6 hAll).left_card
  have hSub (x : Fin 67) : A x ⊆ P := isolate_group_sub x
  have hP : P.card = 6 := hP6
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card from by simp [hP])
  have hPosV : 0 < (P \ A u).card := by
    rw [card_sdiff_of_subset (hSub u),hP,hCount u hu]
    decide
  obtain ⟨v,hvW⟩ := card_pos.mp hPosV
  obtain ⟨hv,hvA⟩ := mem_sdiff.mp hvW
  have hUV : E u ≠ E v := fun h => hvA (mem_filter.mpr ⟨hv,h.symm⟩)
  have hFour : (A u ∪ A v).card = 4 := by
    rw [card_union_of_disjoint (isolate_group_disjoint hUV),hCount u hu,hCount v hv]
  have hPosW : 0 < (P \ (A u ∪ A v)).card := by
    rw [card_sdiff_of_subset (union_subset (hSub u) (hSub v)),hP,hFour]
    decide
  obtain ⟨w,hwW⟩ := card_pos.mp hPosW
  obtain ⟨hw,hwA⟩ := mem_sdiff.mp hwW
  have hUW : E u ≠ E w := fun h => hwA (mem_union_left _ (mem_filter.mpr ⟨hw,h.symm⟩))
  have hVW : E v ≠ E w := fun h => hwA (mem_union_right _ (mem_filter.mpr ⟨hw,h.symm⟩))
  have hDisj : Disjoint (A u ∪ A v) (A w) :=
    Finset.disjoint_left.mpr fun x hx hy => (mem_union.mp hx).elim
      (fun h => Finset.disjoint_left.mp (isolate_group_disjoint hUW) h hy)
      (fun h => Finset.disjoint_left.mp (isolate_group_disjoint hVW) h hy)
  have hCover : (A u ∪ A v) ∪ A w = P := by
    apply eq_of_subset_of_card_le (union_subset (union_subset (hSub u) (hSub v)) (hSub w))
    rw [card_union_of_disjoint hDisj,hFour,hCount w hw,hP]
  exact ⟨u,hu,v,hv,w,hw,hUV,hUW,hVW,hCover.symm⟩

#print axioms six_ten_isolate_groups_cover
end Erdos151.Order67.RankTwelveCrossing
