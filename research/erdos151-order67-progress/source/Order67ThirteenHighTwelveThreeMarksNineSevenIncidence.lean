import Order67ThirteenHighTwelveThreeMarksNineSevenRow
import Order67ThirteenHighTwelveTwoRegularHalf
import Order67ThirteenHighTwelveFiveMarksTwoTens

/-! A regular three-mark maximum probe has one unit of off-root low incidence. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_all_nine_seven_regular_root_incidence
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧
      e.markCount = 3 ∧ e.retainedLow x = 4 ∧ e.deficit = 0 ∧ e.raw ≤ 89 ∧
      (∀ y ∈ H \ e.J, bareContacts G (e.J ∩ H) y = 2) ∧
      (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 := by
  obtain ⟨e,hxJ,hKeep,hn,hw,hk,hr,hDef,hLow,hRaw⟩ :=
    three_marks_all_nine_seven_root_endpoint ctx hH hAlpha h hm hRows hxH hx8
  let M := e.marks
  let U := H \ M
  let S := (e.J ∩ H) \ M
  have hMcard : M.card = 3 := hm
  have hMsub : M ⊆ H := filter_subset _ _
  have hUcard : U.card = 10 := by
    change (H \ M).card = 10
    rw [card_sdiff_of_subset hMsub,hH,hMcard]
  have hAllMarks : M ⊆ e.J := by
    have hh := card_sdiff_add_card_inter M e.J
    rw [inter_comm] at hh
    change (M \ e.J).card + e.markCount = M.card at hh
    have hz : (M \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hSsub : S ⊆ U := by
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩
  have hSinter : (e.J ∩ H) ∩ M = e.J ∩ e.marks := by
    ext z
    simp [M,Endpoint.marks,and_assoc]
  have hScard : S.card = 5 := by
    have hh := card_sdiff_add_card_inter (e.J ∩ H) M
    rw [hSinter] at hh
    change S.card + e.markCount = e.width at hh
    omega
  have hSind : G.IsIndepSet S := by
    intro a ha b hb hab hAdj
    exact e.independent (mem_inter.mp (mem_sdiff.mp ha).1).1
      (mem_inter.mp (mem_sdiff.mp hb).1).1 hab hAdj
  have hReg (y : Fin 67) (hyU : y ∈ U) : bareContacts G U y = 2 := by
    have hyH := (mem_sdiff.mp hyU).1
    have hyM := (mem_sdiff.mp hyU).2
    have hy8 : spokes G H y ≠ 8 := fun hy8 => hyM (mem_filter.mpr ⟨hyH,hy8⟩)
    obtain ⟨hy9,hy7⟩ := hRows y hyH hy8
    have hSplit : bareDegree G y = spokes G H y + bareContacts G H y := by
      simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
        (bareContacts_partition (I := univ) (H := H) (G := G) y).symm
    have hFilter : H.filter (Bare G y) = U.filter (Bare G y) := by
      ext z
      simp only [U,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨hzH,hyz⟩
        have hzM : z ∉ M := by
          intro hzM
          exact (h.1 z hzH (mem_filter.mp hzM).2).1 y hyH hyz.1.symm
        exact ⟨⟨hzH,hzM⟩,hyz⟩
      · rintro ⟨⟨hzH,_⟩,hyz⟩
        exact ⟨hzH,hyz⟩
    have hh : bareContacts G H y = bareContacts G U y := by
      change (H.filter (Bare G y)).card = (U.filter (Bare G y)).card
      rw [hFilter]
    omega
  have hFull := two_regular_independent_half_full_contacts U S hSsub hUcard hScard hSind hReg
  have hCols (y : Fin 67) (hy : y ∈ H \ e.J) : bareContacts G (e.J ∩ H) y = 2 := by
    have hyH := (mem_sdiff.mp hy).1
    have hyJ := (mem_sdiff.mp hy).2
    have hyM : y ∉ M := fun hyM => hyJ (hAllMarks hyM)
    have hyUS : y ∈ U \ S := by
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,hyM⟩,?_⟩
      intro hyS
      exact hyJ (mem_inter.mp (mem_sdiff.mp hyS).1).1
    have hh := hFull y hyUS
    have hFilter : (e.J ∩ H).filter (Bare G y) = S.filter (Bare G y) := by
      ext z
      simp only [S,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨hzJH,hyz⟩
        have hzM : z ∉ M := by
          intro hzM
          exact (h.1 z (mem_inter.mp hzJH).2 (mem_filter.mp hzM).2).1 y hyH hyz.1.symm
        exact ⟨⟨hzJH,hzM⟩,hyz⟩
      · rintro ⟨⟨hzJH,_⟩,hyz⟩
        exact ⟨hzJH,hyz⟩
    change ((e.J ∩ H).filter (Bare G y)).card = 2
    rw [hFilter]
    exact hh
  have hxOut : x ∈ H \ e.J := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hRootTotal : e.totalContacts x = 6 := by
    have hh := bareContacts_partition (G := G) (I := e.J) (H := H) x
    change e.retainedLow x + bareContacts G (e.J ∩ H) x = e.totalContacts x at hh
    have hc := hCols x hxOut
    omega
  have hQ := endpoint_high_set_raw_floor ctx e (H \ e.J) Subset.rfl
  rw [← sum_erase_add (H \ e.J) (fun y => e.totalContacts y - 2) hxOut] at hQ
  have hOther (y : Fin 67) (hy : y ∈ (H \ e.J).erase x) :
      e.totalContacts y - 2 = e.retainedLow y := by
    have hyOut := (mem_erase.mp hy).2
    have hc := hCols y hyOut
    have hh := bareContacts_partition (G := G) (I := e.J) (H := H) y
    change e.retainedLow y + bareContacts G (e.J ∩ H) y = e.totalContacts y at hh
    omega
  rw [sum_congr rfl hOther] at hQ
  change e.floor + ((∑ y ∈ (H \ e.J).erase x, e.retainedLow y) +
    (e.totalContacts x - 2)) + e.lowExcess ≤ e.raw at hQ
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hn]
  rw [hFloor] at hQ
  refine ⟨e,hxJ,hn,hw,hk,hr,hDef,hRaw,hCols,?_⟩
  omega

#print axioms three_marks_all_nine_seven_regular_root_incidence
end Erdos151.Order67.AfterIsolation
