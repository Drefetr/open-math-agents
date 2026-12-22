import Order67ThirteenHighTwelveDegreeTwoCutShortfall
import Order67ThirteenHighTwelveThreeMarkEndpointMissingContacts
import Order67ThirteenHighTwelveThreeMarksNotTwoRegular

/-! Under a degree-two ceiling the three-mark core has exactly two leaves. Each grade-nine probe
contains one leaf and has zero spoke deficit and zero low excess. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem three_mark_degree_two_root_leaves {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hDeg : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    (hIrreg : ∃ z ∈ H \ (H.filter fun z => spokes G H z = 8), bareContacts G H z ≠ 2)
    {x : Fin 67} (hxH : x ∈ H) (hx9 : bareDegree G x = 9) :
    let U := H \ (H.filter fun z => spokes G H z = 8)
    (∀ z ∈ U, 1 ≤ bareContacts G H z) ∧
      (U.filter (fun z => bareContacts G H z = 1)).card = 2 ∧
      ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧
        e.markCount = 3 ∧ e.retainedLow x = 4 ∧ e.deficit = 0 ∧ e.lowExcess = 0 ∧
        ((U ∩ e.J).filter (fun z => bareContacts G H z = 1)).card = 1 ∧
        ((U \ e.J).filter (fun z => bareContacts G H z = 1)).card = 1 ∧
        bareRow G x ∩ H ⊆ e.J ∧
        (∀ z ∈ H \ e.J, bareContacts G (e.J ∩ H) z = bareContacts G H z) := by
  intro U
  let M := H.filter fun z => spokes G H z = 8
  have hMc : M.card = 3 := hm
  have hMH : M ⊆ H := filter_subset _ _
  have hU : U.card = 10 := by change (H \ M).card = 10; rw [card_sdiff_of_subset hMH,hH,hMc]
  have hCap (y : Fin 67) (hy : y ∈ H) : bareDegree G y ≤ 9 := by
    by_cases hy8 : spokes G H y = 8
    · rw [marked_grade h y hy hy8]; decide
    have hd := hDeg y hy hy8
    have hs := ctx.spokesCap y hy
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    omega
  have hx8 : spokes G H x ≠ 8 := fun hx => (by omega : bareDegree G x ≠ 8) (marked_grade h x hxH hx)
  have hx7 : spokes G H x = 7 := by
    have hd := hDeg x hxH hx8
    have hs := ctx.spokesCap x hxH
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    omega
  obtain ⟨e,hxJ,hn,hw,hk,hr,hLoss,hKeep⟩ :=
    three_marks_nine_seven_with_missing_high_contacts ctx hH ha h hm hCap hxH hx9 hx7
  let S := (e.J ∩ H) \ M
  have hAllMarks : M ⊆ e.J := by
    have he := card_sdiff_add_card_inter M e.J
    rw [inter_comm] at he
    change (M \ e.J).card + e.markCount = M.card at he
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (M \ e.J).card = 0 by omega))
  have hSsub : S ⊆ U := by
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩
  have hInt : (e.J ∩ H) ∩ M = e.J ∩ e.marks := by ext z; simp [M,Endpoint.marks,and_assoc]
  have hSc : S.card = 5 := by
    have he := card_sdiff_add_card_inter (e.J ∩ H) M
    rw [hInt] at he
    change S.card+e.markCount = e.width at he
    omega
  have hSI : G.IsIndepSet S := e.independent.mono (by intro z hz; exact (mem_inter.mp (mem_sdiff.mp hz).1).1)
  have hDrop (T : Finset (Fin 67)) (ht : T ⊆ H) (y : Fin 67) (hy : y ∈ H) :
      bareContacts G (T \ M) y = bareContacts G T y := by
    unfold bareContacts
    congr 1
    ext z
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨hz,_⟩,hb⟩; exact ⟨hz,hb⟩
    · rintro ⟨hz,hb⟩
      exact ⟨⟨hz,fun hzM => (h.1 z (ht hz) (mem_filter.mp hzM).2).1 y hy hb.1.symm⟩,hb⟩
  have hUH (z : Fin 67) (hz : z ∈ U) : bareContacts G U z = bareContacts G H z :=
    hDrop H Subset.rfl z (mem_sdiff.mp hz).1
  have hUS : U \ S = H \ e.J := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzu,hnS⟩ := mem_sdiff.mp hz
      obtain ⟨hzh,hnM⟩ := mem_sdiff.mp hzu
      exact mem_sdiff.mpr ⟨hzh,fun hzj => hnS (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzj,hzh⟩,hnM⟩)⟩
    · intro hz
      obtain ⟨hzh,hnj⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzh,fun hzm => hnj (hAllMarks hzm)⟩,
        fun hs => hnj (mem_inter.mp (mem_sdiff.mp hs).1).1⟩
  have hMissing : (∑ z ∈ U \ S, (2-bareContacts G S z)) =
      ∑ z ∈ H \ e.J,(2-bareContacts G (e.J ∩ H) z) := by
    rw [hUS]
    exact sum_congr rfl (fun z hz => congrArg (fun n : Nat => 2-n)
      (hDrop (e.J ∩ H) inter_subset_right z (mem_sdiff.mp hz).1))
  have hD (z : Fin 67) (hz : z ∈ U) : bareContacts G U z ≤ 2 := by
    rw [hUH z hz]
    exact hDeg z (mem_sdiff.mp hz).1 (fun he =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩))
  obtain ⟨z,hz,hzNe⟩ := hIrreg
  obtain ⟨hOne,hSL,hOL,hUL,hFull,hCross⟩ := degree_two_cut_leaves hSsub hU hSc hSI hD (by omega)
    ⟨z,hz,by rwa [hUH z hz]⟩
  have hF (T : Finset (Fin 67)) (ht : T ⊆ U) :
      T.filter (fun z => bareContacts G U z = 1) = T.filter (fun z => bareContacts G H z = 1) :=
    filter_congr (fun z hz => by rw [hUH z (ht hz)])
  rw [hF S hSsub] at hSL
  rw [hF (U \ S) sdiff_subset] at hOL
  rw [hF U Subset.rfl] at hUL
  have hSel : U ∩ e.J = S := by ext y; simp [S,U,M,and_comm,and_left_comm,and_assoc]
  have hOut : U \ e.J = U \ S := by rw [← hSel]; ext i; simp
  exact ⟨fun y hy => (hUH y hy) ▸ hOne y hy,hUL,e,hxJ,hn,hw,hk,hr,by omega,by omega,
    hSel ▸ hSL,hOut ▸ hOL,hKeep,fun y hy => by
      have hys : y ∈ U \ S := hUS.symm ▸ hy
      exact (hDrop (e.J ∩ H) inter_subset_right y (mem_sdiff.mp hy).1).symm.trans
        ((hCross y hys).trans (hUH y (mem_sdiff.mp hys).1))⟩

theorem rank_twelve_original_three_marks_degree_two_leaves {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2) →
      (∀ z ∈ H \ M, 1 ≤ bareContacts G H z) ∧
      ((H \ M).filter (fun z => bareContacts G H z = 1)).card = 2 := by
  intro H M hm hDeg
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hp : 1 ≤ M.card := by omega
  have h := original_graph_after_isolation hG hc hn ha hp
  obtain ⟨x,hx,_,_,_,_,hLower,_⟩ := original_positive_marks_independent_large_pair hG hc hn ha hp
  have hxOff : spokes G H x ≠ 8 := fun hx8 => (by omega : bareDegree G x ≠ 8) (marked_grade h x hx hx8)
  have h2 := hDeg x hx hxOff
  have hs := ctx.spokesCap x hx
  have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  obtain ⟨h1,hL,_⟩ := three_mark_degree_two_root_leaves ctx hH ha h hm hDeg
    (rank_twelve_original_three_marks_not_two_regular hG hc hn ha hm) hx (show bareDegree G x = 9 by omega)
  exact ⟨h1,hL⟩

#print axioms three_mark_degree_two_root_leaves
#print axioms rank_twelve_original_three_marks_degree_two_leaves
end Erdos151.Order67.AfterIsolation
