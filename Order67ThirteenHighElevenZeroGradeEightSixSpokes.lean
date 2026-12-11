import Order67ThirteenHighElevenZeroGradeEightPrivate
import Order67ThirteenHighElevenZeroGradeEightFivePure

/-! Bare grade at most eight and low spokes at most six cannot coexist at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts oneContact)

open Classical in
theorem ordinary_eight_weighted_ledger_impossible
    {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13)
    (hPH : P ⊆ H) (hP5 : 5 ≤ P.card)
    (hP : ∀ x ∈ P, PureAt G x ∧ bareDegree G x = 8)
    (hu8 : bareDegree G u = 8) (hu6 : spokes G H u = 6)
    (hDom : ∀ x ∉ bareRow G u, ∃ a ∈ bareRow G u, G.Adj x a)
    (hWeight : let A := bareRow G u
      5 * (oneContact G A (univ \ A)).card ≤ 80 + 3 * ((H \ A).filter (fun x => ¬ PureAt G x)).card) :
    False := by
  let A := bareRow G u
  let S := A ∩ H
  let L := A \ H
  let E := (H \ A).filter (fun x => ¬ PureAt G x)
  let Q := (oneContact G A (univ \ A)).card
  change 5 * Q ≤ 80 + 3 * E.card at hWeight
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hA := TwelveHighUpper.bare_row_independent (G := G) u
  have hS2 : S.card = 2 := by
    have he := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at he
    omega
  have hL6 : L.card = 6 := by
    have he := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at he
    omega
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hU : ordinaryContacts G A u = 8 := by
    change (A.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2.1),hA8]
  have hEx := single_le_sum (s := univ \ A) (f := fun v => ordinaryContacts G A v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huA⟩)
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + Q =
    2 * (67 - A.card) + ∑ v ∈ univ \ A, (ordinaryContacts G A v - 2) at hLedger
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hS,hSafe⟩ => by have := c.no14 S hSafe; omega
  have hDeg (x : Fin 67) : G.degree x ≤ 13 :=
    degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x
  have hLo := sum_le_sum (s := L) (g := fun _ => 13) (fun x _ => hDeg x)
  have hHi := sum_le_sum (s := S) (g := fun _ => 13) (fun x _ => hDeg x)
  rw [sum_const,smul_eq_mul,hL6] at hLo
  rw [sum_const,smul_eq_mul,hS2] at hHi
  have hPart := sum_sdiff (f := fun x => G.degree x) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ L, G.degree x) + (∑ x ∈ S, G.degree x) = _ at hPart
  have hQ20 : 20 ≤ Q := by omega
  have hEsub : E ⊆ H \ A := filter_subset _ _
  have hEleven : E.card ≤ 11 := by
    have ht := card_le_card hEsub
    have hCard := card_sdiff_add_card_inter H A
    rw [inter_comm H A,hH] at hCard
    change (H \ A).card + S.card = 13 at hCard
    omega
  have hQ22 : Q ≤ 22 := by omega
  have hSdeg (x : Fin 67) (hx : x ∈ S) : 11 ≤ G.degree x := by
    have hRest := sum_le_sum (s := S.erase x) (g := fun _ => 13) (fun y _ => hDeg y)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hS2] at hRest
    have hAdd := sum_erase_add (f := fun x => G.degree x) S hx
    omega
  have hPure (x : Fin 67) (hx : x ∈ P) : PureAt G x := (hP x hx).1
  have hPS : Disjoint P S := disjoint_left.mpr fun x hx hp => by
    have hpure := hPure x hx
    have hb := (hP x hx).2
    have he : G.neighborFinset x = bareRow G x := by
      ext y
      simp only [mem_neighborFinset,bareRow,mem_filter,mem_univ,true_and]
      exact ⟨hpure y,fun h => h.1⟩
    have hd : G.degree x = 8 := by
      rw [←card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card x,hb]
    have := hSdeg x hp
    omega
  have hPE : Disjoint P E := disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (hPure x hx)
  have hSE : Disjoint S E := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (hEsub hy)).2 (mem_inter.mp hx).1
  have hAll : (P ∪ S) ∪ E ⊆ H :=
    union_subset (union_subset hPH inter_subset_right)
      (fun _ hx => (mem_sdiff.mp (hEsub hx)).1)
  have hCard := card_le_card hAll
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hPE,hSE⟩),
    card_union_of_disjoint hPS,hH,hS2] at hCard
  omega

open Classical in
theorem rank_eleven_grade_eight_six_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6) : False := by
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.2.trans hAlpha
  let P := H.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
  have hP5 : 5 ≤ P.card := by
    refine (rank_eleven_grade_eight_six_spokes_five c hH hAlpha hGrade hSp hI.1 hI11).trans (card_le_card ?_)
    intro x hx
    obtain ⟨hxI,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxI).2,hx⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨_,hu8,hu6⟩ := mem_filter.mp hu
  refine ordinary_eight_weighted_ledger_impossible c hH (filter_subset _ _) hP5
    ?_ hu8 hu6 (rank_eleven_grade_eight_fiber_geometry c hAlpha hGrade hu8 hu6.ge).1
    (rank_eleven_grade_eight_private_weighted c hAlpha hGrade hu8 hu6.ge)
  intro x hx
  obtain ⟨_,hx8,hx6⟩ := mem_filter.mp hx
  exact ⟨rank_eleven_grade_eight_six_spokes_pure c hAlpha hGrade hx8 hx6.ge,hx8⟩

#print axioms ordinary_eight_weighted_ledger_impossible
#print axioms rank_eleven_grade_eight_six_spokes_impossible
end Erdos151.Order67
