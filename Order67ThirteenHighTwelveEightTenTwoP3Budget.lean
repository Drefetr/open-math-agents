import Order67ThirteenHighTwelveEightTenTwoP3Degree
import Order67ThirteenHighTwelveEightTenTerminalFamily

/-! The two paths allow only one unit of terminal deficit beyond the compulsory exterior costs. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

abbrev allLeaves : Finset (Fin 67) := f.leaves 0 ∪ f.leaves 1

open Classical in
noncomputable def compulsoryDeficit (x : Fin 67) : ℕ :=
  (if x ∈ f.isolateSet then 2 else 0) + (if x ∈ f.allLeaves then 1 else 0)

theorem all_leaves_card : f.allLeaves.card = 4 := by
  rw [allLeaves,card_union_of_disjoint (f.distinct_paths.mono (f.leaves_subset 0) (f.leaves_subset 1)),
    f.leaves_card,f.leaves_card]

theorem isolate_not_leaf {x : Fin 67} (hx : x ∈ f.isolateSet) : x ∉ f.allLeaves := by
  intro hy
  rcases mem_union.mp hy with h | h
  · exact Finset.disjoint_left.mp (f.path_disjoint_isolates 0) (f.leaves_subset 0 h) hx
  · exact Finset.disjoint_left.mp (f.path_disjoint_isolates 1) (f.leaves_subset 1 h) hx

theorem leaf_not_isolate {x : Fin 67} (hx : x ∈ f.allLeaves) : x ∉ f.isolateSet := fun h => f.isolate_not_leaf h hx

theorem middle_not_exposed (i : Fin 2) : f.middle i ∉ f.allLeaves ∧ f.middle i ∉ f.isolateSet := by
  have hIn : f.middle i ∈ f.pathSet i := mem_map.mpr ⟨1,mem_univ _,rfl⟩
  have hIso : f.middle i ∉ f.isolateSet := Finset.disjoint_left.mp (f.path_disjoint_isolates i) hIn
  refine ⟨?_,hIso⟩
  intro h
  fin_cases i
  · exact (mem_union.mp h).elim (f.middle_not_leaf 0)
      (fun hh => Finset.disjoint_left.mp f.distinct_paths hIn (f.leaves_subset 1 hh))
  · exact (mem_union.mp h).elim
      (fun hh => Finset.disjoint_left.mp f.distinct_paths (f.leaves_subset 0 hh) hIn) (f.middle_not_leaf 1)

theorem compulsory_le_exterior (x : Fin 67) (hx : x ∈ eightTenHighs G H) :
    f.compulsoryDeficit x ≤ bareContacts G (H \ eightTenHighs G H) x := by
  classical
  by_cases hA : x ∈ f.isolateSet
  · have h := family_degree_cut hx
    have h0 := f.isolates x hA
    simp only [compulsoryDeficit,hA,f.isolate_not_leaf hA,if_true,if_false,add_zero]
    omega
  · by_cases hL : x ∈ f.allLeaves
    · have hEach (i : Fin 2) (h : x ∈ f.leaves i) : 1 ≤ bareContacts G (H \ eightTenHighs G H) x := by
        obtain ⟨a,ha,rfl⟩ := mem_map.mp h
        have hne : a ≠ 1 := fun hn => (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) (hn ▸ ha)
        have h := family_degree_cut hx
        have h1 := f.leaf_internal_contacts i a hne
        omega
      simpa [compulsoryDeficit,hA,hL] using (mem_union.mp hL).elim (hEach 0) (hEach 1)
    · simp [compulsoryDeficit,hA,hL]

theorem compulsory_sum (h8 : (eightTenHighs G H).card = 8) :
    (∑ x : ↥(eightTenHighs G H), f.compulsoryDeficit x.val) = 8 := by
  classical
  let P := eightTenHighs G H
  have hA : f.isolateSet ⊆ P := sdiff_subset
  have hL : f.allLeaves ⊆ P := union_subset ((f.leaves_subset 0).trans (f.path_subset 0)) ((f.leaves_subset 1).trans (f.path_subset 1))
  have hAf : P.filter (· ∈ f.isolateSet) = f.isolateSet := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨hA h,h⟩⟩
  have hLf : P.filter (· ∈ f.allLeaves) = f.allLeaves := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨hL h,h⟩⟩
  change (∑ x : P, f.compulsoryDeficit x.val) = _
  rw [show (∑ x : P, f.compulsoryDeficit x.val) = ∑ x ∈ P, f.compulsoryDeficit x from Finset.sum_attach P _]
  simp only [compulsoryDeficit,sum_add_distrib,← sum_filter,hAf,hLf,sum_const,smul_eq_mul,
    f.isolate_card h8,f.all_leaves_card]

theorem at_most_one_extra (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) :
    ∀ x y : ↥(eightTenHighs G H), f.compulsoryDeficit x.val < t.deficit x →
      f.compulsoryDeficit y.val < t.deficit y → x = y := by
  classical
  let P := eightTenHighs G H
  let F := P.biUnion (exclusiveLows G H)
  have hA := f.isolate_card h8
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < f.isolateSet.card by omega)
  obtain ⟨J,hJ,hJ12,hJ6,hJ4,_,_,_,_,_,_,_⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha
    (mem_sdiff.mp hv).1 (f.isolates v hv)
  have hUpper := rank_twelve_eight_ten_family_coverage ctx hJ hJ12 hJ6
  change F.card ≤ 33 + 2 * (J ∩ P).card at hUpper
  change (J ∩ P).card = 4 at hJ4
  have hSupply := t.family_supply ctx hH hAlpha
  change 4 * P.card + (∑ x : P, t.deficit x) ≤ F.card at hSupply
  change P.card = 8 at h8
  rw [h8] at hSupply
  have hW := f.compulsory_sum h8
  change (∑ x : P, f.compulsoryDeficit x.val) = 8 at hW
  let extra (x : P) := t.deficit x - f.compulsoryDeficit x.val
  have hEq : (∑ x : P, extra x) + (∑ x : P, f.compulsoryDeficit x.val) = ∑ x : P, t.deficit x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    exact Nat.sub_add_cancel ((f.compulsory_le_exterior x.val x.property).trans (t.row_deficit_budget ctx hH hAlpha x).1)
  intro x y hx hy
  by_contra hne
  have hxy : x ∉ ({y} : Finset P) := fun h => hne (mem_singleton.mp h)
  have hPair := sum_le_sum_of_subset_of_nonneg (f := extra) (subset_univ ({x,y} : Finset P)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hxy,sum_singleton] at hPair
  change t.deficit x - f.compulsoryDeficit x.val + (t.deficit y - f.compulsoryDeficit y.val) ≤ _ at hPair
  omega

#print axioms at_most_one_extra
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
