import Order67G11DynamicData
import Order67G11LiveCount

/-! Two counts for a deletion from an arbitrary remaining set R.
All degree tests in the choice set are internal to the surviving
supports, so the lower bound improves as the excess decreases. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def internalLight : Finset (Fin n) :=
  (live G R).filter (fun y => insideMarked G (live G R) y ≤ 8)

noncomputable def internalOffers (r : Nat) : Finset (Fin n) :=
  (live G R).filter (fun x => r ≤ insideMarked G (internalLight G R) x)

private theorem internal_mass :
    let H := live G R \ internalLight G R
    H.card ≤ min (densePool G univ).card (liveExcess G R) ∧
      (∑ x ∈ H, insideMarked G (live G R) x) = 8*H.card + liveExcess G R := by
  let L := live G R
  let H := L \ internalLight G R
  have high (x) (hx : x ∈ H) : 9 ≤ insideMarked G L x := by
    have small : ¬ insideMarked G L x ≤ 8 := fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    omega
  have sub : H ⊆ densePool G univ := by
    intro x hx
    have large := (high x hx).trans (insideMarked_mono G (subset_univ _) x)
    rw [insideMarked_univ] at large
    exact (mem_dense G _).mpr ⟨live_mono G (subset_univ R) (mem_sdiff.mp hx).1,large⟩
  have eq : (∑ x ∈ H, (insideMarked G L x - 8)) = liveExcess G R := by
    refine sum_subset sdiff_subset fun x hx out => ?_
    have small : insideMarked G L x ≤ 8 := (mem_filter.mp (show x ∈ internalLight G R from
      Classical.byContradiction fun h => out (mem_sdiff.mpr ⟨hx,h⟩))).2
    exact Nat.sub_eq_zero_of_le small
  change H.card ≤ _ ∧ _ = 8*H.card + _
  rw [← eq]
  refine ⟨le_min (card_le_card sub) ?_,?_⟩
  · have one : H.card = ∑ _x ∈ H, 1 := by simp
    rw [one]
    exact sum_le_sum fun x hx => by have := high x hx; omega
  · have eight : 8*H.card = ∑ _x ∈ H, 8 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [eight,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := high x hx
    change insideMarked G L x = _
    omega

private theorem internal_bounds (hd : ∀ x, G.degree x ≤ 13) {r : Nat}
    (hr : 1 ≤ r) (small : r ≤ 2) :
    let L := live G R
    let H := L \ internalLight G R
    let A := internalOffers G R r
    (L.card-A.card)*(9-r) ≤ 8*H.card + liveExcess G R ∧
      L.card*(9-r) ≤ H.card*8 + A.card*(14-r) := by
  let L := live G R
  let H := L \ internalLight G R
  let A := internalOffers G R r
  have hH : H ⊆ L := sdiff_subset
  have hA : A ⊆ L := filter_subset _ _
  have bad (v : Fin n) (hv : v ∈ L) (no : v ∉ A) :
      insideMarked G L v + 1 ≤ insideMarked G H v + r := by
    have low : ¬ r ≤ insideMarked G (internalLight G R) v :=
      fun h => no (mem_filter.mpr ⟨hv,h⟩)
    have eq : insideMarked G H v + insideMarked G (internalLight G R) v =
        insideMarked G L v := insideMarked_sdiff G L
          (show internalLight G R ⊆ L from filter_subset _ _) v
    omega
  constructor
  · change (L.card-A.card)*(9-r) ≤ 8*H.card + _
    rw [← card_sdiff_of_subset hA]
    calc
      _ = ∑ _v ∈ L \ A, (9-r) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ v ∈ L \ A, insideMarked G H v := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨inL,out⟩ := mem_sdiff.mp hv
        have lo : 8 ≤ insideMarked G L v := live_degree inL
        have := bad v inL out
        omega
      _ = ∑ v ∈ H, insideMarked G (L \ A) v := insideMarked_cross G _ _
      _ ≤ ∑ v ∈ H, insideMarked G L v :=
        sum_le_sum (fun v _ => insideMarked_mono G sdiff_subset v)
      _ = _ := (internal_mass G R).2
  · have one (v : Fin n) (hv : v ∈ L) :
        9-r + (if v ∈ H then insideMarked G L v else 0) ≤
        insideMarked G H v + (if v ∈ H then 8 else 0) + (if v ∈ A then 14-r else 0) := by
      have lo : 8 ≤ insideMarked G L v := live_degree hv
      have hi := insideMarked_mono G (subset_univ L) v
      rw [insideMarked_univ] at hi
      have upper := hd v
      by_cases a : v ∈ A
      · rw [if_pos a]
        split <;> omega
      have := bad v hv a
      rw [if_neg a]
      split <;> omega
    have all := sum_le_sum one
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hH,filter_mem_eq_inter,inter_eq_right.mpr hA,
      insideMarked_cross G H L,sum_const,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,smul_eq_mul] at all
    change L.card*(9-r) ≤ H.card*8 + A.card*(14-r)
    omega

theorem dynamicCount_le (hd : ∀ x, G.degree x ≤ 13) {r : Nat} (small : r ≤ 2) :
    dynamicCount r (live G R).card (densePool G univ).card (liveExcess G R) ≤
      (internalOffers G R r).card := by
  by_cases zero : r = 0
  · subst r
    simp [dynamicCount,internalOffers]
  have bounds := internal_bounds G R hd (show 1 ≤ r by omega) small
  have lower := (internal_mass G R).1
  dsimp only at bounds lower
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl <;>
    norm_num [dynamicCount] at bounds ⊢ <;> omega

theorem dynamicCount_mono {r t t' u u' e e' : Nat}
    (ht : t ≤ t') (hu : u' ≤ u) (he : e' ≤ e) :
    dynamicCount r t u e ≤ dynamicCount r t' u' e' := by
  unfold dynamicCount
  dsimp only
  split_ifs <;> omega

variable {G R}

theorem internal_loss {x : Fin n} {r : Nat} (hx : x ∈ internalOffers G R r) :
    r+1 ≤ (live G R \ live G (R.erase x)).card := by
  obtain ⟨av,large⟩ := mem_filter.mp hx
  let L := (internalLight G R).filter ((markedGraph (labelOriginal G)).Adj x)
  have ne : x ∉ L := by simp [L]
  have bound : insert x L ⊆ live G R \ live G (R.erase x) := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact mem_sdiff.mpr ⟨av,fun h => notMem_erase _ _ (live_subset _ _ h)⟩
    obtain ⟨hl,xy⟩ := mem_filter.mp h
    obtain ⟨alive,small⟩ := mem_filter.mp hl
    refine mem_sdiff.mpr ⟨alive,fun hnext => ?_⟩
    have lt : insideMarked G (live G (R.erase x)) y < insideMarked G (live G R) y := by
      refine card_lt_card ⟨filter_subset_filter _ (live_mono G (erase_subset _ _)),fun back => ?_⟩
      exact notMem_erase _ _ (live_subset _ _
        (mem_filter.mp (back (mem_filter.mpr ⟨av,xy.symm⟩))).1)
    exact (Nat.not_lt_of_le small) ((live_degree hnext).trans_lt lt)
  apply le_trans _ (card_le_card bound)
  rw [card_insert_of_notMem ne]
  exact Nat.succ_le_succ large

#print axioms dynamicCount_le
#print axioms internal_loss
end Erdos151.Order67.G11Core
