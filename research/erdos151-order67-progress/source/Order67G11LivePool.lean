import Order67G11RemovalStep

/-! The whole union of critical supports supplies candidates at each
step. Deleting a vertex with r neighbours of marked degree eight removes
all r of them from the next union, regardless of which critical graph
contained each of the neighbours. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def poolMass : Nat :=
  ∑ x ∈ live G univ, if 9 ≤ G.degree x - bareDegree G x then G.degree x - bareDegree G x else 0

noncomputable def poolShortfall : Nat :=
  ∑ x ∈ live G univ, (5 - bareDegree G x)

noncomputable def poolExcess : Nat :=
  ∑ x ∈ live G univ, (G.degree x - bareDegree G x - 8)

noncomputable def poolEnergy : Nat :=
  ∑ x ∈ live G univ, (G.degree x - bareDegree G x - 7)

theorem pool_add : (live G univ).card + poolExcess G = poolEnergy G := by
  have h : (live G univ).card = ∑ _x ∈ live G univ, 1 := by simp
  unfold poolExcess poolEnergy
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have h := (live_degree hv).trans (insideMarked_mono G (subset_univ _) v)
  rw [insideMarked_univ] at h
  omega

theorem excess_le_pool : liveExcess G univ ≤ poolExcess G := by
  unfold liveExcess poolExcess
  refine sum_le_sum fun v _ => Nat.sub_le_sub_right ?_ _
  rw [← insideMarked_univ]
  exact insideMarked_mono G (subset_univ _) _

theorem pool_caps (hd : ∀ x, G.degree x ≤ 13) (ne : (live G univ).Nonempty) :
    9 ≤ poolMass G ∧ poolMass G ≤ 9*poolExcess G ∧ poolExcess G ≤ poolShortfall G ∧
      2 ≤ poolExcess G ∧ poolShortfall G ≤ 5 * (live G univ).card := by
  refine ⟨?_,?_,?_,(live_minimum ne).2.1.trans (excess_le_pool G),?_⟩
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨Q,c,sub,_⟩ := mem_live.mp hv
    exact c.mass_positive.trans (sum_le_sum_of_subset_of_nonneg (c.live sub)
      (fun _ _ _ => Nat.zero_le _))
  · unfold poolMass poolExcess
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    split <;> omega
  · refine sum_le_sum fun v _ => ?_
    have := hd v
    omega
  · have eq : 5*(live G univ).card = ∑ _x ∈ live G univ, 5 := by
      rw [sum_const,smul_eq_mul,mul_comm]
    rw [eq]
    exact sum_le_sum fun _ _ => Nat.sub_le _ _

noncomputable def lightPool : Finset (Fin n) :=
  (live G R).filter (fun y => G.degree y - bareDegree G y ≤ 8)

noncomputable def offers (r : Nat) : Finset (Fin n) :=
  (live G R).filter (fun x => r ≤ insideMarked G (lightPool G R) x)

def unavailable (r g : Nat) : Nat := if r = 0 then 0 else g / (9-r)

theorem offers_many (r : Nat) (hr : r ≤ 8) :
    (live G R).card - unavailable r (poolMass G) ≤ (offers G R r).card := by
  by_cases zero : r = 0
  · subst r
    simp [unavailable,offers]
  let B := live G R \ offers G R r
  let H := live G R \ lightPool G R
  have bad (v : Fin n) (hv : v ∈ B) : 9-r ≤ insideMarked G H v := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hv
    have below : ¬ r ≤ insideMarked G (lightPool G R) v :=
      fun e => no (mem_filter.mpr ⟨h,e⟩)
    have eq := insideMarked_sdiff G _ (show lightPool G R ⊆ live G R from filter_subset _ _) v
    have d := live_degree h
    unfold H
    omega
  let f (v : Fin n) := if 9 ≤ G.degree v - bareDegree G v then G.degree v - bareDegree G v else 0
  have hb : B.card * (9-r) ≤ poolMass G := calc
    _ = ∑ _v ∈ B, (9-r) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ v ∈ B, insideMarked G H v := sum_le_sum bad
    _ = ∑ v ∈ H, insideMarked G B v := insideMarked_cross G B H
    _ ≤ ∑ v ∈ H, f v := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨h,no⟩ := mem_sdiff.mp hv
      have large : 9 ≤ G.degree v - bareDegree G v := by
        by_contra! e
        exact no (mem_filter.mpr ⟨h,by omega⟩)
      unfold f
      rw [if_pos large,← insideMarked_univ]
      exact insideMarked_mono G (subset_univ _) _
    _ ≤ poolMass G := sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (live_mono G (subset_univ R))) (fun _ _ _ => Nat.zero_le _)
  have div := (Nat.le_div_iff_mul_le (show 0 < 9-r by omega)).mpr hb
  unfold B at div
  rw [card_sdiff_of_subset (show offers G R r ⊆ live G R from filter_subset _ _)] at div
  rw [unavailable,if_neg zero]
  omega

variable {G R}

theorem offers_loss {x : Fin n} {r : Nat} (hx : x ∈ offers G R r) :
    r+1 ≤ (live G R \ live G (R.erase x)).card := by
  obtain ⟨av,large⟩ := mem_filter.mp hx
  let L := (lightPool G R).filter ((markedGraph (labelOriginal G)).Adj x)
  have ne : x ∉ L := by simp [L]
  have bound : insert x L ⊆ live G R \ live G (R.erase x) := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact mem_sdiff.mpr ⟨av,fun h => notMem_erase _ _ (live_subset _ _ h)⟩
    obtain ⟨hl,xy⟩ := mem_filter.mp h
    obtain ⟨alive,small⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr ⟨alive,gone_of_light xy small⟩
  apply le_trans _ (card_le_card bound)
  rw [card_insert_of_notMem ne]
  exact Nat.succ_le_succ large

#print axioms pool_caps
#print axioms offers_many
#print axioms offers_loss
end Erdos151.Order67.G11Core
