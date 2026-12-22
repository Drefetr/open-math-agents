import Order67G11LiveDrop

/-! Choose a vertex of a surviving critical graph so that in addition
to the chosen vertex, two of its neighbours disappear from every support. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G Q : SimpleGraph (Fin n))

noncomputable def markedMass : Nat :=
  ∑ y ∈ active Q, if 9 ≤ G.degree y - bareDegree G y then G.degree y - bareDegree G y else 0

noncomputable def eligible : Finset (Fin n) :=
  (active Q).filter fun x =>
    2 ≤ ((Q.neighborFinset x).filter (fun y => G.degree y - bareDegree G y ≤ 8)).card

theorem eligible_subset : eligible G Q ⊆ active Q := filter_subset _ _

private theorem active_neighbours (v : Fin n) :
    (active Q).filter (Q.Adj v) = Q.neighborFinset v := by
  ext y
  simp only [mem_filter,mem_neighborFinset,and_iff_right_iff_imp]
  exact active_of_adj

variable {G Q} {R : Finset (Fin n)}

theorem Critical.eligible_count (c : Critical G Q) :
    (active Q).card - markedMass G Q / 7 ≤ (eligible G Q).card := by
  let D (y : Fin n) := G.degree y - bareDegree G y
  let W := (active Q).filter fun y => 9 ≤ D y
  let B := active Q \ eligible G Q
  have row (v : Fin n) : (W.filter (Q.Adj v)).card =
      ((Q.neighborFinset v).filter fun y => ¬ D y ≤ 8).card := by
    rw [← active_neighbours]
    congr 1
    ext y
    simp only [W,mem_filter,show (¬ D y ≤ 8) ↔ 9 ≤ D y by omega]
    tauto
  have bad (v : Fin n) (hv : v ∈ B) : 7 ≤ (W.filter (Q.Adj v)).card := by
    obtain ⟨av,no⟩ := mem_sdiff.mp hv
    have small : ¬ 2 ≤ ((Q.neighborFinset v).filter fun y => D y ≤ 8).card :=
      fun h => no (mem_filter.mpr ⟨av,h⟩)
    have h := card_filter_add_card_filter_not (s := Q.neighborFinset v) (fun y => D y ≤ 8)
    rw [Q.card_neighborFinset_eq_degree] at h
    rw [row]
    have pos := c.positive v av
    omega
  have rev : (∑ v ∈ active Q, (W.filter (Q.Adj v)).card) = ∑ y ∈ W, Q.degree y := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp_rw [show ∀ v, Q.Adj v y ↔ Q.Adj y v from fun v => Q.adj_comm v y]
    rw [← card_filter,active_neighbours,Q.card_neighborFinset_eq_degree]
  have bound : B.card * 7 ≤ markedMass G Q := calc
    _ = ∑ _v ∈ B, 7 := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ v ∈ B, (W.filter (Q.Adj v)).card := sum_le_sum bad
    _ ≤ ∑ v ∈ active Q, (W.filter (Q.Adj v)).card :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    _ = ∑ y ∈ W, Q.degree y := rev
    _ ≤ ∑ y ∈ W, D y := sum_le_sum (fun v _ => c.degree_le v)
    _ = markedMass G Q := by unfold W markedMass; rw [sum_filter]
  have div := (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr bound
  unfold B at div
  rw [card_sdiff_of_subset (eligible_subset G Q)] at div
  omega

/-- Fix the upper bound for every later step using a single initial
critical graph. -/
theorem maximal_mass (present : ∃ Q, Critical G Q) :
    ∃ Q, Critical G Q ∧ ∀ J, Critical G J → markedMass G J ≤ markedMass G Q := by
  let P := univ.filter (Critical G)
  have ne : P.Nonempty := by
    obtain ⟨Q,c⟩ := present
    exact ⟨Q,mem_filter.mpr ⟨mem_univ _,c⟩⟩
  obtain ⟨Q,hQ,top⟩ := exists_max_image P (markedMass G) ne
  exact ⟨Q,(mem_filter.mp hQ).2,fun J hJ => top _ (mem_filter.mpr ⟨mem_univ _,hJ⟩)⟩

theorem gone_of_light {x y : Fin n}
    (xy : (markedGraph (labelOriginal G)).Adj x y)
    (small : G.degree y - bareDegree G y ≤ 8) :
    y ∉ live G (R.erase x) := by
  intro hy
  have hn : x ∉ live G (R.erase x) := fun hx => notMem_erase x R (live_subset _ _ hx)
  have lt : insideMarked G (live G (R.erase x)) y < insideMarked G univ y := by
    refine card_lt_card ⟨filter_subset_filter _ (subset_univ _),fun back => ?_⟩
    exact hn (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ x,xy.symm⟩))).1
  rw [insideMarked_univ] at lt
  exact (Nat.not_lt_of_le small) ((live_degree hy).trans_lt lt)

theorem eligible_loss (c : Critical G Q) (sub : active Q ⊆ R)
    {x : Fin n} (hx : x ∈ eligible G Q) :
    3 ≤ (live G R \ live G (R.erase x)).card := by
  obtain ⟨av,large⟩ := mem_filter.mp hx
  let L := (Q.neighborFinset x).filter (fun y => G.degree y - bareDegree G y ≤ 8)
  have ne : x ∉ L := by simp [L]
  have bound : insert x L ⊆ live G R \ live G (R.erase x) := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact mem_sdiff.mpr ⟨c.live sub av,fun h => notMem_erase _ _ (live_subset _ _ h)⟩
    · have xy := (Q.mem_neighborFinset _ _).mp (mem_filter.mp h).1
      exact mem_sdiff.mpr ⟨c.live sub (active_of_adj xy),gone_of_light (c.sub xy) (mem_filter.mp h).2⟩
  apply le_trans _ (card_le_card bound)
  rw [card_insert_of_notMem ne]
  exact Nat.succ_le_succ large

theorem eligible_drop (c : Critical G Q) (sub : active Q ⊆ R)
    (h4 : G.CliqueFree 4) {x : Fin n} (hx : x ∈ eligible G Q) :
    liveEnergy G (R.erase x) + 19 ≤ liveEnergy G R := by
  have large := eligible_loss c sub hx
  have h := liveEnergy_drop h4 (erase_subset x R) (card_pos.mp (by omega))
  dsimp only at h
  split_ifs at h <;> omega

/-- If at least three vertices disappear, a small discarded set forces
more lost incidences. This is useful when the initial degree excess is
large relative to the number of available vertices. -/
noncomputable def choiceWeight (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : Nat :=
  (live G R).card + 4 * liveEnergy G R

theorem choiceWeight_drop (c : Critical G Q) (sub : active Q ⊆ R)
    (h4 : G.CliqueFree 4) {x : Fin n} (hx : x ∈ eligible G Q) :
    choiceWeight G (R.erase x) + 87 ≤ choiceWeight G R := by
  have large := eligible_loss c sub hx
  have cut := liveEnergy_drop h4 (erase_subset x R) (card_pos.mp (by omega))
  have eq := card_sdiff_of_subset (live_mono G (erase_subset x R))
  unfold choiceWeight
  dsimp only at cut
  split_ifs at cut <;> omega

/-- An alternative weighted potential drops by at least 76 even if the
chosen vertex does not have two neighbours of marked degree eight. -/
noncomputable def liveWeight (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : Nat :=
  4 * (live G R).card + 9 * liveExcess G R

theorem liveWeight_drop (h4 : G.CliqueFree 4) {x : Fin n} (hx : x ∈ live G R) :
    liveWeight G (R.erase x) + 76 ≤ liveWeight G R := by
  have h := erase_subset x R
  have no : x ∉ live G (R.erase x) := fun hv => notMem_erase x R (live_subset _ _ hv)
  have dec := liveEnergy_drop h4 h ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩
  have mono := liveExcess_mono G R h
  dsimp only [liveEnergy] at dec
  rw [card_sdiff_of_subset (live_mono G h)] at dec
  unfold liveWeight
  split_ifs at dec <;> omega

#print axioms Critical.eligible_count
#print axioms maximal_mass
#print axioms eligible_drop
#print axioms choiceWeight_drop
#print axioms liveWeight_drop
end Erdos151.Order67.G11Core
