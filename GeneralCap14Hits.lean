import GeneralCap14Cuts

/-!
The first contact into the active set. Each target that cannot be
added to the safe neighbourhood contributes at least two clipped units.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G : SimpleGraph (Fin n)} {v x y : Fin n}

/-- The elementary binomial bound, applied at deficits up to three. -/
private theorem binomial_bound (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p q : Nat)
    (hc : ∀ T ⊆ S, G.IsClique T → T.card ≤ p)
    (hi : ∀ T ⊆ S, G.IsIndepSet T → T.card ≤ q) :
    S.card < (p+q).choose p := by
  by_cases emp : S = ∅
  · rw [emp,card_empty]
    exact Nat.choose_pos (by omega)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
  cases p with
  | zero =>
    have := hc {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at this
  | succ p =>
    cases q with
    | zero =>
      have := hi {x} (singleton_subset_iff.mpr hx) (by
        intro i h j g ne
        exact (ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim)
      simp at this
    | succ q =>
      let A := (S.erase x).filter (G.Adj x)
      let B := (S.erase x).filter (fun y => ¬G.Adj x y)
      have near : A ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have far : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have la := binomial_bound G A p (q+1) (by
        intro T sub cli
        have nx : x ∉ T := fun h => notMem_erase _ _ (mem_filter.mp (sub h)).1
        have step := hc (insert x T) (insert_subset hx (sub.trans near)) (by
          rw [coe_insert]
          exact cli.insert (fun y hy _ => (mem_filter.mp (sub hy)).2))
        rwa [card_insert_of_notMem nx,Nat.succ_le_succ_iff] at step)
        (fun T sub => hi T (sub.trans near))
      have lb := binomial_bound G B (p+1) q (fun T sub => hc T (sub.trans far)) (by
        intro T sub ind
        have nx : x ∉ T := fun h => notMem_erase _ _ (mem_filter.mp (sub h)).1
        have step := hi (insert x T) (insert_subset hx (sub.trans far))
          (indep_insert_misses ind (fun y hy => (mem_filter.mp (sub hy)).2))
        rwa [card_insert_of_notMem nx,Nat.succ_le_succ_iff] at step)
      have eq : A.card + B.card = S.card-1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem hx)
      rw [show p.succ+q.succ = (p+q+1).succ by omega,Nat.choose_succ_succ,show p.succ = p+1 by rfl]
      rw [show p+(q+1) = p+q+1 by omega] at la
      rw [show p+1+q = p+q+1 by omega] at lb
      omega
termination_by p+q

theorem unhit_bound_of {C : Nat} (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin n) :
    (addableSet G v).card < (3+(C-G.degree v)).choose 3 := by
  apply binomial_bound
  · intro T _ cli
    by_contra! large
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    exact h4 S ⟨fun _ ha _ hb ne => cli (sub ha) (sub hb) ne,size⟩
  · intro T sub ind
    have safe : Safe G (G.neighborFinset v) :=
      Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
    have dis := (disjoint_neighbor_coverOutsiders G v).mono_right
      (sub.trans (addableSet_subset_coverOutsiders G v))
    have bound := cap_finset cap _ (independent_addable_union safe ind
      (fun _ hx => (mem_filter.mp (sub hx)).2))
    rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree] at bound
    omega

theorem unhit_bound (h4 : G.CliqueFree 4) (cap : graphCap G 14) (v : Fin n) :
    (addableSet G v).card < (3+(14-G.degree v)).choose 3 :=
  unhit_bound_of h4 cap v

theorem first_contacts (h4 : G.CliqueFree 4) (Y : Finset (Fin n)) (v : Fin n) :
    2*(coverOutsiders G v ∩ Y).card ≤ clippedTo G Y v + 2*(addableSet G v).card := by
  let S := coverOutsiders G v ∩ Y
  have safe : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have row (x) (hx : x ∈ S) :
      2 ≤ contactLambda2 G v x + (if x ∈ addableSet G v then 2 else 0) := by
    split
    · omega
    · rename_i no
      have bad : ¬(contactB G v x = 0 ∧ contactU G v x = 0) := fun z =>
        no (mem_filter.mpr ⟨(mem_inter.mp hx).1,
          (addable_iff_zero_contacts G v x safe (mem_inter.mp hx).1).mpr z⟩)
      have := contactU_ne_one G v x
      unfold contactLambda2
      omega
  have estimate := sum_le_sum row
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_ite_mem,sum_const,smul_eq_mul] at estimate
  have inc : (S ∩ addableSet G v).card ≤ (addableSet G v).card := card_le_card inter_subset_right
  change 2*S.card ≤ (∑ x ∈ S, contactLambda2 G v x) + _
  omega

private theorem hit_cost_le (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    (cutRow G v).hitCost (supportSize G) ≤
      ∑ x ∈ activeSet G, (budget G v x : Int) := by
  have out := inactive_outgoing G v (activeSet G)
  have hit := first_contacts h4 (activeSet G) v
  have lo := directional_repair h4 cap (activeSet G) v
  have room := contact_room G (activeSet G) v
  have nv := mem_compl.mp hv
  rw [degTo_partition,if_neg nv,add_zero] at room
  change _ + _ = supportSize G at room
  have degree := degree_cap h4 cap v
  have unh := unhit_bound h4 cap v
  unfold CutRow.hitCost
  simp only [CutRow.bill,row_degree]
  simp only [cutRow,decide_eq_true_eq,mt mem_activeSet.mpr nv,if_false,← Nat.cast_sum]
  by_cases small : G.degree v < 11
  · rw [if_pos small]
    omega
  have d : G.degree v = 11 ∨ G.degree v = 12 ∨ G.degree v = 13 ∨ G.degree v = 14 := by omega
  rw [if_neg small]
  have lim : (addableSet G v).card ≤ (if G.degree v = 14 then 0 else
      if G.degree v = 13 then 3 else if G.degree v = 12 then 9 else 19) := by
    apply Nat.le_of_lt_succ
    apply unh.trans_le
    rcases d with d|d|d|d <;> rw [d] <;> decide
  split_ifs at lim ⊢ <;> omega

theorem hit_sum (h4 : G.CliqueFree 4) (cap : graphCap G 14) :
    0 ≤ ∑ v, (cutRow G v).hitReserve (supportSize G) := by
  have est := sum_le_sum (s := (activeSet G)ᶜ) fun _ hv => hit_cost_le h4 cap hv
  have ignore : (∑ v, (cutRow G v).hitCost (supportSize G)) =
      ∑ v ∈ (activeSet G)ᶜ, (cutRow G v).hitCost (supportSize G) := by
    symm
    rw [← sum_inactive]
    apply sum_congr rfl
    intro v _
    by_cases h : active G v <;> simp [CutRow.hitCost,cutRow,h]
  simp only [CutRow.hitReserve,sum_sub_distrib,← Nat.cast_sum,inactive_raw_sum,ignore]
  simp only [← Nat.cast_sum] at est
  omega

theorem hit_nonneg (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    {s : Nat} (low : s ≤ supportSize G) :
    0 ≤ ∑ v, (cutRow G v).hitReserve s := by
  apply (hit_sum h4 cap).trans
  apply sum_le_sum
  intro v _
  unfold CutRow.hitReserve CutRow.hitCost
  dsimp only
  split_ifs <;> omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
