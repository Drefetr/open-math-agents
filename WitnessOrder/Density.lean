import WitnessOrder.Recipients

/-!
# Intrinsic density for small critical witnesses

Sum a directed payment in both directions. An edge joining a
degree-eight position and a vertex of degree at least ten is charged
only when the latter can support all common light neighbours.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


/-- Include only degree-ten or higher centres as payers. -/
def debit (Q : SimpleGraph (Fin n)) (y : Fin n) :=
  if 10 ≤ Q.degree y then (clients Q y).card * fee Q y else 0

def received (Q : SimpleGraph (Fin n)) (x : Fin n) :=
  if Q.degree x = 8 then ∑ y ∈ sources Q (Q.neighborFinset x), fee Q y else 0

theorem common_light (Q : SimpleGraph (Fin n)) (x y : Fin n) :
    degIn Q (lights Q (Q.neighborFinset x)) y =
    degIn Q (lights Q (Q.neighborFinset y)) x := by
  unfold degIn
  congr 1
  ext z
  simp only [lights,mem_filter,mem_neighborFinset]
  tauto

theorem charge_iff (Q : SimpleGraph (Fin n)) (x y : Fin n) :
    Q.degree x = 8 ∧ y ∈ sources Q (Q.neighborFinset x) ↔
    10 ≤ Q.degree y ∧ x ∈ clients Q y := by
  simp only [sources,clients,mem_filter,mem_neighborFinset]
  rw [common_light Q x y]
  simp only [lights,mem_filter,mem_neighborFinset,show Q.Adj y x ↔ Q.Adj x y from ⟨Adj.symm,Adj.symm⟩]
  tauto

theorem total_fee (Q : SimpleGraph (Fin n)) :
    ∑ x ∈ sites Q, received Q x = ∑ y ∈ sites Q, debit Q y := by
  let f := fun x y => if Q.degree x = 8 ∧ y ∈ sources Q (Q.neighborFinset x)
    then fee Q y else 0
  have row (x) : received Q x = ∑ y ∈ sites Q, f x y := by
    unfold f received
    split
    next eq =>
      simp only [eq,true_and,← sum_filter]
      rw [filter_mem_eq_inter,inter_eq_right.mpr
        ((source_inside Q _).trans (neighbors_in Q x))]
    next ne => simp [ne]
  have col (y) : debit Q y = ∑ x ∈ sites Q, f x y := by
    unfold f debit
    simp_rw [charge_iff]
    split
    next up =>
      simp only [up,true_and,← sum_filter]
      have sub : clients Q y ⊆ sites Q :=
        (clients_sub Q y).trans ((filter_subset _ _).trans (neighbors_in Q _))
      rw [filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
    next ne => simp [ne]
  simp_rw [row,col]
  exact sum_comm

section
variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

theorem charge_cap (k : R.CliqueFree 4) (m : Minimal R) (thin : Thin R)
    (resp : Responds R a) (hi : 9 ≤ R.degree a) :
    debit R a + 6 ≤ 9 * wt R a ∧
    (debit R a + 6 = 9 * wt R a →
      (R.degree a = 10 ∧ 6 = (clients R a).card) ∨
      (11 ≤ R.degree a ∧ R.degree a ≤ 12 ∧ clients R a = lights R (R.neighborFinset a))) := by
  have sub := clients_sub R a
  have cc := card_le_card sub
  have lim := card_le_card (sub.trans (show lights R (R.neighborFinset a) ⊆
    R.neighborFinset a from filter_subset _ _))
  rw [card_neighborFinset_eq_degree] at lim
  unfold debit wt fee
  by_cases ten : R.degree a = 10
  · have := ten_clients k m resp ten thin.1
    rw [if_pos ten.ge,if_pos ten]
    refine ⟨by omega,fun h => .inl ⟨ten,by omega⟩⟩
  by_cases eleven : R.degree a = 11
  · rw [if_pos (by omega),if_neg ten]
    by_cases few : 7 ≤ (clients R a).card
    · have t := eleven_clients k m resp eleven thin.1 few
      have eq := eq_of_subset_of_card_le sub (t.trans few)
      exact ⟨by omega,fun _ => .inr ⟨eleven.ge,by omega,eq⟩⟩
    omega
  by_cases med : 12 ≤ R.degree a ∧ R.degree a ≤ 13
  · have t := twelve_thirteen k m resp med.1 med.2 thin.1
    rw [if_pos (by omega),if_neg ten]
    refine ⟨by omega,fun eq => .inr ⟨by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩⟩
  split_ifs <;> omega


theorem thin_density (k : R.CliqueFree 4) (m : Minimal R) (thin : Thin R)
    (top : ∀ y ∈ sites R, R.degree y ≤ 15) (pos : 0 < order R) :
    2*(order R : ℤ) < 3*exc R := by
  have resp := responds67 k m top
  have surv {x} (dx : R.degree x = 8) := eight_survives k m thin dx (resp x)
  have point (y) (hy : y ∈ sites R) : debit R y + 6 ≤ 9*wt R y + received R y := by
    by_cases l : R.degree y = 8
    · simpa [debit,l,received,wt] using eight_charge k m l (surv l)
    have := minimum k m hy
    exact (charge_cap k m thin (resp y) (by omega)).1.trans (Nat.le_add_right ..)
  by_contra! low
  rw [exc,Relabel.mass_size] at low
  have eq (i) (hi : i ∈ sites R) :
      debit R i + 6 = 9*wt R i + received R i := by
    refine (sum_eq_sum_iff_of_le point).mp (le_antisymm (sum_le_sum point) ?_) i hi
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sites_card,total_fee]
    have e := total_load k m
    unfold load at e
    omega
  have full (i) (di : R.degree i = 8) :
      (∑ y ∈ sources R (R.neighborFinset i), fee R y) ≤ 6 := by
    have h := eq i (mem_sites.mpr (R.mem_support.mp
      ((R.degree_pos_iff_mem_support i).mp (by omega))))
    simp [received,wt,di,debit] at h
    omega
  have tight (y) (hy : y ∈ sites R) (l : 9 ≤ R.degree y) := by
    have h := eq y hy
    rw [received,if_neg (by omega),Nat.add_zero] at h
    exact (charge_cap k m thin (resp y) l).2 h
  have no (y) (hy : y ∈ sites R) : R.degree y ≠ 9 := by
    intro l
    rcases tight y hy l.ge with h|h <;> omega
  have tall (y) (hy : y ∈ sites R) (l : 9 ≤ R.degree y) :
      11 ≤ R.degree y ∧ R.degree y ≤ 12 ∧ clients R y = lights R (R.neighborFinset y) := by
    refine (tight y hy l).resolve_left ?_
    rintro ⟨ten,sz⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (clients R y).card by omega)
    obtain ⟨lit,s⟩ := (charge_iff R x y).mpr ⟨by omega,hx⟩
    have t := equality_sources k m lit (surv lit)
      (fun i hi => no i (neighbors_in R _ hi)) (full x lit)
    have := t.2 y s
    omega
  have enough := light_count (Subset.refl (sites R)) k m
  rw [sites_card] at enough
  have := total_load k m
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (lights R (sites R)).card by omega)
  have dx := (mem_filter.mp hx).2
  have same : heavy R (R.neighborFinset x) = sources R (R.neighborFinset x) := by
    apply Subset.antisymm _ (source_sub ..)
    intro y hy
    obtain ⟨j,u⟩ := mem_filter.mp hy
    obtain ⟨lo,_,p⟩ := tall y (neighbors_in R x j) u
    apply ((charge_iff R x y).mpr ⟨by omega,?_⟩).2
    rw [p]
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp j).symm,dx⟩
  apply (strict_eight k m dx (surv dx) same _).not_ge (full x dx)
  intro y hy
  by_cases l : 9 ≤ R.degree y
  · exact (tall y (neighbors_in R _ hy) l).2.1
  omega

end

end
end Erdos151.GeneralLower.Order27
