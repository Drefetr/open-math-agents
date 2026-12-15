import Order67G11CoreExcessRank

/-! For adjacent hubs the only possible extra triangle lies on their
common edge. Each missing triangle would cause a loss at both endpoints. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y a b : Fin n}

namespace Hubs
variable (h : Hubs G Q a b)
include h

theorem adjacent_four (ab : Q.Adj a b) : cd Q a b = 4 := by
  by_contra ne
  have p := (h.adjacent ab).resolve_right (fun t => ne t.1)
  have q := (h.swap.adjacent ab.symm).resolve_right (fun t => ne ((cd_symm Q _ _).trans t.1))
  have up : ∑ x ∈ active Q \ {a,b}, score Q x ≤ ∑ _x ∈ active Q \ {a,b}, 24 := by
    apply sum_le_sum
    intro x hx
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hx
    exact (h.light (h.rest x hx.1 hx.2.1 hx.2.2)).bound
  rw [sum_const,smul_eq_mul] at up
  obtain ⟨r,d,t⟩ := h.totals
  omega

theorem adjacent_false (ab : Q.Adj a b) : False := by
  let S := active Q \ {a,b}
  let W (v x : Fin n) := 3 + if (v = a ∧ x = b) ∨ (v = b ∧ x = a) then 1 else 0
  let U (v : Fin n) := ∑ x ∈ Q.neighborFinset v, W v x
  have ne := h.ne
  have ua : U a = 28 := by
    simp [U,W,ne,sum_add_distrib,h.da,show (Q.neighborFinset a).filter (fun x => x = b) = {b} from by ext; simp; grind]
  have ub : U b = 28 := by
    simp [U,W,ne.symm,sum_add_distrib,h.db,show (Q.neighborFinset b).filter (fun x => x = a) = {a} from by
      have := ab.symm; ext; simp; grind]
  have us (v) (hv : v ∈ S) : U v = 24 := by
    simp only [S,mem_sdiff,mem_insert,mem_singleton,not_or] at hv
    simp [U,W,hv.2.1,hv.2.2,h.rest v hv.1 hv.2.1 hv.2.2]
  have low (v x) (vx : Q.Adj v x) (p : v ≠ a) (q : v ≠ b) : cd Q v x ≤ 3 := by
    by_contra! d
    have hv := h.rest _ (active_of_adj vx.symm) p q
    exact (h.apart (h.both hv vx d)).1 ab
  have four := h.adjacent_four ab
  have le (v x) (vx : Q.Adj v x) : cd Q v x ≤ W v x := by
    by_cases p : v = a ∨ v = b
    · by_cases q : x = a ∨ x = b
      · rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
          first | exact (vx.ne rfl).elim | simp [W,four,(cd_symm Q _ _).trans four]
      · rw [cd_symm]
        exact (low x v vx.symm (not_or.mp q).1 (not_or.mp q).2).trans (Nat.le_add_right _ _)
    · exact (low v x vx (not_or.mp p).1 (not_or.mp p).2).trans (Nat.le_add_right _ _)
  have upper (v) : score Q v ≤ U v :=
    sum_le_sum fun x hx => le v x ((Q.mem_neighborFinset _ _).mp hx)
  have strict {v x} (vx : Q.Adj v x) (lt : cd Q v x < W v x) : score Q v + 2 ≤ U v := by
    have lose : score Q v < U v :=
      sum_lt_sum (fun y hy => le v y ((Q.mem_neighborFinset _ _).mp hy))
        ⟨x,(Q.mem_neighborFinset _ _).mpr vx,lt⟩
    have parity : score Q v = 2 * ((Q.cliqueFinset 3).filter (fun t => v ∈ t)).card :=
      FullNeighborhood.Case53Support.link_eq_twice_tri Q v
    by_cases e : v = a ∨ v = b
    · rcases e with rfl|rfl <;> omega
    · have := us v (mem_sdiff.mpr ⟨active_of_adj vx.symm,by simpa using e⟩)
      omega
  have total : ∑ x ∈ active Q, U x = 56 + 24*S.card := by
    rw [h.split_sum,ua,ub]
    have ss : ∑ x ∈ S, U x = ∑ _x ∈ S, 24 := sum_congr rfl us
    rw [ss,sum_const,smul_eq_mul,mul_comm _ 24]
  obtain ⟨r,ge,eq⟩ := score_total h.core
  have lower := h.totals
  have demand : 54+24*S.card ≤ 6*r := by
    obtain ⟨z,p,q⟩ := lower
    rw [h.split_sum] at eq
    unfold S
    omega
  have ex : ∃ v x, Q.Adj v x ∧ cd Q v x < W v x := by
    by_contra! no
    have eq' : U = score Q := by
      funext v
      exact sum_congr rfl fun x hx => le_antisymm
        (no v x ((Q.mem_neighborFinset _ _).mp hx)) (le v x ((Q.mem_neighborFinset _ _).mp hx))
    rw [eq',eq] at total
    omega
  obtain ⟨v,x,vx,lt⟩ := ex
  have swaplt : cd Q x v < W x v := by
    rw [cd_symm]
    simpa only [W,and_comm,or_comm] using lt
  let D (v) := U v - score Q v
  have sub : ({v,x} : Finset _) ⊆ active Q := by
    exact insert_subset (active_of_adj vx.symm) (singleton_subset_iff.mpr (active_of_adj vx))
  have sum : ∑ z ∈ ({v,x} : Finset _), D z ≤ ∑ z ∈ active Q, D z :=
    sum_le_sum_of_subset sub
  rw [sum_insert (by simpa using vx.ne : v ∉ ({x} : Finset _)), sum_singleton] at sum
  have diff : ∑ z ∈ active Q, (D z + score Q z) = ∑ z ∈ active Q, U z :=
    sum_congr rfl fun z _ => Nat.sub_add_cancel (upper z)
  rw [sum_add_distrib,total,eq] at diff
  unfold D at sum diff
  have := strict vx lt
  have := strict vx.symm swaplt
  omega

end Hubs
end Erdos151.Order67.G11Core.Excess
