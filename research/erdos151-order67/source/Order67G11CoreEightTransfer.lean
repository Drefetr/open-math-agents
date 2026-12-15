import Order67G11CoreEightCover

/-! Match the fee on each high-light edge and count the triangles
charged to its light endpoint. -/
namespace Erdos151.Order67.G11Core.Eight
open Finset SimpleGraph Excess Six
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

noncomputable def mark (Q : SimpleGraph (Fin n)) (x : Fin n) := decide (9 ≤ Q.degree x)

noncomputable def fee (Q : SimpleGraph (Fin n)) (h l : Fin n) :=
  if Q.Adj h l ∧ mark Q h = true ∧ mark Q l = false then weight (cd Q h l) else 0

noncomputable def unitCost (Q : SimpleGraph (Fin n)) (h l t : Fin n) : Nat :=
  if Q.Adj h t ∧ Q.Adj l t ∧ mark Q t = false ∧
    ((cd Q l h = 4) ↔ (cd Q l t = 3)) then 1 else 0

noncomputable def paid (Q : SimpleGraph (Fin n)) (h l : Fin n) :=
  if Q.Adj h l ∧ mark Q h = true ∧ mark Q l = false then
    ∑ t ∈ active Q, unitCost Q h l t else 0

theorem endpoint {v : Fin n} (core : Critical G Q) (hv : v ∈ active Q)
    (lo : mark Q v = false) : Q.degree v = 8 := by
  have := core.positive v hv
  have u : ¬9 ≤ Q.degree v := of_decide_eq_false lo
  omega

theorem cap (core : Critical G Q) {x : Fin n} (vx : Q.Adj v x) (lo : mark Q x = false) :
    cd Q v x ≤ 4 := by
  have dx := endpoint core (active_of_adj vx) lo
  have h := light_of_eight ⟨plan8,plan9,checked8,checked9⟩ core dx
  rw [cd_symm]
  by_contra! gt
  have := (h.mate _ vx.symm (by omega)).1
  omega

theorem lowcap (core : Critical G Q) {x : Fin n} (vx : Q.Adj v x)
    (dv : Q.degree v = 8) (lo : mark Q x = false) :
    cd Q v x ≤ 3 := by
  have dx := endpoint core (active_of_adj vx) lo
  have := cap core vx lo
  by_contra! gt
  exact DegreeEight.no_codegree_four_core8 Q core.four core.oma_bad core.oma_del vx dv dx
    ((DegreeEight.link_degree_eq_filter Q v ⟨_,vx⟩).trans (show cd Q v x = 4 by omega))

theorem chart_sum (ch : Chart Q v m) (g : Fin n → Nat)
    (out : ∀ x, ¬Q.Adj v x → g x = 0) :
    ∑ i, g (ch.f i) = ∑ x ∈ active Q, g x := by
  have sub : Q.neighborFinset v ⊆ active Q := fun x hx => active_of_adj ((Q.mem_neighborFinset _ _).mp hx)
  rw [← sum_subset sub (fun x _ hx => out x (fun e => hx ((Q.mem_neighborFinset _ _).mpr e)))]
  refine sum_bij (fun i _ => ch.f i) (fun i _ => (Q.mem_neighborFinset _ _).mpr (ch.adj i))
    (fun _ _ _ _ e => ch.inj e) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨i,rfl⟩ := ch.onto x ((Q.mem_neighborFinset _ _).mp hx)
  exact ⟨i,mem_univ _,rfl⟩

noncomputable abbrev adj (ch : Chart Q v m) := rel (Q.comap ch.f)
noncomputable abbrev tags (ch : Chart Q v m) (i : Fin m) := mark Q (ch.f i)

theorem adeg (ch : Chart Q v m) (i) : deg (adj ch) i = cd Q v (ch.f i) := ch.degree i
theorem aedge (ch : Chart Q v m) (i j) : adj ch i j = true ↔ Q.Adj (ch.f i) (ch.f j) := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem fee_low (ch : Chart Q v m) (lv : mark Q v = false) :
    fees (adj ch) (tags ch) = ∑ x ∈ active Q, fee Q x v := by
  rw [fees,← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange,
    ← chart_sum ch (fun x => fee Q x v) (fun x h => if_neg (fun t => h t.1.symm))]
  exact sum_congr rfl fun i _ => by simp [fee,(ch.adj i).symm,lv,adeg,cd_symm Q (ch.f i) v,tags]

theorem fee_high (ch : Chart Q v m) (hv : mark Q v = true) :
    fees (adj ch) (fun i => !(tags ch i)) = ∑ x ∈ active Q, fee Q v x := by
  rw [fees,← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange,
    ← chart_sum ch (fee Q v) (fun x h => if_neg (fun t => h t.1))]
  exact sum_congr rfl fun i _ => by simp [fee,ch.adj,hv,adeg,tags]

theorem paid_low (ch : Chart Q v m) (lv : mark Q v = false) :
    ((List.finRange m).map (payment (adj ch) (tags ch))).sum =
      ∑ x ∈ active Q, paid Q x v := by
  rw [← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange,
    ← chart_sum ch (fun x => paid Q x v) (fun x h => if_neg (fun t => h t.1.symm))]
  apply sum_congr rfl
  intro i _
  simp only [payment,paid,(ch.adj i).symm,lv,true_and,and_true,tags]
  split
  · rw [count_eq,card_filter,← chart_sum ch (unitCost Q (ch.f i) v)
      (fun x h => if_neg (fun t => h t.2.1))]
    exact sum_congr rfl fun j _ => by
      simp [unitCost,ch.adj,adeg,aedge,and_assoc]
  · rfl

#print axioms paid_low
end Erdos151.Order67.G11Core.Eight
