import Order67G11CoreExcessLight

/-! The one bit-mask lemma needed from Order67G11CoreExcessHeavy. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y a b : Fin n}

theorem bits {m : Nat} (p : Fin m → Bool) :
    ∃ s : Nat, s < 2^m ∧ (fun i : Fin m => s.testBit i.val) = p := by
  let val (L : List (Fin m)) := L.foldr (fun i x => (2^i.val ||| x : Nat)) 0
  have bit (L : List (Fin m)) (i : Fin m) :
      (val L).testBit i.val = true ↔ i ∈ L := by
    induction L with
    | nil => simp [val]
    | cons k L ih =>
      change ((2^k.val ||| val L : Nat).testBit i.val = true) ↔ _
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
        ih,List.mem_cons,Fin.val_inj,eq_comm (a:=i)]
  let u := val ((List.finRange m).filter p)
  refine ⟨u &&& (2^m - 1), Nat.and_le_right.trans_lt
    (Nat.sub_lt (by positivity) (by decide)),?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [i.isLt,u,bit]

end Erdos151.Order67.G11Core.Excess

/-! The tested eight-position links charge their triangle incidence to
neighbours of degree at least nine. Each link uses the actual degree
partition of the core. -/
namespace Erdos151.Order67.G11Core.Six
open Finset SimpleGraph Excess
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

def NoDiamond (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ {x y z w}, Q.degree x = 8 → Q.degree y = 8 → Q.degree z = 8 → Q.degree w = 8 →
    Q.Adj x y → Q.Adj x z → Q.Adj x w → Q.Adj y z → Q.Adj y w → z ≠ w → False

noncomputable def hubs (Q : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (active Q).filter fun x => 9 ≤ Q.degree x

noncomputable def contacts (Q : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Q.neighborFinset v).filter fun x => 9 ≤ Q.degree x

theorem light_bound (core : Critical G Q) (clean : NoDiamond Q) (hv : Q.degree v = 8) :
    2 ≤ (contacts Q v).card ∧ score Q v ≤ 16 + 2*(contacts Q v).card := by
  have av : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨ch⟩ := chart_exists core av hv (by decide) plan8 checked8
  let H (i : Fin 8) := decide (9 ≤ Q.degree (ch.f i))
  let A := rel (Q.comap ch.f)
  have low (i) (hi : H i = false) : Q.degree (ch.f i) = 8 := by
    have := core.positive _ (active_of_adj (ch.adj i))
    have nh : ¬ 9 ≤ Q.degree (ch.f i) := of_decide_eq_false hi
    omega
  have sparse : sparseAt A H = true := by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h : H i = true
    · simp [h]
    have hi := low i (Bool.eq_false_iff.mpr h)
    apply Bool.or_eq_true_iff.mpr
    right
    apply decide_eq_true
    rw [count_eq]
    refine card_le_one.mpr ?_
    intro j hj k hk
    obtain ⟨ij,jh⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
    obtain ⟨ik,kh⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hk).2
    have lj := low j (by simpa using jh)
    have lk := low k (by simpa using kh)
    by_contra ne
    exact clean hv hi lj lk (ch.adj i) (ch.adj j) (ch.adj k)
      (of_decide_eq_true ij) (of_decide_eq_true ik) (fun e => ne (ch.inj e))
  obtain ⟨s,hs,pattern⟩ := bits H
  have checked := List.all_eq_true.mp ch.budget s (List.mem_range.mpr hs)
  change (!(sparseAt A (fun i => s.testBit i.val)) ||
    decide (2 ≤ count (fun i : Fin 8 => s.testBit i.val) ∧
      mass A ≤ 16 + 2*count (fun i : Fin 8 => s.testBit i.val))) = true at checked
  have card : count H = (contacts Q v).card := by
    rw [count_eq]
    apply card_bij (fun i _ => ch.f i)
    · intro i hi
      exact mem_filter.mpr ⟨(Q.mem_neighborFinset _ _).mpr (ch.adj i),
        of_decide_eq_true (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ eq => ch.inj eq
    · intro x hx
      obtain ⟨near,deg⟩ := mem_filter.mp hx
      obtain ⟨i,rfl⟩ := ch.onto x ((Q.mem_neighborFinset _ _).mp near)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,decide_eq_true deg⟩,rfl⟩
  simpa only [pattern,sparse,Bool.not_true,Bool.false_or,decide_eq_true_eq,card,
    show mass A = score Q v from ch.total] using checked

theorem heavy_bound (core : Critical G Q) (hv : Q.degree v = 9) : score Q v ≤ 32 := by
  have av : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨ch⟩ := chart_exists core av hv (by decide) plan9 checked9
  exact ch.hub_bound

#print axioms light_bound
#print axioms heavy_bound
end Erdos151.Order67.G11Core.Six
