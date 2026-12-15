import Order67G11CoreExcessHubs

/-! Score bounds at a hub. When the two hubs are nonadjacent, each
discharged unit is paid for by a common neighbour with reduced score. -/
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

namespace Hubs
variable (h : Hubs G Q a b)
include h

theorem adjacent (ab : Q.Adj a b) :
    score Q a < 27 ∨ (cd Q a b = 4 ∧ score Q a = 28) := by
  obtain ⟨ch⟩ := h.chart
  obtain ⟨i,hi⟩ := ch.onto b ab
  let A := rel (Q.comap ch.f)
  have ok : heavy A = true := ch.ok
  simp only [heavy,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with sm|⟨row,_⟩
  · exact Or.inl (ch.total.symm.trans_lt sm)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp row i (List.mem_finRange _)) with z|z
  · obtain ⟨j,_,hj⟩ := List.any_eq_true.mp z
    obtain ⟨ne,d⟩ := Bool.and_eq_true_iff.mp hj
    have aj := ch.adj j
    have dj := h.rest _ (active_of_adj aj) aj.ne.symm
      (fun e => bne_iff_ne.mp ne (ch.inj (e.trans hi.symm)))
    have low : 4 ≤ cd Q (ch.f j) a :=
      (of_decide_eq_true d).trans ((ch.degree j).trans (cd_symm Q _ _)).le
    exact ((h.apart (h.both dj aj.symm low)).1 ab).elim
  · obtain ⟨d,g⟩ := Bool.and_eq_true_iff.mp z
    rw [← hi]
    exact .inr ⟨(ch.degree i).symm.trans (beq_iff_eq.mp d),
      ch.total.symm.trans (beq_iff_eq.mp g)⟩

theorem separate (ab : ¬Q.Adj a b) :
    score Q a < 27 + ((active Q).filter (Charged Q a b)).card := by
  obtain ⟨ch⟩ := h.chart
  let A := rel (Q.comap ch.f)
  let C (i : Fin 9) := decide (Q.Adj b (ch.f i))
  have atC (i) : C i = true ↔ Q.Adj b (ch.f i) := decide_eq_true_iff
  have atA {i j} : A i j = true ↔ Q.Adj (ch.f i) (ch.f j) := by
    change decide _ = true ↔ _
    exact decide_eq_true_iff
  have atD (i) (d : 4 ≤ deg A i) : Both Q a b (ch.f i) := by
    have ai := ch.adj i
    have di := h.rest _ (active_of_adj ai) ai.ne.symm
      (fun e => ab (e ▸ ai))
    exact h.both di ai.symm (d.trans ((ch.degree i).trans (cd_symm Q _ _)).le)
  have inv (i) (d : deg A i ≠ 4) : ¬Both Q a b (ch.f i) :=
    fun u => d ((ch.degree i).trans u.2.2.1)
  have ok : heavy A = true := ch.ok
  simp only [heavy,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with sm|⟨_,big|rows⟩
  · exact (ch.total.symm.trans_lt sm).trans_le (Nat.le_add_right _ _)
  · obtain ⟨i,_,di⟩ := List.any_eq_true.mp big
    have ge : 5 ≤ deg A i := of_decide_eq_true di
    have eq := (ch.degree i).trans (atD i (by exact le_trans (by decide : 4 ≤ 5) ge)).2.2.1
    exact (Nat.not_succ_le_self 4 (ge.trans eq.le)).elim
  obtain ⟨s,hs,eq⟩ := bits C
  have q := List.all_eq_true.mp rows s (List.mem_range.mpr hs)
  rw [eq,quota,Bool.or_eq_true] at q
  rcases q with fail|bound
  · exfalso
    rw [Bool.not_eq_true'] at fail
    apply Bool.false_ne_true
    rw [← fail,List.all_eq_true]
    intro i _
    split
    next ok =>
      have d := beq_iff_eq.mp ok
      have u := atD i d.ge
      obtain ⟨x,y,ne,vx,vy,_⟩ := (h.apart u).2.1
      obtain ⟨j,rfl⟩ := ch.onto x vx.2.1
      obtain ⟨k,rfl⟩ := ch.onto y vy.2.1
      rw [Bool.and_eq_true,atC,decide_eq_true_eq,count_eq]
      exact ⟨u.2.1,one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
        Bool.and_eq_true_iff.mpr ⟨atA.mpr vx.1,(atC j).mpr vx.2.2⟩⟩,k,
        mem_filter.mpr ⟨mem_univ _,Bool.and_eq_true_iff.mpr ⟨atA.mpr vy.1,
          (atC k).mpr vy.2.2⟩⟩,ne ∘ congrArg ch.f⟩⟩
    next bad =>
      rw [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,touch,count_eq]
      by_cases c : C i = true
      · right
        by_contra! fail
        obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp fail
        obtain ⟨ij,dj⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
        obtain ⟨ik,dk⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hk).2
        exact ne (ch.inj (h.unique (ch.adj i) ((atC i).mp c)
          (inv i (fun e => bad (beq_iff_eq.mpr e))) (atA.mp ij) (atD j (beq_iff_eq.mp dj).ge)
          (atA.mp ik) (atD k (beq_iff_eq.mp dk).ge)))
      · exact .inl (Bool.eq_false_iff.mpr c)
  · rw [decide_eq_true_eq,count_eq] at bound
    refine (ch.total.symm.trans_lt bound).trans_le (Nat.add_le_add_left ?_ 27)
    rw [← card_image_of_injective _ ch.inj]
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have f := (mem_filter.mp hi).2
    simp only [paid,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,touch,count_eq] at f
    obtain ⟨⟨c,d⟩,t⟩ := f
    obtain ⟨j,hj⟩ := card_pos.mp t
    obtain ⟨ij,dj⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨active_of_adj (ch.adj i),ch.adj i,(atC i).mp c,
      inv i d,_,atD j (beq_iff_eq.mp dj).ge,atA.mp ij⟩

#print axioms separate
end Hubs
end Erdos151.Order67.G11Core.Excess
