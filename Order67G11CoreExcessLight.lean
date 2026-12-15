import Order67G11CoreExcessBase

/-! A four-codegree edge at an eight-valent vertex comes with a second
such edge. Their endpoints share exactly two leaves in this link. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

structure Certificates where
  t : Tree 8
  u : Tree 9
  ht : valid 0 0 t = true
  hu : valid 0 0 u = true

def Shared (Q : SimpleGraph (Fin n)) (v x y z : Fin n) :=
  Q.Adj v z ∧ Q.Adj x z ∧ Q.Adj y z

def Twins (Q : SimpleGraph (Fin n)) (v x y : Fin n) :=
  ∃ z w, z ≠ w ∧ Shared Q v x y z ∧ Shared Q v x y w ∧ cd Q v z = 2 ∧ cd Q v w = 2

structure Light (Q : SimpleGraph (Fin n)) (v : Fin n) : Prop where
  bound : score Q v ≤ 24
  loss : (∀ x, Q.Adj v x → cd Q v x ≠ 4) → ∀ x, Q.Adj v x → cd Q v x = 2 → score Q v ≤ 22
  mate : ∀ x, Q.Adj v x → 4 ≤ cd Q v x →
    cd Q v x = 4 ∧ ∃ y, x ≠ y ∧ Q.Adj v y ∧ cd Q v y = 4
  pair : ∀ x y, Q.Adj v x → Q.Adj v y → x ≠ y → cd Q v x = 4 → cd Q v y = 4 →
    ¬ Q.Adj x y ∧ Twins Q v x y ∧ ∀ z, Shared Q v x y z → cd Q v z = 2
  converse : ∀ x y, Q.Adj v x → Q.Adj v y → x ≠ y → Twins Q v x y →
    cd Q v x = 4 ∧ cd Q v y = 4

theorem Chart.light_at (ch : Chart Q v 8) : Light Q v := by
  let A := rel (Q.comap ch.f)
  let d := deg A
  have ok : light A = true := ch.ok
  simp only [light,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨up,loss⟩,row⟩ := ok
  have atD (i) : d i = cd Q v (ch.f i) := ch.degree i
  have atA {i j} : A i j = true ↔ Q.Adj (ch.f i) (ch.f j) := by
    change decide _ = true ↔ _
    exact decide_eq_true_iff
  let leaves (i j k : Fin 8) := A i k && A j k && d k == 2
  have leaf (i j k : Fin 8) : leaves i j k = true ↔
      Shared Q v (ch.f i) (ch.f j) (ch.f k) ∧ cd Q v (ch.f k) = 2 := by
    simp only [leaves,Bool.and_eq_true,beq_iff_eq,atA,atD,Shared,ch.adj,true_and]
  have twin (i j : Fin 8) : 2 ≤ count (leaves i j) ↔ Twins Q v (ch.f i) (ch.f j) := by
    rw [count_eq]
    constructor
    · intro h
      obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp h
      obtain ⟨a,b⟩ := (leaf i j z).mp (mem_filter.mp hz).2
      obtain ⟨c,e⟩ := (leaf i j w).mp (mem_filter.mp hw).2
      exact ⟨_,_,ch.inj.ne ne,a,c,b,e⟩
    · rintro ⟨z,w,ne,a,b,c,e⟩
      obtain ⟨u,rfl⟩ := ch.onto z a.1
      obtain ⟨t,rfl⟩ := ch.onto w b.1
      exact one_lt_card.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,(leaf _ _ _).mpr ⟨a,c⟩⟩,
        t,mem_filter.mpr ⟨mem_univ _,(leaf _ _ _).mpr ⟨b,e⟩⟩,ne ∘ congrArg ch.f⟩
  have line (i) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp row i (List.mem_finRange _))
  refine ⟨ch.total.symm.trans_le up,?_,?_,?_,?_⟩
  · intro no x vx h
    rcases loss with (a|b)|c
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp a
      exact (no _ (ch.adj i) ((atD i).symm.trans (beq_iff_eq.mp hi))).elim
    · obtain ⟨i,rfl⟩ := ch.onto x vx
      exact (bne_iff_ne.mp (List.all_eq_true.mp b i (List.mem_finRange _)) ((atD i).trans h)).elim
    · exact ch.total.symm.trans_le c
  · intro x vx h
    obtain ⟨i,rfl⟩ := ch.onto x vx
    have a := (Bool.or_eq_true_iff.mp (line i).1).resolve_left
      (fun z => (Nat.not_succ_le_self 3) (h.trans ((atD i).symm.trans_le (of_decide_eq_true z))))
    obtain ⟨e,r⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp r
    obtain ⟨ne,t⟩ := Bool.and_eq_true_iff.mp hj
    exact ⟨(atD i).symm.trans (beq_iff_eq.mp e),_,ch.inj.ne (bne_iff_ne.mp ne),ch.adj j,
      (atD j).symm.trans (beq_iff_eq.mp t)⟩
  · intro x y vx vy ne p q
    obtain ⟨i,rfl⟩ := ch.onto x vx
    obtain ⟨j,rfl⟩ := ch.onto y vy
    have a := List.all_eq_true.mp (line i).2 j (List.mem_finRange _)
    have di : deg A i = 4 := (atD i).trans p
    have dj : deg A j = 4 := (atD j).trans q
    simp only [show i ≠ j from ne ∘ congrArg ch.f,beq_iff_eq,di,dj,decide_eq_true_eq,
      Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',true_and,false_or,
      ↓reduceIte] at a
    refine ⟨?_,(twin i j).mp a.1.2,?_⟩
    · exact fun e => Bool.noConfusion (a.1.1.symm.trans (atA.mpr e))
    · intro z hz
      obtain ⟨k,rfl⟩ := ch.onto z hz.1
      have h := List.all_eq_true.mp a.2 k (List.mem_finRange _)
      simpa [atA.mpr hz.2.1,atA.mpr hz.2.2,show deg A k = _ from atD k] using h
  · intro x y vx vy ne h
    obtain ⟨i,rfl⟩ := ch.onto x vx
    obtain ⟨j,rfl⟩ := ch.onto y vy
    have a := List.all_eq_true.mp (line i).2 j (List.mem_finRange _)
    by_contra hn
    have fail : ¬(deg A i = 4 ∧ deg A j = 4) :=
      fun e => hn ⟨(atD i).symm.trans e.1,(atD j).symm.trans e.2⟩
    have small : count (leaves i j) ≤ 1 := by
      simpa only [leaves,d,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,
        show i ≠ j from ne ∘ congrArg ch.f,fail,↓reduceIte,false_or,decide_eq_true_eq] using a
    exact (Nat.not_succ_le_self 1) (((twin i j).mpr h).trans small)

theorem light_of_eight (cert : Certificates) (core : Critical G Q) (hv : Q.degree v = 8) :
    Light Q v := by
  have mem : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨ch⟩ := chart_exists core mem hv (by decide) cert.t cert.ht
  exact ch.light_at

#print axioms light_of_eight
end Erdos151.Order67.G11Core.Excess
