import Order67Generalisation13DominatingRootLowerLuna

/-! Group single-contact outsiders missing the chosen independent anchors by their repair vertex. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

private theorem restrict_safe {G : Graph} {A B : Finset (Fin 67)} (h : Safe G B) (s : A⊆B) : Safe G A :=
  ⟨fun a ha b hb c hc => h.1 a (s ha) b (s hb) c (s hc),fun a ha b hb => h.2 a (s ha) b (s hb)⟩

theorem independent_addable_union {G : Graph} {S A : Finset (Fin 67)} (hs : Safe G S)
    (hi : G.IsIndepSet A) (add : ∀ a∈A, Safe G (insert a S)) : Safe G (S∪A) := by
  constructor
  · intro x hx y hy z hz tri
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
    · exact hs.1 _ hx _ hy _ hz tri
    · exact (add z hz).1 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) z (mem_insert_self _ _) tri
    · exact (add y hy).1 x (mem_insert_of_mem hx) y (mem_insert_self _ _) z (mem_insert_of_mem hz) tri
    · exact hi hy hz tri.2.2.ne tri.2.2
    · exact (add x hx).1 x (mem_insert_self _ _) y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) tri
    · exact hi hx hz tri.2.1.ne tri.2.1
    · exact hi hx hy tri.1.ne tri.1
    · exact hi hx hy tri.1.ne tri.1
  · intro x hx y hy edge
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hs.2 _ hx _ hy edge
    · exact (add y hy).2 x (mem_insert_of_mem hx) y (mem_insert_self _ _) edge
    · exact (add x hx).2 x (mem_insert_self _ _) y (mem_insert_of_mem hy) edge
    · exact hi hx hy edge.1.ne edge.1

theorem missed_group_count (G : Graph) (S A M : Finset (Fin 67))
    (cap : ∀ T, Safe G T → T.card≤13) (safe : Safe G S) (ind : G.IsIndepSet A)
    (add : ∀ a∈A, Safe G (insert a S)) (sa : Disjoint S A) (sm : Disjoint S M) (am : Disjoint A M)
    (miss : ∀ x∈M, ∀ a∈A, ¬ G.Adj x a)
    (repair : ∀ x∈M, ∃ y∈S, Bare G y x ∧ Safe G (insert x (S.erase y))) :
    M.card ≤ S.card*(14-S.card-A.card) := by
  classical
  let rel (y x : Fin 67) := Bare G y x ∧ Safe G (insert x (S.erase y))
  let B (y : Fin 67) := M.filter (rel y)
  have row (y : Fin 67) (hy : y∈S) : (B y).card≤14-S.card-A.card := by
    have sub : B y ⊆ M := filter_subset _ _
    have hi : G.IsIndepSet (A∪B y : Finset (Fin 67)) := by
      intro x hx z hz hne hxz
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hz with hz|hz
      · exact ind hx hz hne hxz
      · exact miss z (sub hz) x hx hxz.symm
      · exact miss x (sub hx) z hz hxz
      · exact (mem_filter.mp hx).2.1.2 ⟨z,(mem_filter.mp hz).2.1.1.symm,hxz.symm⟩
    have hAdd (x : Fin 67) (hx : x∈A∪B y) : Safe G (insert x (S.erase y)) := by
      rcases mem_union.mp hx with hx|hx
      · exact restrict_safe (add x hx) (insert_subset_insert _ (erase_subset _ _))
      · exact (mem_filter.mp hx).2.2
    have u := cap _ (independent_addable_union (restrict_safe safe (erase_subset y S)) hi hAdd)
    rw [card_union_of_disjoint ((disjoint_union_right.mpr ⟨sa,sm.mono_right sub⟩).mono_left (erase_subset y S)),
      card_union_of_disjoint (am.mono_right sub),card_erase_of_mem hy] at u
    have hp := card_pos.mpr ⟨y,hy⟩
    omega
  have cols := sum_le_sum (s:=M) (f:=fun _ => 1) (g:=fun x => (S.filter fun y => rel y x).card)
    (fun x hx => by
      obtain ⟨y,hy,hr⟩ := repair x hx
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hr⟩⟩)
  have transpose : (∑ x∈M,(S.filter fun y => rel y x).card)=∑ y∈S,(B y).card := by
    simp only [B,card_filter]
    exact sum_comm
  rw [transpose] at cols
  simpa only [sum_const,smul_eq_mul,mul_one] using le_trans cols (sum_le_sum row)

#print axioms independent_addable_union
#print axioms missed_group_count
end Erdos151.Order67.G13