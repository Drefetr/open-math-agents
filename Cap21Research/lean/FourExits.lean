import ExtraEdges

/-! A small extra boundary would confine a witness with too little excess. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

private theorem active_neighbour (w : Witness G Q) {i j} (e : Q.Adj i j) : j ∈ activeSet G :=
  mem_filter.mpr ⟨mem_univ _,Q,w,i,e.symm⟩

theorem no_confined (h4 : G.CliqueFree 4) (bound : graphDegree G x ≤ 23)
    (eight : ∀ i ∈ K, into (markedGraph G) (activeSet G) i = 8)
    (w : Witness G Q) (small : sites Q ⊆ insert x K) : False := by
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  have each (i) (hi : i ∈ sites Q) : wt Q i ≤ if i = x then 15 else 0 := by
    unfold wt
    split
    · rename_i eq
      subst i
      have le : Q.degree x ≤ G.degree x := by
        rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
        exact card_le_card fun j hj => (mem_neighborFinset _ _ _).mpr
          (w.1 ((mem_neighborFinset _ _ _).mp hj)).1
      rw [DirectBand.degree_eq] at bound
      omega
    · rename_i ne
      have h := eight i ((mem_insert.mp (small hi)).resolve_left ne)
      have eq := full_eight h4 w hi h
      rw [into_card,← eq,card_neighborFinset_eq_degree] at h
      omega
  have le : load Q (sites Q) ≤ 15 := by
    apply (sum_le_sum each).trans
    rw [sum_ite_eq']
    split <;> decide
  have mass := (intrinsic20 h4 w).2
  rw [exc,Relabel.mass_size] at mass
  have := total_load free w.2
  omega

private theorem star {E : Finset (Fin n × Fin n)} (x : Fin n)
    (pair : ∀ i j, (i,j) ∈ E → ∀ a b, (a,b) ∈ E → i = a ∨ j = b) :
    (∃ v, ∀ i j, (i,j) ∈ E → i = v) ∨ (∃ v, ∀ i j, (i,j) ∈ E → j = v) := by
  by_cases h : E.Nonempty
  · obtain ⟨⟨a,b⟩,ab⟩ := h
    by_cases left : ∀ i j, (i,j) ∈ E → i = a
    · exact Or.inl ⟨a,left⟩
    push Not at left
    obtain ⟨c,d,cd,ne⟩ := left
    have eq := (pair c d cd a b ab).resolve_left ne
    subst d
    right
    refine ⟨b,fun i j ij => ?_⟩
    exact (pair i j ij a b ab).elim (fun e => (pair i j ij c b cd).resolve_left
      (fun f => ne (f.symm.trans e))) id
  exact Or.inl ⟨x,fun i j e => (h ⟨_,e⟩).elim⟩

/-- No star with at most three edges can support a nonempty layer. -/
theorem four_exits (h4 : G.CliqueFree 4) (bound : graphDegree G x ≤ 23)
    (sub : K ⊆ activeSet G) (eight : ∀ i ∈ K, into (markedGraph G) (activeSet G) i = 8)
    (hit : K.Nonempty) : 4 ≤ (extras G K x).card := by
  by_contra! small
  have few : (extras G K x).card ≤ 3 := by omega
  have liftEdge {Q : SimpleGraph (Fin n)} (w : Witness G Q) {i j}
      (hi : i ∈ K) (e : Q.Adj i j) (off : j ∉ K) (ne : j ≠ x) :
      (i,j) ∈ extras G K x :=
    mem_extras.mpr ⟨hi,ne,active_neighbour w e,off,w.1 e⟩
  obtain ⟨y,hy⟩ := hit
  obtain ⟨Q,w,j,e⟩ := (mem_filter.mp (sub hy)).2
  rcases star (E:=extras G K x) x (fun _ _ a _ _ b => no_matching h4 sub eight few a b) with
    ⟨v,left⟩ | ⟨v,right⟩
  · have size : 2 ≤ K.card := by
      let B := (activeSet G \ K).erase x
      have le : into (markedGraph G) B y ≤ 3 := by
        have total : cutMass (markedGraph G) K B ≤ 3 := by
          rw [cutMass_card]
          exact_mod_cast few
        exact (single_le_sum (f:=into (markedGraph G) B) (fun _ _ => into_nonneg ..) hy).trans total
      have contain : (activeSet G).filter ((markedGraph G).Adj y) ⊆
          insert x (K ∪ B.filter ((markedGraph G).Adj y)) := by
        intro i hi
        obtain ⟨ia,yi⟩ := mem_filter.mp hi
        by_cases ix : i = x
        · exact mem_insert.mpr (.inl ix)
        by_cases ik : i ∈ K
        · exact mem_insert_of_mem (mem_union_left _ ik)
        exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
          ⟨mem_erase.mpr ⟨ix,mem_sdiff.mpr ⟨ia,ik⟩⟩,yi⟩))
      have hi := (card_le_card contain).trans (card_insert_le ..)
      have hi' := card_union_le K (B.filter ((markedGraph G).Adj y))
      have hy8 := eight y hy
      rw [into_card] at hy8 le
      omega
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (K.erase v).card by
      rw [card_erase_eq_ite]; split <;> omega)
    obtain ⟨R,m,i,ui⟩ := (mem_filter.mp (sub (mem_erase.mp hu).2)).2
    apply no_confined h4 bound eight m
    by_cases vk : v ∈ K
    · have conf := two_exit (x:=x) (z:=v) m.2 hu ⟨i,ui⟩ (by
        intro a ha b ab
        obtain ⟨ne,ak⟩ := mem_erase.mp ha
        rw [insert_erase vk]
        by_cases bx : b = x
        · exact mem_insert.mpr (.inl bx)
        exact mem_insert_of_mem (by
          by_contra off
          exact ne (left _ _ (liftEdge m ak ab off bx))))
      rwa [insert_erase vk] at conf
    exact single_exit m.2 (mem_erase.mp hu).2 ⟨i,ui⟩ fun a ak b ab =>
      mem_insert.mpr (or_iff_not_imp_left.mpr fun bx => by
        by_contra off
        exact vk ((left _ _ (liftEdge m ak ab off bx)) ▸ ak))
  · have conf := two_exit (x:=x) (z:=v) w.2 hy ⟨j,e⟩ (by
      intro a ak b ab
      by_cases bx : b = x
      · exact mem_insert.mpr (.inl bx)
      exact mem_insert_of_mem (mem_insert.mpr (or_iff_not_imp_right.mpr
        (fun off => right _ _ (liftEdge w ak ab off bx)))))
    apply no_confined h4 bound eight w
    intro i hi
    by_contra off
    simp only [mem_insert,not_or] at off
    have iv := ((mem_insert.mp (conf hi)).resolve_left off.1)
    have cb : Q.neighborFinset i ⊆ insert x (K.filter ((markedGraph G).Adj i)) := by
      intro a ha
      have ia := (mem_neighborFinset _ _ _).mp ha
      refine mem_insert.mpr (or_iff_not_imp_left.mpr fun ax => mem_filter.mpr ⟨?_,w.1 ia⟩)
      have av := (mem_insert.mp (conf (member ia.symm))).resolve_left ax
      exact (mem_insert.mp av).resolve_left fun eq =>
        ia.ne (((mem_insert.mp iv).resolve_right off.2).trans eq.symm)
    have le : into (markedGraph G) K i ≤ 3 := by
      let B := (activeSet G \ K).erase x
      have ib : i ∈ B := mem_erase.mpr ⟨off.1,mem_sdiff.mpr ⟨active_neighbour w
        (Classical.choose_spec (mem_sites.mp hi)).symm,off.2⟩⟩
      have total : cutMass (markedGraph G) B K ≤ 3 := by
        rw [cross_comm,cutMass_card]
        exact_mod_cast few
      exact (single_le_sum (f:=into (markedGraph G) K) (fun _ _ => into_nonneg ..) ib).trans total
    have deg := Order27.minimum (h4.anti (fun _ _ a => (w.1 a).1)) w.2 hi
    have tot := (card_le_card cb).trans (card_insert_le ..)
    rw [into_card] at le
    rw [card_neighborFinset_eq_degree] at tot
    omega

#print axioms no_confined
#print axioms four_exits
end
end Erdos151.Adaptive.Component
