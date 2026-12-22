import Order67G11ElevenRootFiniteFiveRun

/-! The checked incidence, collision, and private-contact inequalities
use the same positive anchors and the same remaining full groups. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.Five
open Finset ZeroCover
open scoped Classical
local notation "V" => Fin 67

variable {D : Data 5} {g : Link 5} {s : State 5} {P : Finset V} {L : List Request}

theorem total_nodes (D : Data 5) :
    (∑ y ∈ D.S, (D.nodes y).length) = ∑ i, (Test5.anchors D i).card := by
  have e (y) : (D.nodes y).length = ∑ i, if D.belongs y i then 1 else (0 : Nat) := by
    rw [ZeroCover.Data.nodes,filter_count]
    simp
  simp_rw [e]
  rw [sum_comm]
  simp [Test5.anchors]

theorem number (good : D.Valid g) (h : Run D g s (positive D)) (i : Fin 5) :
    countAt s.picked i = (Test5.anchors D i).card := by
  rw [countAt,h.total]
  have eq : (positive D).filter (fun y => D.belongs y i) = Test5.anchors D i := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩
    · intro hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨pos_node good a b,b⟩
  simp [anchor,row,D.nodes_iff,eq]

theorem picked_nodes (good : D.Valid g) (h : Run D g s (positive D)) :
    (s.picked.map fun r => r.J.length).sum = ∑ y ∈ D.S, (D.nodes y).length := by
  rw [h.total]
  apply sum_subset (s₁:=positive D) (f:=fun y => (D.nodes y).length) (filter_subset _ _)
  intro y hy no
  by_contra ne
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (show D.nodes y ≠ [] by simpa using ne)
  exact no (pos_node good hy ((D.nodes_iff y i).mp hi))

theorem full_count (h : Run D g s (positive D)) (size : D.S.card = 11) :
    (Test5.filled D).card = 11-s.picked.length := by
  simpa only [leftover,Test5.filled] using h.count size

theorem bonus_sound (good : D.Valid g) (h : Run D g s (positive D))
    (size : D.S.card = 11) (cover : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    (ok : bonusAt g s.picked = true) : Test5.bonus D g := by
  simp only [bonusAt,sites,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
    List.all_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨size7,i,_,⟨ai,ri⟩,none⟩ := ok
  refine ⟨(full_count h size).trans size7,i,
    (number good h _).symm.trans ai,(filter_count (g i)).symm.trans ri,?_⟩
  intro j p
  exact Bool.false_ne_true ((none j (List.mem_finRange _)).symm.trans
    (cand_of_possible good h cover p))

theorem lower_toll (good : D.Valid g) (h : Run D g s (positive D))
    {pay : V → Nat} (req : Test5.required D g pay) :
    (s.picked.map (toll g s.twice)).sum ≤ ∑ y ∈ positive D, pay y := by
  rw [h.total]
  refine sum_le_sum fun y hy => max_le ?_ ((h.force good y).trans (req.1 _ (mem_filter.mp hy).1))
  split
  · next eq =>
    have one := req.2.1 y (mem_filter.mp hy).1 (eq_of_beq eq)
    split
    · exact one.1
    · next no =>
      exact one.2 (free_of_check (by simpa using no))
  · omega

theorem two_sound (good : D.Valid g) (h : Run D g s (positive D))
    (cover : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    (ok : twoAt (candidates g s.picked) = false) : ¬ Test5.two D g := by
  rintro ⟨i,j,u,v,p,q,a,b,c,d⟩
  apply Bool.false_ne_true
  refine ok.symm.trans (List.any_eq_true.mpr ⟨_,candidate_mem good h cover p,
    List.any_eq_true.mpr ⟨_,candidate_mem good h cover q,?_⟩⟩)
  simp [a,b,c,d]

theorem close (good : D.Valid g) (h : Run D g s (positive D))
    (size : D.S.card = 11) (cover : ∀ i, ∃ y ∈ D.S, D.belongs y i = true)
    {pay : V → Nat} (req : Test5.required D g pay)
    (empty : s.tickets = []) (ok : finish g s = true) : False := by
  have cap := req.2.2.2.1
  have rent := req.2.2.2.2
  have noMissing := h.no_missing good cover
  have lower := lower_toll good h req
  have sum : (∑ y ∈ Test5.filled D, pay y) + (∑ y ∈ positive D, pay y) = ∑ y ∈ D.S, pay y := by
    simpa only [leftover,Test5.filled] using sum_sdiff (f:=pay) (show positive D ⊆ D.S from filter_subset _ _)
  rw [sum_add_distrib,←degreeSum_eq] at cap
  have bound (k : Nat) (le : ∀ y ∈ Test5.filled D, k ≤ pay y) :
      k*(11-s.picked.length) ≤ ∑ y ∈ Test5.filled D, pay y := by
    have e := sum_le_sum le
    rwa [sum_const,smul_eq_mul,full_count h size,mul_comm] at e
  simp only [finish,empty,List.isEmpty_nil,sites,Bool.not_true,noMissing,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    picked_nodes good h] at ok
  rcases ok with (((a | b) | ⟨e,f⟩) | ⟨e,f⟩) | ⟨a,b⟩
  · have := bound 5 fun y hy => (req.2.2.1 _ hy).1
    omega
  · have t := rent 0 (Or.inl rfl)
    rw [full_count h size] at t
    omega
  · have := bound 6 fun y hy => (req.2.2.1 _ hy).2.1 (two_sound good h cover e)
    omega
  · have none : ∀ i j, ¬ Test5.possible D g i j := by
      intro i j p
      have m := candidate_mem good h cover p
      have nil : candidates g s.picked = [] := by simpa using e
      simp [nil] at m
    have := bound 7 fun y hy => (req.2.2.1 _ hy).2.2 none
    omega
  · have t := rent 2 (Or.inr ⟨rfl,bonus_sound good h size cover b⟩)
    rw [full_count h size] at t
    omega

end Erdos151.Order67.G11.PureAnchor.Eleven.Five
