import order67_lean.master.FloorFold

/-! The order-31 endpoint can also be tested on the equality cases of
the preceding order. The candidate neighbourhood is an independent
five-set of total degree at least eighteen and maximum degree four
meeting every independent nine-set. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

def NoFiveTransversal : Prop :=
  ∀ (F : Host) (R U : Set67), TF F → Bound F R 9 → count R = 30 → mass F R R = 132 →
    (∀ i, R i → into F R i ≤ 5) →
    (∀ i, U i → R i ∧ into F R i ≤ 4) → count U = 5 → 18 ≤ mass F U R → Independent F U →
    ∃ I : Set67, (∀ i, I i → R i ∧ ¬ U i) ∧ Independent F I ∧ count I = 9

/-- A 31-vertex counterexample has a five whose neighbours have total
degree at least 23. Otherwise summing the local inequalities over all
31 vertices would give 994 ≤ 992. -/
theorem five_pivot {F : Host} {P : Set67} (n : count P = 31)
    (edges : mass F P P = 142) (hi : ∀ i, P i → into F P i ≤ 5) :
    ∃ x, P x ∧ into F P x = 5 ∧ 23 ≤ mass F (link F P x) P := by
  apply Classical.byContradiction
  intro miss
  have lim : 7 * mass F P P + total (fun x => keep (P x) (mass F (link F P x) P)) ≤
      (count P : Int) * 32 + total (fun x => keep (P x) ((into F P x : Int)*into F P x)) := by
    rw [← total_keep]
    unfold mass
    rw [← total_mul,← total_add,← total_add]
    apply total_le
    intro x
    by_cases p : P x
    · have le : mass F (link F P x) P ≤ (into F P x : Int) * 5 := by
        change mass F (link F P x) P ≤ (count (link F P x) : Int) * 5
        rw [← total_keep]
        apply total_le
        intro u
        by_cases h : link F P x u
        · have := hi u h.1
          simp only [keep,if_pos h]
          omega
        simp [keep,h]
      have small : into F P x = 5 → mass F (link F P x) P < 23 :=
        fun d => Int.lt_of_not_ge (fun z => miss ⟨x,p,d,z⟩)
      change 7 * keep (P x) (into F P x : Int) + keep (P x) (mass F (link F P x) P) ≤ _
      simp only [keep,if_pos p]
      have := hi x p
      have cases : into F P x = 0 ∨ into F P x = 1 ∨ into F P x = 2 ∨ into F P x = 3 ∨
          into F P x = 4 ∨ into F P x = 5 := by omega
      rcases cases with d|d|d|d|d|d <;> rw [d] at le ⊢ <;> omega
    simp [keep,p]
  rw [squares,n,edges] at lim
  omega

theorem transfer31 (prev : Floor 9 30 66) (no : NoFiveTransversal) : Floor 9 31 72 := by
  intro F tf P b n
  apply Classical.byContradiction
  intro bad
  have lb : Floor 9 31 71 := eraseStep prev (by decide) (by decide)
  have := lb F tf P b n
  have := mass_edges F P
  have edges : mass F P P = 142 := by omega
  have hi (x) (p : P x) : into F P x ≤ 5 := by
    obtain ⟨e,t⟩ := erase_identity p F
    have := prev F tf (without P x) (fun I s => b I (fun i g => (s i g).1)) (by omega)
    omega
  obtain ⟨x,px,dx,bill⟩ := five_pivot n edges hi
  obtain ⟨len,er⟩ := erase_identity px F
  let U := link F P x
  let R := without P x
  have small (i) (q : U i) : R i ∧ into F R i ≤ 4 := by
    have lt : into F R i < into F P i :=
      count_lt (fun _ g => ⟨g.1.1,g.2⟩) ⟨px,F.symm q.2⟩ (fun t => t.1.2 rfl)
    have := hi i q.1
    exact ⟨⟨q.1,fun e => F.loopless x (e ▸ q.2)⟩,by omega⟩
  have bound : Bound F R 9 := fun I s => b I (fun i g => (s i g).1)
  have cap (i) (p : R i) : into F R i ≤ 5 :=
    Nat.le_trans (count_mono fun _ g => ⟨g.1.1,g.2⟩) (hi i p.1)
  have budget : 18 ≤ mass F U R := by
    have e : mass F U P ≤ mass F U R + count U := by
      rw [← indicator]
      unfold mass
      rw [← total_add]
      apply total_le
      intro i
      by_cases q : U i
      · have l : into F P i ≤ into F R i + count (fun y => y = x) :=
          count_cover_le (fun j a => (Classical.em (j = x)).symm.imp_left
            (fun b => ⟨⟨a.1,b⟩,a.2⟩))
        rw [count_singleton] at l
        simp only [keep,if_pos q]
        omega
      simp [keep,q]
    change count U = 5 at dx
    change 23 ≤ mass F U P at bill
    omega
  obtain ⟨I,s,ind,c⟩ := no F R U tf bound (by unfold R; omega) (by unfold R; omega)
    cap small dx budget (fun _ _ p q e => tf _ _ _ ⟨p.2,e,F.symm q.2⟩)
  have off : ¬ I x := fun q => (s x q).1.2 rfl
  have ok := b (addOne I x)
    (fun i q => q.elim (fun u => (s i u).1.1) (fun e => e.symm ▸ px))
    (independent_plus ind (fun i q e => (s i q).2 ⟨(s i q).1.1,e⟩))
  rw [add_count off,c] at ok
  omega

/-- Adding a vertex with prescribed independent neighbours translates
a strict edge inequality into an independent set avoiding those neighbours. -/
theorem avoid {k : Nat} (fl : Floor 9 31 k) {F : Host} {R U : Set67}
    (tf : TF F) (cap : Bound F R 9) (n : count R = 30) (m : mass F R R = 132)
    (inc : ∀ i, U i → R i) (size : 66 + count U < k) (ind : Independent F U) :
    ∃ I : Set67, (∀ i, I i → R i ∧ ¬ U i) ∧ Independent F I ∧ count I = 9 := by
  have outside : ∃ x, ¬ R x := by
    apply Classical.byContradiction
    intro h
    have l : count (fun _ : V => True) ≤ count R :=
      count_mono fun x _ => Classical.byContradiction fun a => h ⟨x,a⟩
    rw [count_all] at l
    omega
  obtain ⟨x,hx⟩ := outside
  let H := adjoin F R U x hx inc
  have fail : ¬ Bound H (addOne R x) 9 := by
    intro b
    have e := fl H (add_free hx inc tf ind) _ b (by rw [add_count hx,n])
    unfold H at e
    rw [add_mass,m] at e
    omega
  obtain ⟨A,h⟩ := Classical.not_forall.mp fail
  obtain ⟨a,h⟩ := Classical.not_imp.mp h
  obtain ⟨indep,gt⟩ := Classical.not_imp.mp h
  let I := fun i => A i ∧ R i
  have ok : Independent F I := fun i j p q e =>
    indep i j p.1 q.1 (.inl ⟨e,p.2,q.2⟩)
  have le := cap I (fun _ p => p.2) ok
  have ax : A x := by
    apply Classical.byContradiction
    intro absent
    exact gt (Nat.le_trans (count_mono fun i p =>
      ⟨p,(a i p).resolve_right (fun e => absent (e ▸ p))⟩) le)
  have e : count A ≤ count I + count (fun i => i = x) :=
    count_cover_le fun i p => (a i p).imp_left (fun q => ⟨p,q⟩)
  rw [count_singleton] at e
  exact ⟨I,fun i p => ⟨p.2,fun u => indep x i ax p.1 (.inr (.inl ⟨rfl,u⟩))⟩,ok,by omega⟩

theorem floor31_iff (prev : Floor 9 30 66) : Floor 9 31 72 ↔ NoFiveTransversal := by
  refine ⟨?_,transfer31 prev⟩
  intro fl F R U tf cap n m _ sub size _ ind
  exact avoid fl tf cap n m (fun i h => (sub i h).1) (by omega) ind

/-- Every obstruction is inclusion-minimal. In particular a separate
independent nine-set is needed to witness each of its five vertices. -/
theorem avoid_four (prev : Floor 9 30 66) {F : Host} {R U : Set67}
    (tf : TF F) (cap : Bound F R 9) (n : count R = 30) (m : mass F R R = 132)
    (inc : ∀ i, U i → R i) (size : count U ≤ 4) (ind : Independent F U) :
    ∃ I : Set67, (∀ i, I i → R i ∧ ¬ U i) ∧ Independent F I ∧ count I = 9 :=
  avoid (k := 71) (eraseStep prev (by decide) (by decide))
    tf cap n m inc (by omega) ind

theorem private_nine (prev : Floor 9 30 66) {F : Host} {R U : Set67}
    (tf : TF F) (cap : Bound F R 9) (n : count R = 30) (m : mass F R R = 132)
    (inc : ∀ i, U i → R i) (size : count U = 5) (ind : Independent F U)
    (hit : ∀ I : Set67, (∀ i, I i → R i) → Independent F I → count I = 9 →
      ∃ i, I i ∧ U i) {x : V} (hx : U x) :
    ∃ I : Set67, (∀ i, I i → R i) ∧ Independent F I ∧ count I = 9 ∧
      I x ∧ ∀ i, I i → U i → i = x := by
  have small : count (without U x) ≤ 4 := by
    have := (erase_identity hx F).1
    omega
  obtain ⟨I,s,a,t⟩ := avoid_four prev tf cap n m
    (fun i b => inc i b.1) small (fun i j u v => ind i j u.1 v.1)
  have inside (i) (q : I i) : R i := (s i q).1
  have uniq (i) (q : I i) (p : U i) : i = x :=
    Classical.byContradiction fun ne => (s i q).2 ⟨p,ne⟩
  obtain ⟨i,q,p⟩ := hit I inside a t
  exact ⟨I,inside,a,t,uniq i q p ▸ q,uniq⟩

end Erdos151.Order67.Master.Sparse
