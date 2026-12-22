import order67_lean.hall27.Ten
import order67_lean.hall27.TenTrial

/-! Ten anchors and seven base positions. If the private budget exceeds
thirty, enough groups have size three that some such group must incur
zero charge on W. Its missed positions force degree three, which in turn
leaves room for at most two groups of size four. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
namespace Seven

variable {F : Host} {A W : Set67} {B : V → Set67} {x y : V}

def sizes (A : Set67) (B : V → Set67) (k : Nat) : Set67 :=
  fun x => A x ∧ count (B x) = k

noncomputable def useAt (F : Host) (W C : Set67) : Int :=
  total fun y => keep (W y) (max 0 ((into F C y : Int) - 1))

def freeTriples (F : Host) (A W : Set67) (B : V → Set67) : Set67 :=
  fun x => sizes A B 3 x ∧ useAt F W (B x) = 0

theorem nonneg (F : Host) (W C : Set67) : 0 ≤ useAt F W C := by
  apply Int.le_trans (Int.le_of_eq total_zero.symm)
  apply total_le
  intro y
  unfold keep
  split <;> omega

theorem pop (h : GroupData F A W B) (d : count A = 10) :
    count (sizes A B 4) + count (sizes A B 3) ≤ 10 ∧
    budget A B ≤ 20 + 2 * (count (sizes A B 4) : Int) + count (sizes A B 3) := by
  constructor
  · rw [← d]
    exact count_disjoint_le (fun _ t => t.1) (fun _ t => t.1)
      (fun _ s t => by have := s.2; have := t.2; omega)
  · rw [show (20 : Int) = (count A : Int)*2 by omega,← total_keep,
        ← indicator,← indicator,← total_mul,← total_add,← total_add]
    apply total_le
    intro x
    by_cases ax : A x
    · have bound := h.extend (fun i => i = x) (B x) (fun _ e => e.symm ▸ ax)
        (fun y b => .inr ⟨x,rfl,b⟩) (h.indep x ax)
      rw [count_singleton] at bound
      simp only [sizes,keep,ax,if_true,true_and]
      split <;> split <;> omega
    · simp [sizes,keep,ax]

theorem charge (h : GroupData F A W B) (d : count A = 10) (z : count W = 7) :
    3 * (count (sizes A B 4) : Int) + count (sizes A B 3) -
      count (freeTriples F A W B) ≤ 21 - twice (cut F W) := by
  let c := fun x y => keep (A x) (keep (W y) (max 0 ((into F (B x) y : Int) - 1)))
  apply Int.le_trans (b := total fun x => total (c x))
  · rw [← indicator,← indicator,← indicator,← total_mul,← total_add,← total_sub]
    apply total_le
    intro x
    change _ ≤ total (fun y => keep (A x) (keep (W y) _))
    rw [← take_out]
    change _ ≤ keep (A x) (useAt F W (B x))
    by_cases ax : A x
    · have full (four : count (B x) = 4) : 3 ≤ useAt F W (B x) := by
        have t := full_group_charge h ax (by omega)
        rw [z,four] at t
        exact t
      have := nonneg F W (B x)
      simp only [freeTriples,sizes,keep,ax,if_true,true_and]
      by_cases four : count (B x) = 4
      · have := full four
        simp [four]
        omega
      · simp only [if_neg four]
        split <;> split <;> omega
    · simp [freeTriples,sizes,keep,ax]
  · rw [show (21 : Int) = (count W : Int)*3 by omega,transpose,← mass_self,mass,← total_keep,← total_sub]
    apply total_le
    intro y
    by_cases wy : W y
    · simp only [c,keep,if_pos wy]
      have t := group_charge h y
      rw [d] at t
      simpa only [keep,show (13 : Int) - ((10 : Nat) : Int) = 3 by decide] using t
    · simp [c,keep,wy]

/-- If W contains a leaf, its five non-neighbours have independence
number at most two, hence degree at least two in their own subgraph. -/
theorem degrees (h : GroupData F A W B) (d : count A = 10) (z : count W = 7) :
    12 + (count (fun y => W y ∧ 3 ≤ into F W y) : Int) ≤ twice (cut F W) := by
  have a : SmallAlpha F W 3 := by have := base_alpha h; rwa [d] at this
  have deg1 (v) (wv : W v) : 1 ≤ into F W v := by
    have := alpha_step (r := 2) h.triangleFree (alpha_two h.triangleFree) a v wv
    omega
  let T := fun y => W y ∧ into F W y = 1
  have few : count T ≤ 2 := by
    by_cases leaf : ∃ x, T x
    · obtain ⟨x,wx,oneX⟩ := leaf
      have eq := rem_count (F := F) wx
      have sz : count (remSet F W x) = 5 := by omega
      have upper : count T ≤ count (fun y => y = x) + into F W x := by
        apply count_cover_le
        intro v hv
        by_cases e : v = x
        · exact .inl e
        right
        refine ⟨hv.1,?_⟩
        apply Classical.byContradiction
        intro no
        have vr : remSet F W x v := ⟨hv.1,e,no⟩
        have := alpha_step (r := 1) h.triangleFree (alpha_one h.triangleFree)
          (rem_small wx a) v vr
        have le : into F (remSet F W x) v ≤ into F W v :=
          count_mono fun _ u => ⟨u.1.1,u.2⟩
        have := hv.2
        omega
      rw [count_singleton] at upper
      omega
    · rw [count_empty (fun x t => leaf ⟨x,t⟩)]
      omega
  suffices (count W : Int)*2 - count T +
      (count (fun y => W y ∧ 3 ≤ into F W y) : Int) ≤ twice (cut F W) by omega
  rw [← total_keep,← indicator,← indicator,← total_sub,← total_add,← mass_self]
  apply total_le
  intro y
  by_cases wy : W y
  · have := deg1 y wy
    simp only [T,keep,wy,true_and,if_true]
    split <;> split <;> omega
  · simp [T,keep,wy]

theorem unique_hit (t : freeTriples F A W B x) (wy : W y) : into F (B x) y ≤ 1 := by
  have charge := t.2
  by_cases more : 1 < into F (B x) y
  · have bd : (count (fun v => v = y) : Int) ≤ useAt F W (B x) := by
      rw [← indicator]
      apply total_le
      intro v
      by_cases e : v = y
      · subst v
        simp only [keep,if_pos wy,if_true]
        omega
      · simp only [keep,if_neg e]
        split <;> omega
    rw [count_singleton] at bd
    omega
  · omega

theorem free_gap (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (t : freeTriples F A W B x) : ∃ y, W y ∧ 3 ≤ into F W y := by
  have no : ¬ ∃ y, W y ∧ 2 ≤ into F (B x) y := by
    rintro ⟨y,wy,many⟩
    have := unique_hit t wy
    omega
  obtain ⟨y,wy,_,bd⟩ := disjoint_triple_gap h.triangleFree (Nat.le_of_eq z.symm)
    (fun C U c u ind avoid => by
      have := one_group h t.1.1 c u ind avoid
      omega) t.1.2 no
  exact ⟨y,wy,by omega⟩

theorem shapes (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (bad : 30 < budget A B) :
    (count (sizes A B 4) = 1 ∧ count (sizes A B 3) = 9 ∧
      14 ≤ twice (cut F W) ∧ twice (cut F W) ≤ 18 ∧
      twice (cut F W) - 9 ≤ (count (freeTriples F A W B) : Int)) ∨
    (count (sizes A B 4) = 2 ∧ 7 ≤ count (sizes A B 3) ∧
      twice (cut F W) = 14 ∧ 6 ≤ count (freeTriples F A W B)) := by
  have := pop h d
  have := charge h d z
  have deg := degrees h d z
  have incl : count (freeTriples F A W B) ≤ count (sizes A B 3) :=
    count_mono fun _ t => t.1
  have free : ∃ x, freeTriples F A W B x := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := freeTriples F A W B) fun x t => no ⟨x,t⟩
    omega
  obtain ⟨x,t⟩ := free
  obtain ⟨y,wy,dy⟩ := free_gap h d z t
  have pos : count (fun v => v = y) ≤ count (fun y => W y ∧ 3 ≤ into F W y) :=
    count_mono (fun _ e => e.symm ▸ And.intro wy dy)
  rw [count_singleton] at pos
  have parity := twice_edges (cut F W)
  omega

end Seven

open Seven

def QuadRepeat : Prop :=
  ∀ {F : Host} {A W : Set67} {B : V → Set67} {x t : V}, GroupData F A W B →
    count A = 10 → count W = 7 → Seven.sizes A B 4 x → Seven.freeTriples F A W B t →
    ∃ q, B x q ∧ 2 ≤ into F (B t) q

namespace Seven

variable {F : Host} {A W : Set67} {B : V → Set67} {x y : V}

/-- Every base position sees the entire quad as a potential independent
extension, so it must hit at least one of its four members. The full-group
charge gives at least three additional hits. -/
theorem quad_mass (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (q : sizes A B 4 x) : 10 ≤ mass F (B x) W := by
  have full : count A + count (B x) = 14 := by rw [d,q.2]
  have hits (v) (wv : W v) : 1 ≤ into F (B x) v := by
    by_cases yes : ∃ i, B x i ∧ F.adj v i
    · obtain ⟨i,m⟩ := yes
      have le : count (fun u => u = i) ≤ into F (B x) v :=
        count_mono fun u e => e.symm ▸ m
      rw [count_singleton] at le
      exact le
    · have bd := one_group (C := B x) (U := fun u => u = v) h q.1 (fun _ a => a)
        (fun _ e => e.symm ▸ wv) (by rintro i j rfl rfl; exact F.loopless _)
        (by rintro i j a rfl e; exact yes ⟨i,a,F.symm e⟩)
      rw [count_singleton] at bd
      omega
  have extra := full_group_charge h q.1 full
  have exactCost : useAt F W (B x) + count W = mass F W (B x) := by
    unfold useAt
    rw [← indicator,← total_add]
    apply total_congr
    intro v
    by_cases wv : W v
    · have := hits v wv
      simp only [keep,if_pos wv]
      omega
    · simp [keep,wv]
  change (count W : Int) - (count (B x) : Int) ≤ useAt F W (B x) at extra
  rw [mass_symm]
  have := q.2
  omega

theorem quad_capacity (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (q : sizes A B 4 x) :
    total (fun t => keep (A t) (useAt F (B x) (B t))) ≤ 2 := by
  have upper : total (fun t => keep (A t) (useAt F (B x) (B t))) ≤
      (count (B x) : Int) * 3 - mass F (B x) W := by
    unfold useAt mass
    simp only [take_out]
    rw [transpose,← total_keep,← total_sub]
    apply total_le
    intro v
    by_cases bv : B x v
    · simp only [keep,if_pos bv]
      have c := group_charge h v
      rw [d] at c
      simpa only [keep,show (13 : Int) - ((10 : Nat) : Int) = 3 by decide] using c
    · simp [keep,bv]
  have := q.2
  have := quad_mass h d z q
  omega

theorem quad_repeats (h : GroupData F A W B) (d : count A = 10) (z : count W = 7)
    (q : sizes A B 4 x)
    (repeatHit : ∀ t, freeTriples F A W B t → ∃ v, B x v ∧ 2 ≤ into F (B t) v) :
    count (freeTriples F A W B) ≤ 2 := by
  have low : (count (freeTriples F A W B) : Int) ≤
      total (fun t => keep (A t) (useAt F (B x) (B t))) := by
    rw [← indicator]
    apply total_le
    intro t
    by_cases f : freeTriples F A W B t
    · obtain ⟨v,bv,hit⟩ := repeatHit t f
      simp only [keep,if_pos f,if_pos f.1.1]
      have bd : (count (fun v' => v' = v) : Int) ≤ useAt F (B x) (B t) := by
        rw [← indicator]
        apply total_le
        intro v'
        by_cases e : v' = v
        · subst v'
          simp only [keep,if_pos bv,if_true]
          omega
        · simp only [keep,if_neg e]
          split <;> omega
      rw [count_singleton] at bd
      exact bd
    · have := nonneg F (B x) (B t)
      simp only [keep,if_neg f]
      split <;> omega
  have := quad_capacity h d z q
  omega

end Seven

theorem seven_of_repeat (repeatHit : QuadRepeat)
    {F : Host} {A W : Set67} {B : V → Set67}
    (h : GroupData F A W B) (d : count A = 10) (z : count W = 7) : budget A B ≤ 30 := by
  apply Int.le_of_not_gt
  intro bad
  have rows := shapes h d z bad
  have existsQ : ∃ x, sizes A B 4 x := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := sizes A B 4) fun x a => no ⟨x,a⟩
    omega
  obtain ⟨x,q⟩ := existsQ
  have := quad_repeats h d z q (fun _ f => repeatHit h d z q f)
  omega

end Erdos151.Order67.LocalHall
