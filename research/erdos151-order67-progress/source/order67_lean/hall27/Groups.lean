import order67_lean.hall27.GroupRows
import order67_lean.hall27.Gathering

/-! From actual singles and a fixed exterior comparison to all six
floors, including those for safe enlargements of inner neighbourhoods. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {G : Host} {S A : Set67} {J : V → Set67}

def reachY (G : Host) (S A : Set67) (y : V) : Prop :=
  complement S y ∧ 0 < into G A y

noncomputable def clipY (G : Host) (S A : Set67) : Int :=
  total fun y => keep (complement S y) (min 2 (into G A y : Int))

theorem forty (h : Local27 G S) : count (complement S) = 40 := by
  have a := count_disjoint_le (S := complement S) (T := S) (U := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => h)
  have b := count_cover_le (S := complement S) (T := S) (U := fun _ => True)
    (fun x _ => (Classical.em (S x)).symm)
  rw [count_all,h.size] at a b
  omega

theorem q_base (h : Local27 G S)
    (chosen : ∀ x, A x → ∀ y, J x y → singM G S A x y) :
    (count (reachY G S A) : Int) - gSum A J = 40 - count (baseW G S A J) := by
  have unique : ∀ x z, A x → A z → ∀ y, J x y → J z y → x = z := by
    intro x z ax az y i j
    have m := chosen x ax y i
    exact same_anchor m.2.1 ax az m.2.2.1 (chosen z az y j).2.2.1
  let T := fun y => complement S y ∧ into G A y = 0
  have c : count (complement S) = count (reachY G S A) + count T := by
    apply Nat.le_antisymm
    · apply count_cover_le
      intro y e
      by_cases a : into G A y = 0
      · exact .inr ⟨e,a⟩
      · exact .inl ⟨e,Nat.pos_of_ne_zero a⟩
    · exact count_disjoint_le (fun _ t => t.1) (fun _ t => t.1)
        (fun _ t u => Nat.ne_of_gt t.2 u.2)
  have w : count (baseW G S A J) = count T + count (inFibres A J) := by
    apply Nat.le_antisymm (count_cover_le fun _ t => t)
    apply count_disjoint_le (fun _ t => .inl t) (fun _ t => .inr t)
    rintro y t ⟨x,ax,j⟩
    exact Nat.zero_ne_one (t.2.symm.trans (chosen x ax y j).2.1)
  rw [forty h] at c
  rw [sum_fibres A J unique,w]
  omega

private theorem positive_hit {y : V} : 0 < into G A y ↔ ∃ x, A x ∧ G.adj y x := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro no
    exact Nat.ne_of_gt pos (count_empty fun x h => no ⟨x,h⟩)
  · rintro ⟨x,ax,e⟩
    have t : count (fun i => i = x) ≤ into G A y :=
      count_mono (fun _ r => r.symm ▸ And.intro ax e)
    rw [count_singleton] at t
    exact t

private theorem m_fibre (G : Host) (S A : Set67) (y : V) :
    inFibres A (singM G S A) y ↔
      complement S y ∧ into G A y = 1 ∧ 0 < into (marked G) A y := by
  rw [positive_hit]
  constructor
  · rintro ⟨x,ax,m⟩
    exact ⟨m.1,m.2.1,x,ax,m.2.2⟩
  · rintro ⟨o,s,x,ax,e⟩
    exact ⟨x,ax,o,s,e⟩

private theorem b_fibre (G : Host) (S A : Set67) (y : V) :
    inFibres A (singB G S A) y ↔
      complement S y ∧ into G A y = 1 ∧ ¬ 0 < into (marked G) A y := by
  rw [positive_hit]
  constructor
  · rintro ⟨x,ax,b⟩
    refine ⟨b.1,b.2.1,?_⟩
    rintro ⟨z,az,m⟩
    have t := same_anchor b.2.1 az ax m.1 b.2.2.1
    exact b.2.2.2 (t ▸ m.2)
  · rintro ⟨o,s,no⟩
    obtain ⟨x,ax,e⟩ := positive_hit.mp (show 0 < into G A y from by omega)
    exact ⟨x,ax,o,s,e,fun c => no ⟨x,ax,e,c⟩⟩

private theorem m_sum (G : Host) (S A : Set67) :
    gSum A (singM G S A) = (count (inFibres A (singM G S A)) : Int) :=
  sum_fibres A _ (fun _ _ ax az _ m n => same_anchor m.2.1 ax az m.2.2.1 n.2.2.1)

theorem clip_singles (G : Host) (S A : Set67) :
    clipY G S A = 2 * (count (reachY G S A) : Int) -
      (gSum A (singM G S A) + gSum A (singB G S A)) := by
  have b := sum_fibres A (singB G S A)
    (fun _ _ ax az _ m n => same_anchor m.2.1 ax az m.2.2.1 n.2.2.1)
  rw [m_sum,b,← indicator,← indicator,← indicator,← total_mul,← total_add,← total_sub]
  apply total_congr
  intro y
  rw [propext (m_fibre G S A y),propext (b_fibre G S A y)]
  unfold reachY
  by_cases e : complement S y <;> by_cases m : 0 < into (marked G) A y <;>
    simp [keep,e,m] <;> split <;> split <;> omega

theorem clip_covers (G : Host) (S A : Set67) :
    (count (reachY G S A) : Int) ≤ clipY G S A := by
  rw [← indicator]
  apply total_le
  intro y
  by_cases e : complement S y <;> simp [keep,e,reachY]
  split <;> omega

theorem score_eq (G : Host) (S A : Set67) :
    score G S A = 60 * ((count (reachY G S A) : Int) + clipY G S A) -
      24 * gSum A (singM G S A) := by
  unfold clipY
  rw [m_sum,← indicator,← indicator,← total_add,← total_mul,← total_mul,← total_sub]
  apply total_congr
  intro y
  rw [propext (m_fibre G S A y)]
  by_cases e : complement S y <;> simp [keep,e,point,reachY,Int.mul_add]
  by_cases p : 0 < into G A y <;> by_cases m : into G A y = 1 ∧ 0 < into (marked G) A y <;>
    simp [p,m]

theorem private_floor (tab : GroupTable) (h : Local27 G S) : Floors G S := by
  obtain ⟨c,good⟩ := h.exterior
  have ok := comparison_ok good
  have inc : Sub (comparison G (complement S) c good) G :=
    fun _ _ e => e.2.2.elim (fun b => b.1) (fun m => m.1.1)
  intro A sub safe lo
  have hi := h.cap _ safe
  obtain ⟨J,chosen,ind,rate,odd⟩ := gather h sub
  have groups := make_groups h sub safe ok inc chosen ind
  have tab40 := private_caps tab groups lo hi
  have q := q_base h chosen
  have zero : 0 ≤ gSum A J := by
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro x
    unfold keep
    split <;> omega
  have lower := floor_bound (w := clipY G S A) lo hi tab40 q (by
    have := clip_covers G S A
    have := clip_singles G S A
    omega)
  rw [score_eq]
  omega

end Erdos151.Order67.LocalHall
