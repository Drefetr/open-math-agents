import order67_lean.hall27.Floors

/-! Lower bounds on the number of edges in two almost extremal
triangle-free bases, obtained by removing a closed neighbourhood. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {W : Set67}

theorem mass_self (F : Host) (W : Set67) : mass F W W = twice (cut F W) := by
  rw [← sum_degree]
  apply total_congr
  intro x
  by_cases wx : W x
  · rw [inside_degree wx]
    simp [keep,wx]
  · have off : degree (cut F W) x = 0 := count_empty (fun _ e => wx e.2.1)
    simp [keep,wx,off]

def remSet (F : Host) (W : Set67) (x : V) : Set67 :=
  fun z => W z ∧ z ≠ x ∧ ¬ F.adj x z

theorem rem_count {x : V} (wx : W x) :
    count (remSet F W x) + into F W x + 1 = count W := by
  let N := fun y => W y ∧ F.adj x y
  let D := remSet F W x
  let R := fun y => W y ∧ y ≠ x
  have a := count_disjoint_le (S := D) (T := N) (U := R)
    (fun _ h => ⟨h.1,h.2.1⟩) (fun i h => ⟨h.1,fun e => F.loopless x (e ▸ h.2)⟩)
    (fun _ h k => h.2.2 k.2)
  have b := count_cover_le (S := D) (T := N) (U := R) (fun i h =>
    (Classical.em (F.adj x i)).symm.imp (fun e => ⟨h.1,h.2,e⟩) (fun e => ⟨h.1,e⟩))
  have c := count_disjoint_le (S := R) (T := fun i => i = x) (U := W)
    (fun _ h => h.1) (fun _ e => e.symm ▸ wx) (fun _ h e => h.2 e)
  have d := count_cover_le (S := R) (T := fun i => i = x) (U := W)
    (fun i h => (Classical.em (i = x)).symm.imp_left fun ne => ⟨h,ne⟩)
  rw [count_singleton] at c d
  change count D + count N + 1 = count W
  omega

theorem rem_small {r : Nat} {x : V} (wx : W x) (a : SmallAlpha F W (r+1)) :
    SmallAlpha F (remSet F W x) r := by
  intro U sub ind
  have ext := a (fun i => i = x ∨ U i) (fun i h =>
    h.elim (fun e => e.symm ▸ wx) (fun u => (sub i u).1))
    (by
      rintro i j (rfl|hi) (rfl|hj)
      · exact F.loopless _
      · exact (sub j hj).2.2
      · exact fun e => (sub i hi).2.2 (F.symm e)
      · exact ind i j hi hj)
  have strict := count_lt (S := U) (T := fun i => i = x ∨ U i) (v := x)
    (fun _ h => .inr h) (.inl rfl) (fun u => (sub x u).2.1 rfl)
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le strict ext)

/-- N is independent. The two orientations of its incident edges
are disjoint from each other and from the surviving edges. -/
theorem rem_edges (tf : ∀ i j k, ¬ Tri F i j k) (W : Set67) (x : V) :
    twice (cut F (remSet F W x)) + 2*mass F (L F W x) W ≤ twice (cut F W) := by
  let D := remSet F W x
  let N := L F W x
  change twice (cut F D) + 2*mass F N W ≤ twice (cut F W)
  rw [← mass_self,← mass_self,Int.two_mul,mass_symm F N W]
  conv => lhs; rhs; rhs; rw [mass_symm]
  unfold mass
  simp only [into,← indicator,take_out,← total_add]
  apply total_le
  intro i
  apply total_le
  intro j
  by_cases e : F.adj i j
  · have no : N i → ¬ N j := fun h k => tf x i j ⟨h.2,e,F.symm k.2⟩
    have nv : N i → ¬ D i := fun h k => k.2.2 h.2
    have nw : N j → ¬ D j := fun h k => k.2.2 h.2
    by_cases ni : N i
    · simp [keep,e,ni,no ni,nv ni,ni.1]
    by_cases nj : N j
    · simp [keep,e,ni,nj,nw nj,nj.1]
    by_cases di : D i
    · by_cases dj : D j
      · simp [keep,e,ni,nj,di,dj,di.1,dj.1]
      · simp [keep,e,ni,nj,di,dj,di.1]; split <;> omega
    · simp [keep,e,ni,nj,di]; split <;> first | omega | split <;> omega
  · simp [keep,e]

theorem mass_degree_floor {d : Nat} (lo : ∀ x, W x → d ≤ into F W x) :
    (count W : Int)*d ≤ twice (cut F W) := by
  rw [← mass_self,← total_keep]
  apply total_le
  intro x
  by_cases wx : W x
  · simp only [keep,if_pos wx]
    exact Int.ofNat_le.mpr (lo x wx)
  · simp [keep,wx]

/-- Under equality every edge from a low vertex would have to go to another
low vertex. The degree sum forbids this. -/
theorem density_step {d : Nat} {m : Int} (tf : ∀ i j k, ¬ Tri F i j k)
    (lo : ∀ x, W x → d ≤ into F W x)
    (sub : ∀ x, W x → into F W x = d → m ≤ twice (cut F (remSet F W x)))
    (lower : (count W : Int) * d < m + 2*((d : Int)*d))
    (upper : m + 2*((d : Int)*d) < (count W : Int) * d + d + 1)
    (many : d < count W) :
    m + 2*((d : Int)*d) < twice (cut F W) := by
  apply Classical.byContradiction
  intro bad
  have low : ∃ x, W x ∧ into F W x = d := by
    apply Classical.byContradiction
    intro none
    have all : ∀ x, W x → d+1 ≤ into F W x := by
      intro x wx
      have := lo x wx
      have : into F W x ≠ d := fun eq => none ⟨x,wx,eq⟩
      omega
    have e := mass_degree_floor all
    rw [Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one] at e
    omega
  have uniform (x : V) (wx : W x) (dx : into F W x = d) :
      m + 2*((d : Int)*d) ≤ twice (cut F W) ∧
      ∀ y, W y → F.adj x y → into F W y = d := by
    have del := rem_edges tf W x
    have rem := sub x wx dx
    have size : count (L F W x) = d := dx
    have le : (count (L F W x) : Int) * d ≤ mass F (L F W x) W := by
      rw [← total_keep]
      apply total_le
      intro i
      by_cases n : L F W x i
      · simp only [keep,if_pos n]
        exact Int.ofNat_le.mpr (lo i n.1)
      · simp [keep,n]
    rw [size] at le
    refine ⟨by omega,?_⟩
    intro y wy xy
    by_cases eq : into F W y = d
    · exact eq
    have lt : (count (L F W x) : Int) * d + (count (fun i => i = y) : Int) ≤
        mass F (L F W x) W := by
      rw [← total_keep,← indicator,← total_add]
      apply total_le
      intro i
      by_cases iy : i = y
      · subst i
        have n : L F W x y := ⟨wy,xy⟩
        have := lo y wy
        simp only [keep,if_pos n]
        omega
      · by_cases n : L F W x i
        · simp only [keep,if_pos n,if_neg iy]
          have := lo i n.1
          omega
        · simp [keep,iy,n]
    rw [size,count_singleton] at lt
    omega
  obtain ⟨x,wx,dx⟩ := low
  have forced := (uniform x wx dx).1
  have all (y : V) (wy : W y) : into F W y = d := by
    by_cases eq : into F W y = d
    · exact eq
    have lt : (count W : Int) * d + (count (L F W y) : Int) ≤ twice (cut F W) := by
      rw [← mass_self,← total_keep,← indicator,← total_add]
      apply total_le
      intro i
      by_cases n : L F W y i
      · have ne : into F W i ≠ d := fun e => eq ((uniform i n.1 e).2 y wy (F.symm n.2))
        have wi := n.1
        have := lo i wi
        simp only [keep,if_pos n,if_pos wi]
        omega
      · by_cases wi : W i
        · have := lo i wi
          simp only [keep,if_pos wi,if_neg n]
          omega
        · simp [keep,wi,n]
    change (count W : Int)*d + (into F W y : Int) ≤ _ at lt
    have := lo y wy
    omega
  have eq : twice (cut F W) = (count W : Int) * d := by
    rw [← mass_self,← total_keep]
    apply total_congr
    intro i
    by_cases wi : W i
    · rw [all i wi]
    · simp [keep,wi]
  omega

theorem density8 (tf : ∀ i j k, ¬ Tri F i j k) (a : SmallAlpha F W 3)
    (n : count W = 8) : 20 ≤ twice (cut F W) := by
  have t := density_step (d := 2) (m := 10) (W := W) tf (by
    intro x wx
    have := alpha_step (n := 5) (r := 2) tf (alpha_two tf) a x wx
    omega) (by
      intro x wx dx
      have r := rem_small (r := 2) wx a
      have k := rem_count (F := F) wx
      have q : count (remSet F W x) = 5 := by omega
      have e := mass_degree_floor (F := F) (W := remSet F W x) (d := 2) (by
        intro y hy
        have := alpha_step (n := 2) (r := 1) tf (alpha_one tf) r y hy
        omega)
      omega) (by omega) (by omega) (by omega)
  have := twice_edges (cut F W)
  omega

theorem density12 (tf : ∀ i j k, ¬ Tri F i j k) (a : SmallAlpha F W 4)
    (n : count W = 12) : 40 ≤ twice (cut F W) := by
  have t := density_step (d := 3) (m := 20) (W := W) tf (by
    intro x wx
    have := alpha_step (n := 8) (r := 3) tf (alpha_three tf) a x wx
    omega) (by
      intro x wx dx
      have k := rem_count (F := F) wx
      exact density8 tf (rem_small (r := 3) wx a) (by omega)) (by omega) (by omega) (by omega)
  have := twice_edges (cut F W)
  omega

end Erdos151.Order67.LocalHall
