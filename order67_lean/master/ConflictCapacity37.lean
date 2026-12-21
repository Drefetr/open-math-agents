import order67_lean.master.ConflictBare37

/-! Each conflict outside the anchor set uses a bare pair, or is
witnessed in a marked link at a low anchor. The inequality counts
orientations and allows a triangle to be witnessed more than once. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical

variable {G : Host} {x : V} {S T : Set67}

def sectionAt (G : Host) (y : V) (S : Set67) : Set67 :=
  fun v => S v ∧ (marked G).adj y v

noncomputable def bill (G : Host) (S T : Set67) (y : V) : Int :=
  mass (marked G) (sectionAt G y S) (sectionAt G y T)

theorem witness_cost (off : ∀ y, high G y → degree G y = Reduction.bareDegree G y)
    (s : ∀ u, S u → low G x u) (t : ∀ u, T u → low G x u) :
    pairs G x S T ≤ mass (Selection.bareNet G) (low G x) (low G x) +
      Exterior41.total (fun y => keep (anchor G x y) (bill G S T y)) := by
  unfold pairs bill mass into
  simp only [← indicator,take_out]
  conv_rhs =>
    arg 2
    rw [transpose]
  rw [← total_add]
  apply total_le
  intro u
  conv_rhs =>
    arg 2
    rw [transpose]
  rw [← total_add]
  apply total_le
  intro v
  let A := fun y => anchor G x y ∧ sectionAt G y S u ∧ sectionAt G y T v ∧ (marked G).adj u v
  have eq : Exterior41.total (fun y => keep (anchor G x y) (keep (sectionAt G y S u)
      (keep (sectionAt G y T v ∧ (marked G).adj u v) 1))) = (count A : Int) := by
    rw [← indicator]
    apply total_congr
    intro y
    simp only [A,keep]
    split_ifs <;> simp_all
  rw [eq]
  by_cases h : S u ∧ T v ∧ pair G x u v
  · obtain ⟨su,tv,bl⟩ := h
    simp only [keep,if_pos su,if_pos (s _ su),if_pos (And.intro tv bl)]
    rcases bl with ⟨e,b|⟨y,⟨xy,uy⟩,vy⟩⟩
    · have bv : (Selection.bareNet G).adj u v := b
      rw [if_pos (And.intro (t _ tv) bv)]
      omega
    have tri : Reduction.Tri G y u v := ⟨G.symm uy,e,vy⟩
    have lo : ¬ high G y := by
      intro hy
      have := off _ hy
      have lt : Reduction.bareDegree G y < degree G y :=
        count_lt (fun _ q => q.1) (v := u) tri.1 (fun q => q.2 tri.mark.2)
      omega
    have ay : A y := ⟨⟨xy,lo⟩,⟨su,tri.mark⟩,⟨tv,(marked G).symm tri.rotate.rotate.mark⟩,
      tri.rotate.mark⟩
    have pos : count (fun i => i = y) ≤ count A := count_mono fun _ e => e.symm ▸ ay
    rw [count_singleton] at pos
    split <;> omega
  have zero : keep (S u) (keep (T v ∧ pair G x u v) 1) = 0 := by
    by_cases a : S u
    · simp [keep,a,show ¬ (T v ∧ pair G x u v) from fun q => h ⟨a,q⟩]
    simp [keep,a]
  rw [zero]
  unfold keep
  split_ifs <;> omega

theorem net_capacity (off : ∀ y, high G y → degree G y = Reduction.bareDegree G y)
    (s : ∀ u, S u → low G x u) (t : ∀ u, T u → low G x u) :
    pairs G x S T ≤ B G + Exterior41.total
      (fun y => keep (anchor G x y) (bill G S T y - 2 * internal G y)) := by
  have b := bare_capacity G x
  have h := witness_cost off s t
  have eq (y : V) : keep (anchor G x y) (bill G S T y - 2*internal G y) =
      keep (anchor G x y) (bill G S T y) - 2 * keep (anchor G x y) (internal G y) := by
    by_cases a : anchor G x y <;> simp [keep,a]
  simp only [eq,total_sub,total_mul]
  omega

theorem capacity (_k : K4Free G) (_pure : degree G x = Reduction.bareDegree G x)
    (off : ∀ y, high G y → degree G y = Reduction.bareDegree G y) :
    pairs G x (low G x) (low G x) ≤ B G + neighbours (Selection.bareNet G)
      (fun y => keep (¬ high G y)
        (linkPairs (marked G) y - 2*((Reduction.bareDegree G y:Int)-highBare G y))) x := by
  refine Int.le_trans (net_capacity off (S := low G x) (T := low G x)
    (fun _ h => h) (fun _ h => h)) (Int.add_le_add_left ?_ _)
  apply total_le
  intro y
  have le : bill G (low G x) (low G x) y ≤ linkPairs (marked G) y := by
    rw [PathRank.link_into]
    unfold bill mass neighbours
    apply total_le
    intro v
    by_cases h : sectionAt G y (low G x) v
    · rw [keep,if_pos h,keep,if_pos h.2]
      exact Int.ofNat_le.mpr (count_mono fun _ q => ⟨q.1.2,q.2⟩)
    rw [keep,if_neg h]
    unfold keep
    split <;> simp
  by_cases b : Reduction.Bare G x y <;> by_cases hi : high G y <;>
    simp [anchor,Selection.bareNet,keep,b,hi,internal,le]

end Erdos151.Order67.Master.Conflict37
