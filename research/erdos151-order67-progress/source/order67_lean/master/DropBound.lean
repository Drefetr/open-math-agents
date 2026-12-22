import order67_lean.master.WeightedBase
import order67_lean.pathrank.Accounting

/-! The simultaneous loss of live vertices in one step of LiveDeletion.
Count marked edges at the discarded endpoints, subtracting the internal
pairs to avoid charging any marked edge twice. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x : V}

def discarded (G : Host) (P : Set67) (x : V) : Set67 :=
  fun v => live G P v ∧ ¬ live G (erase P x) v

theorem discarded_self (hx : live G P x) : discarded G P x x :=
  ⟨hx,fun h => (WitnessCore.live_subset h).2 rfl⟩

theorem discarded_size (G : Host) (P : Set67) (x : V) :
    count (live G P) = count (live G (erase P x)) + count (discarded G P x) := by
  apply Nat.le_antisymm
  · apply count_cover_le
    intro y hy
    by_cases e : live G (erase P x) y
    · exact Or.inl e
    exact Or.inr ⟨hy,e⟩
  · exact count_disjoint_le (fun _ h => WitnessCore.live_mono (fun _ e => e.1) h)
      (fun _ h => h.1) (fun _ a b => b.2 a)

private theorem mass_split_lost (F : Host) (A : Set67) :
    mass F (live G P) A = mass F (live G (erase P x)) A + mass F (discarded G P x) A := by
  unfold mass
  rw [← total_add]
  apply total_congr
  intro v
  by_cases h : live G (erase P x) v
  · have old : live G P v := WitnessCore.live_mono (fun _ e => e.1) h
    simp [keep,discarded,h,old]
  by_cases old : live G P v <;> simp [keep,discarded,h,old]

private theorem live_mass (k : K4Free G) (P : Set67) :
    energy G P = mass (marked G) (live G P) (live G P) - (count (live G P) : Int) * 8 := by
  rw [energy_live k,mass,← total_keep,← total_sub]
  apply total_congr
  intro v
  by_cases h : live G P v <;> simp [keep,h]

/-- The exact drop is eight per lost vertex plus twice the lost excess,
less the number of ordered internal marked pairs on the lost set. -/
theorem energy_drop_exact (k : K4Free G) (P : Set67) (x : V) :
    energy G P - energy G (erase P x) =
      8 * (count (discarded G P x) : Int) +
      2 * Exterior41.total (fun v => keep (discarded G P x v) (extra G P v)) -
      mass (marked G) (discarded G P x) (discarded G P x) := by
  let U := live G P
  let S := live G (erase P x)
  let D := discarded G P x
  let F := marked G
  have lost : Exterior41.total (fun v => keep (D v) (extra G P v)) =
      mass F D U - (count D : Int) * 8 := by
    rw [mass,← total_keep,← total_sub]
    apply total_congr
    intro v
    by_cases h : D v <;> simp [keep,h,extra,F,U]
  have a : mass F U U = mass F S U + mass F D U := mass_split_lost F U
  have b : mass F S U = mass F S S + mass F D S := by
    rw [mass_symm F S U]
    exact mass_split_lost F S
  have c : mass F D U = mass F D S + mass F D D := by
    rw [mass_symm F D U,mass_symm F D S]
    exact mass_split_lost F D
  rw [live_mass k,live_mass k,discarded_size G P x]
  change mass F U U - ((count S + count D : Nat) : Int) * 8 -
      (mass F S S - (count S : Int) * 8) =
    8 * (count D : Int) + 2 * Exterior41.total (fun v => keep (D v) (extra G P v)) -
      mass F D D
  omega

private theorem internal_pairs (F : Host) (D : Set67) :
    mass F D D ≤ (count D : Int) * ((count D : Int) - 1) := by
  rw [mass,← total_keep]
  apply Exterior41.total_le
  intro v
  by_cases h : D v
  · have lt : into F D v < count D := count_lt (fun _ e => e.1) h (fun e => F.loopless _ e.2)
    simp only [keep,h,if_true]
    omega
  simp [keep,h]

theorem discarded_extra (k : K4Free G) (hx : live G P x) :
    extra G P x ≤
      Exterior41.total (fun v => keep (discarded G P x v) (extra G P v)) := by
  have s := total_keep (fun v => v = x) (extra G P x)
  rw [count_singleton,Int.natCast_one,Int.one_mul] at s
  rw [← s]
  apply Exterior41.total_le
  intro v
  by_cases h : v = x
  · subst v
    simp [keep,discarded_self hx]
  by_cases d : discarded G P x v
  · have lo : 8 ≤ into (marked G) (live G P) v :=
      Nat.le_trans (WitnessCore.live_degree k d.1) (count_mono fun _ e => ⟨e.2.2,e.1⟩)
    simp only [keep,h,d,if_true,if_false,extra]
    omega
  simp [keep,h,d]

theorem energy_drop_count (k : K4Free G) (hx : live G P x) {c : Nat}
    (eq : count (live G P) = count (live G (erase P x)) + c) :
    energy G (erase P x) + 8 * (c : Int) + 2 * extra G P x - (c : Int) * ((c : Int) - 1) ≤
      energy G P := by
  have size : count (discarded G P x) = c := by have := discarded_size G P x; omega
  have le := discarded_extra k hx
  have up := internal_pairs (marked G) (discarded G P x)
  have drop := energy_drop_exact k P x
  rw [size] at up drop
  omega

theorem energy_drop_one (k : K4Free G) (hx : live G P x)
    (eq : count (live G P) = count (live G (erase P x)) + 1) :
    energy G (erase P x) + 8 + 2 * extra G P x = energy G P := by
  have size : count (discarded G P x) = 1 := by have := discarded_size G P x; omega
  have alone : ∀ v, discarded G P x v → v = x :=
    fun _ h => one (Nat.le_of_eq size) h (discarded_self hx)
  have total : Exterior41.total (fun v => keep (discarded G P x v) (extra G P v)) =
      extra G P x := by
    have s := total_keep (fun v => v = x) (extra G P x)
    rw [count_singleton,Int.natCast_one,Int.one_mul] at s
    refine Eq.trans (total_congr ?_) s
    intro v
    by_cases h : discarded G P x v
    · have eh := alone v h
      simp [keep,eh,discarded_self hx]
    have ne : v ≠ x := fun e => h (e.symm ▸ discarded_self hx)
    simp [keep,h,ne]
  have up := internal_pairs (marked G) (discarded G P x)
  have lo : 0 ≤ mass (marked G) (discarded G P x) (discarded G P x) := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    unfold keep
    split <;> omega
  have drop := energy_drop_exact k P x
  rw [size] at up drop
  omega

/-- Apply the K₄-free Turán estimate to the discarded vertices of
the full induced marked graph, including noncritical edges. -/
theorem discarded_turan (k : K4Free G) (P : Set67) (x : V) :
    mass (marked G) (discarded G P x) (discarded G P x) ≤
      2 * (((count (discarded G P x) : Int) * count (discarded G P x)) / 3) := by
  let Q := inherited G (live G P)
  let H := inherited G (live G (erase P x))
  have supp (A : Set67) (v : V) : support (inherited G (live G A)) v ↔ live G A v := by
    refine ⟨fun ⟨_,h⟩ => h.2.1,fun h => ?_⟩
    exact WitnessCore.support_iff_degree_pos.mpr
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k h))
  have om : PathRank.omitted Q H = discarded G P x := by
    funext v
    simp [PathRank.omitted,Q,H,discarded,supp]
  have gc : cut Q (discarded G P x) = cut (marked G) (discarded G P x) :=
    Graph.ext (fun _ _ h => ⟨h.1.1,h.2⟩)
      (fun _ _ h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.2⟩)
  have free : K4Free Q := k.mono ((cut_sub ..).trans (marked_sub G))
  have b := PathRank.omitted_turan free H
  unfold PathRank.omittedEdges at b
  rw [om,gc] at b
  rw [PathRank.mass_eq]
  omega

theorem energy_drop_turan (k : K4Free G) (hx : live G P x) {c : Nat}
    (eq : count (live G P) = count (live G (erase P x)) + c) :
    energy G (erase P x) + 8 * (c : Int) + 2 * extra G P x -
      2 * (((c : Int) * c) / 3) ≤ energy G P := by
  have size : count (discarded G P x) = c := by have := discarded_size G P x; omega
  have le := discarded_extra k hx
  have up := discarded_turan k P x
  have drop := energy_drop_exact k P x
  rw [size] at up drop
  omega

end Erdos151.Order67.Master
