import order67_lean.selection32.Average
import order67_lean.selection32.Order
import order67_lean.selection32.Step

/-! The uniform order used by the level −1 systems. Here i0 = 35 − T_min.
The row input to the averaging lemma uses the *actual* inactive contact
count. The output uses only the worst rounded saving over the allowed counts. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical

variable {G : Host} {i0 : Nat}

private theorem parted {U X Y : Set67} (split : ∀ u, U u ↔ X u ∨ Y u)
    (disjoint : ∀ u, X u → ¬ Y u) : count U = count X + count Y :=
  Nat.le_antisymm (count_cover_le (fun u => (split u).mp))
    (count_disjoint_le (fun u h => (split u).mpr (.inl h))
      (fun u h => (split u).mpr (.inr h)) disjoint)

private theorem byActivity (G : Host) (F : Set67) :
    count F = count (fun x => outside G x ∧ F x) + count (fun x => active G x ∧ F x) := by
  apply parted
  · intro u
    by_cases a : active G u <;> simp [outside,complement,a]
  · exact fun _ h e => h.1 e.1

private theorem exteriorPartition (k : K4Free G) (cap : Cap G) (F : Set67) :
    count (fun x => outside G x ∧ F x) =
    count (fun x => inactive G x ∧ F x) + count (fun x => highs G x ∧ F x) := by
  apply parted
  · intro u
    by_cases h : highs G u
    · simp [high_out k cap h,h,inactive]
    · simp [h,inactive]
  · exact fun _ a b => a.1.2 b.1

theorem inactive_size (k : K4Free G) (cap : Cap G) :
    count (inactive G) + highCount G + supportSize G = 67 := by
  have h := byActivity G (fun _ => True)
  rw [exteriorPartition k cap,count_all] at h
  simp only [and_true] at h
  exact h.symm

noncomputable def bareInto (G : Host) (S : Set67) (v : V) :=
  count fun u => S u ∧ Bare G v u

theorem bare_partition (k : K4Free G) (cap : Cap G) (v : V) :
    bareDegree G v =
      bareInto G (inactive G) v + bareInto G (highs G) v + bareInto G (active G) v := by
  have h := byActivity G (Bare G v)
  rw [exteriorPartition k cap] at h
  exact h

theorem marked_partition (k : K4Free G) (cap : Cap G) (v : V) :
    j G v = ell G v + into (marked G) (highs G) v :=
  exteriorPartition k cap ((marked G).adj v)

theorem exterior_degree (G : Host) (v : V) :
    j G v + into (marked G) (active G) v + bareDegree G v = degree G v := by
  rw [← degree_split G v]
  exact congrArg (· + bareDegree G v) (byActivity G ((marked G).adj v)).symm

/-- Number of inactive positions that the row permits, after removing bare
neighbours and the vertex itself. No truncation is needed, by `Z_exact`. -/
noncomputable def Z (G : Host) (i0 : Nat) (v : V) : Nat :=
  i0 - (bareDegree G v - bareInto G (highs G) v - bareInto G (active G) v)
    - (if inactive G v then 1 else 0)

theorem inactive_room (room : count (inactive G) ≤ i0) (v : V) :
    ell G v + bareInto G (inactive G) v + (if inactive G v then 1 else 0) ≤ i0 := by
  let L := fun u => inactive G u ∧ G.adj v u
  have sum : ell G v + bareInto G (inactive G) v ≤ count L :=
    count_disjoint_le (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => ⟨h.1,h.2.1⟩)
      (fun _ m b => b.2.2 m.2.2)
  by_cases h : inactive G v
  · have := count_lt (S := L) (fun _ e => e.1) h (fun e => G.loopless v e.2)
    rw [if_pos h]
    omega
  · have := count_mono (S := L) (T := inactive G) (fun _ e => e.1)
    rw [if_neg h]
    omega

theorem Z_exact (k : K4Free G) (cap : Cap G) (room : count (inactive G) ≤ i0) (v : V) :
    (Z G i0 v : Int) = (i0 : Int) -
      ((bareDegree G v : Int) - bareInto G (highs G) v - bareInto G (active G) v)
        - (if inactive G v then 1 else 0 : Int) := by
  have a := inactive_room room v
  have b := bare_partition k cap v
  unfold Z
  by_cases h : inactive G v
  · rw [if_pos h] at a
    rw [if_pos h,if_pos h]
    omega
  · rw [if_neg h] at a
    rw [if_neg h,if_neg h]
    omega

theorem ell_le_Z (k : K4Free G) (cap : Cap G) (room : count (inactive G) ≤ i0) (v : V) :
    ell G v ≤ Z G i0 v := by
  have a := inactive_room room v
  have b := bare_partition k cap v
  unfold Z
  omega

/-- Summed version for any of the earlier vertex groups. The right hand
side counts oriented marked incidences into highs. -/
theorem hinc (k : K4Free G) (cap : Cap G) (room : count (inactive G) ≤ i0) (group : Set67) :
    total (fun v => keep (group v ∧ outside G v) ((j G v - Z G i0 v : Nat) : Int)) ≤
    total (fun v => keep (group v ∧ outside G v) (into (marked G) (highs G) v)) := by
  apply total_le
  intro v
  by_cases h : group v ∧ outside G v
  · rw [show keep _ _ = _ from if_pos h,show keep _ _ = _ from if_pos h]
    have a := ell_le_Z k cap room v
    have b := marked_partition k cap v
    omega
  · simp [keep,h]

theorem earlier_partition (G : Host) (r : V → Nat) (v : V) :
    s G r v = ell G v +
      count (fun u => link G (highs G) v u ∧ r u < r v) := by
  apply parted
  · intro u
    change ((inactive G u ∨ highs G u ∧ r u < r v) ∧ (marked G).adj v u) ↔
      (inactive G u ∧ (marked G).adj v u) ∨ (highs G u ∧ (marked G).adj v u) ∧ r u < r v
    by_cases m : (marked G).adj v u <;> simp [m]
  · exact fun _ a b => a.1.2 b.1.1


/-- `a` earlier high neighbours give `l+a` earlier exterior neighbours
when the number of marked neighbours in I is `l`. -/
def atRank (jv i0 l a : Nat) : Int :=
  102 * ((q jv : Int) - qStep i0 l (l + a))

noncomputable def meanSaving (jv i0 l : Nat) : Int :=
  ((List.range (jv-l+1)).map (atRank jv i0 l)).sum / ((jv-l+1 : Nat) : Int)

private def minThrough (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => min (minThrough f n) (f (n+1))

private theorem through_le (f : Nat → Int) {l n : Nat} (h : l ≤ n) :
    minThrough f n ≤ f l := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h, minThrough]
    exact Int.le_refl _
  | succ n ih =>
    rw [minThrough]
    rcases Nat.lt_or_eq_of_le h with lt | e
    · exact Int.le_trans (Int.min_le_left ..) (ih (Nat.le_of_lt_succ lt))
    · rw [e]
      exact Int.min_le_right ..

/-- The integer row function `saved(j,z,i0<=6)` of Check33.py. The floor
is taken after applying 102 and before minimizing over possible l. -/
noncomputable def saved (jv zv i0 : Nat) : Int :=
  minThrough (meanSaving jv i0) (min zv jv)

noncomputable def savedProfile (G : Host) (i0 : Nat) (v : V) : Int :=
  saved (j G v) (Z G i0 v) i0

theorem saved_bound {jv zv l n : Nat} (hz : l ≤ zv) (hn : jv = l + n) :
    ((n + 1 : Nat) : Int) * saved jv zv i0 ≤
      ((List.range (n + 1)).map (atRank jv i0 l)).sum := by
  have le : saved jv zv i0 ≤ meanSaving jv i0 l :=
    through_le _ (Nat.le_min.mpr ⟨hz,by omega⟩)
  unfold meanSaving at le
  rw [show jv-l = n by omega] at le
  rw [Int.mul_comm]
  exact Int.mul_le_of_le_ediv (by omega) le

private theorem high_pull (G : Host) (f : V → Int) :
    highSum G (fun v => 102 * f v) = 102 * highSum G f := by
  unfold highSum
  rw [← total_mul]
  apply total_congr
  intro v
  by_cases hv : highs G v <;> simp [keep,hv]

/-- One order works for the whole sum over highs. Its rank is a position
in a permutation of the highs, not a separate permutation per vertex. -/
theorem uniform_saved (k : K4Free G) (cap : Cap G) (room : count (inactive G) ≤ i0) :
    ∃ r : V → Nat, Ordered G r ∧ (∀ v, highs G v → r v < 67) ∧
      highSum G (savedProfile G i0) ≤ 102 * highSum G (fun v =>
        (q (j G v) : Int) - qStep i0 (ell G v) (s G r v)) := by
  let N := link G (highs G)
  let value := fun v => atRank (j G v) i0 (ell G v)
  obtain ⟨l,nd,mem,avg⟩ := uniform_order (highs G) N
    (fun _ _ _ h => h.1) (fun v _ h => G.loopless v h.2.1)
    value (savedProfile G i0) (fun v _ =>
      saved_bound (ell_le_Z k cap room v) (marked_partition k cap v))
  have idx (v : V) (hv : highs G v) : l.idxOf v < l.length :=
    List.idxOf_lt_length_iff.mpr ((mem v).mpr hv)
  refine ⟨fun v => l.idxOf v,?_,?_,?_⟩
  · intro x y hx hy e
    have eq := List.getElem_idxOf (idx x hx)
    simp only [e,List.getElem_idxOf (idx y hy)] at eq
    exact eq.symm
  · intro v hv
    have hl := nd.length_le_of_subset (l₂ := List.finRange 67) (fun {_} _ => List.mem_finRange _)
    rw [List.length_finRange] at hl
    exact Nat.lt_of_lt_of_le (idx _ hv) hl
  · rw [← high_pull]
    apply Int.le_trans avg
    apply total_le
    intro v
    simp only [earlier_partition]
    exact Int.le_refl _

end Erdos151.Order67.Selection32
