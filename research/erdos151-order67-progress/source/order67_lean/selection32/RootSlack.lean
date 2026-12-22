import order67_lean.selection32.Comparisons
import order67_lean.selection32.Paths

/-! Separate the active and exterior root estimates on each actual pair.
The degree-thirteen correction is proved here, independently of both. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Weighted27.Ramsey
noncomputable section
variable {G : Host} {x y z : V} {a b : Paint} {c : Triple} {mode : Mode}

def pureAt (G : Host) (x : V) :=
  total fun y => keep (bareDegree G y = 13 ∧ ¬ Bare G y x) 1

def outFee (G : Host) (x : V) :=
  total fun y => keep (outerRoot G y ∧ ¬ Bare G y x) (fee (degree G y) (bareDegree G y))

def spokeLoad (G : Host) (x y : V) :=
  total fun z => keep (Bare G y z) (pointLoad G z x)

theorem gain_split (G : Host) (x : V) :
    gainAt G x = 21*outFee G x + 252*pureAt G x := by
  unfold outFee pureAt
  rw [← total_mul, ← total_mul, ← total_add]
  apply total_congr
  intro y
  by_cases no : Bare G y x <;> by_cases h : outerRoot G y <;>
    by_cases p : bareDegree G y = 13 <;> simp [keep,no,rootGain,h,p]

theorem outerAt_swap (G : Host) (x : V) :
    outerAt G x = total (fun y =>
      keep (outerRoot G y ∧ ¬ Bare G y x) (spokeLoad G x y)) := by
  unfold outerAt
  change total (fun z => (count (fun y => outerRoot G y ∧ Bare G z y) : Int) *
    pointLoad G z x) = _
  simp only [← total_keep]
  rw [transpose]
  apply total_congr
  intro y
  unfold spokeLoad
  rw [take_out]
  apply total_congr
  intro z
  have e : Bare G z y ↔ Bare G y z := ⟨fun a => (bareGraph G).symm a,
    fun a => (bareGraph G).symm a⟩
  by_cases no : Bare G y x
  · by_cases b : Bare G y z
    · have n : ¬ G.adj z x := fun h => no.2 ⟨z,G.symm b.1,h⟩
      have f : ¬ Bare G z x := fun a => n a.1
      have m : ¬ (marked G).adj z x := fun a => n a.1
      simp [pointLoad,keep,f,m]
    · simp [keep,no,e,b]
  · by_cases h : outerRoot G y <;> by_cases b : Bare G y z <;> simp [keep,no,e,h,b]

theorem no_crossing_at_root (hx : fives G x) (h : outerRoot G y)
    (n : ¬ Bare G y x) : ¬ G.adj y x := by
  intro edge
  have mark : (marked G).adj y x :=
    ⟨edge,Classical.byContradiction (fun no => n ⟨edge,no⟩)⟩
  have sub : count (fun v => v=x) ≤ into (marked G) (active G) y :=
    count_mono (fun v (e : v=x) => e.symm ▸ (show active G x ∧ (marked G).adj y x from ⟨hx.1,mark⟩))
  rw [count_singleton,h.2.2] at sub
  omega

namespace Joined

def insideL (d : Joined G x a b) :=
  total fun y => keep (active G y ∧ remaining x y) (localL d.graph (remaining x) y)

def outsideL (d : Joined G x a b) :=
  total fun y => keep (outerRoot G y ∧ ¬ Bare G y x) (localL d.graph (remaining x) y)

/-- Every missed pure vertex retains all thirteen edges. -/
theorem pure (d : Joined G x a b) (k : K4Free G) (cap : Cap G)
    (hx : fives G x) (b13 : bareDegree G y = 13) (no : ¬ Bare G y x) :
    into d.graph (remaining x) y = 13 := by
  have ne : y ≠ x := fun e => by rw [e,hx.2] at b13; omega
  have lo : bareDegree G y ≤ into d.graph (remaining x) y := by
    apply count_mono
    intro z h
    have zx : z ≠ x := fun e => no (e ▸ h)
    exact ⟨zx,(d.records hx).1 y z ne zx h⟩
  have hi : into d.graph (remaining x) y ≤ degree G y := by
    apply count_mono
    intro z h
    exact h.2.2.2.elim (fun e => e.1) (fun e => e.1.1)
  have := degree_le k cap y
  omega

theorem split_extra (d : Joined G x a b) (fees : Charges12)
    (k : K4Free G) (cap : Cap G) (hx : fives G x) :
    d.insideL + d.outsideL + 6*pureAt G x ≤ d.extra := by
  unfold insideL outsideL pureAt extra extra66
  rw [← total_add,← total_mul,← total_add]
  apply total_le
  intro y
  by_cases ry : remaining x y
  · have ok : ComparisonOK G (remaining x) d.graph := comparison_ok d.good
    have bound : Bound d.graph (remaining x) 13 := fun A h ind => cap _ (ok.safe A h ind)
    have h := localL_nonneg fees ok.triangleFree bound (remaining_size x) ry
    simp only [keep,if_pos ry]
    apply Int.add_le_add
    · by_cases o : outerRoot G y
      · have off : ¬ active G y := o.1
        rw [if_neg (fun (t : active G y ∧ remaining x y) => off t.1)]
        split <;> omega
      · rw [if_neg (fun (t : outerRoot G y ∧ ¬ Bare G y x) => o t.1)]
        split <;> omega
    · by_cases p : bareDegree G y = 13 ∧ ¬ Bare G y x
      · rw [if_pos p,if_pos (d.pure k cap hx p.1 p.2)]
        omega
      · rw [if_neg p]
        split <;> omega
  · have eq : y = x := by unfold remaining at ry; exact Classical.byContradiction ry
    subst y
    have off : ¬ outerRoot G x := fun t => t.1 hx.1
    simp [keep,ry,off,hx.2]
end Joined

namespace Six

/-- The two root estimates are separate. They use slack L only and do not
spend any of the pure-degree-thirteen correction. -/
structure RootBounds (s : Six G x mode c a) : Prop where
  exterior : ∀ i y, outerRoot G y → ¬ G.adj y x →
    fee (degree G y) (bareDegree G y) + spokeLoad G x y ≤
      localL (s.first i).graph (remaining x) y + localL (s.second i).graph (remaining x) y
  active : ∀ i, 320 + 20*activeAt G x ≤ 7*((s.first i).insideL + (s.second i).insideL)

theorem root_slack (s : Six G x mode c a) (fees : Charges12)
    (k : K4Free G) (cap : Cap G) (hx : fives G x) (h : s.RootBounds) :
    localSlack G x ≤ 7*s.extra := by
  have pair (i : Fin 3) : 7*(outFee G x + outerAt G x) + 320 + 20*activeAt G x +
      84*pureAt G x ≤ 7*((s.first i).extra + (s.second i).extra) := by
    have outer : outFee G x + outerAt G x ≤ (s.first i).outsideL + (s.second i).outsideL := by
      rw [outerAt_swap]
      unfold outFee Joined.outsideL
      rw [← total_add,← total_add]
      apply total_le
      intro y
      by_cases ok : outerRoot G y ∧ ¬ Bare G y x
      · simp only [keep,if_pos ok]
        exact h.exterior i y ok.1 (no_crossing_at_root hx ok.1 ok.2)
      · simp only [keep,if_neg ok]; exact Int.le_refl _
    have := h.active i
    have := (s.first i).split_extra fees k cap hx
    have := (s.second i).split_extra fees k cap hx
    omega
  have := pair 0
  have := pair 1
  have := pair 2
  unfold localSlack extra
  rw [gain_split]
  omega
end Six

def RootExtension (G : Host) (row : PriceCase) (c : Triple) : Prop :=
  K4Free G → Cap G → Deletions G → Admissible G (outside G) c →
  Needed G (outside G) c → crossings G ≤ 7 →
  ∀ x, fives G x → ∀ a : Paint, Good (inherited G (inner G x)) a →
    ∃ s : Six G x row.mode c a, s.spent ≤ crossingLimit G row.mode ∧
      (row.mode = .slack → s.RootBounds)

theorem crossing_of_roots {row : PriceCase} (fees : Charges12) (r : RootExtension G row c) :
    CrossingExtension G row c := by
  intro k cap del ad need seven x hx a h
  obtain ⟨s,paid,roots⟩ := r k cap del ad need seven x hx a h
  exact ⟨s,paid,fun h => s.root_slack fees k cap hx (roots h)⟩

end
end Erdos151.Order67.Selection32
