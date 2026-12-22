import order67_lean.master.Initial34
import order67_lean.master.FourLow

/-! Family inequalities on every pure root of bare degree at least ten.
The two inequalities use the same neighbourhood and active set. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Adapters
open scoped Classical
open private ten_contacts from order67_lean.master.ContactBounds
open private low_contacts marked_zero antiBound tfTwo splitSize zeroBound fourTwo bounded
  from order67_lean.lowerprices.Pure
open private contact_eq from order67_lean.master.PureTwelve
variable {G : Host}

/-- The cap on the neighbourhood of a single marked vertex leaves at
most eight positions in a triangle-free graph with no independent four. -/
private theorem tfThree {S : Set67} (b : bounded G S 3)
    (tf : WitnessCore.TriangleFreeOn G S) : count S ≤ 8 := by
  apply Nat.le_of_not_gt
  intro big
  have val (x) (sx : S x) : count S = 9 ∧ into G S x = 3 := by
    have a : into G S x ≤ 3 := b _ (fun _ h => h.1)
      (fun y t sy st edge => tf x y t sx sy.1 st.1 ⟨sy.2,edge,G.symm st.2⟩)
    have := tfTwo (antiBound b sx) (fun i j l ai aj al => tf i j l ai.1 aj.1 al.1)
    have := splitSize G S x
    omega
  have eq : twice (cut G S) = count S * (3:Int) := by
    rw [← sum_degree,← total_keep]
    apply total_congr
    intro x
    by_cases sx : S x
    · rw [inside_degree sx,(val x sx).2]
      simp [keep,sx]
    · have z : degree (cut G S) x = 0 := count_empty fun _ a => sx a.2.1
      simp [z,keep,sx]
  have ex : ∃ x, S x := by
    apply Classical.byContradiction
    intro none
    have := count_empty (S := S) fun x a => none ⟨x,a⟩
    omega
  obtain ⟨x,sx⟩ := ex
  rw [twice_edges,(val x sx).1] at eq
  omega

/-- On the uncovered set an independent four would extend the ten
bare neighbours to a safe fourteen. The neighbour and nonneighbour
bounds are both eight. -/
theorem zero10 (k : K4Free G) (cap : Cap G) (v : V)
    (b : Reduction.bareDegree G v = 10) : noContact G v ≤ 17 := by
  let S := Pure.zeros G v
  have bnd : bounded G S 3 := by
    have h := zeroBound cap v
    rw [b] at h
    exact h
  change count S ≤ 17
  by_cases has : ∃ x, S x
  · obtain ⟨x,sx⟩ := has
    have a : into G S x ≤ 8 := tfThree
      (S := fun y => S y ∧ G.adj x y)
      (fun U sub => bnd U fun y h => (sub y h).1)
      (fun i j l ai aj al => k x i j l ai.2 aj.2 al.2)
    have := fourTwo k (antiBound bnd sx)
    have := splitSize G S x
    omega
  · rw [count_empty (fun x sx => has ⟨x,sx⟩)]
    omega

private theorem family_raw (k : K4Free G) (cap : Cap G)
    (part : Initial34.Partition G) (v : V) (p : degree G v = Reduction.bareDegree G v) :
    Pay.rawBare G v + 8 * (Selection.r G v : Int) ≤ 12 * (degree G v : Int) := by
  have top (y : V) : Reduction.bareDegree G y ≤ 13 := by
    have := degree_split G y
    have := degree_le k cap y
    omega
  have anchor {y : V} (vy : G.adj v y) : Reduction.Bare G v y := by
    refine ⟨vy,fun h => ?_⟩
    have := degree_split G v
    have := WitnessCore.support_iff_degree_pos.mp
      (show support (marked G) v from ⟨y,vy,h⟩)
    omega
  change Pay.rawBare G v + 8 * (count (fun y => active G y ∧ Reduction.Bare G v y) : Int)
      ≤ 12 * (count (G.adj v) : Int)
  unfold Pay.rawBare
  rw [← indicator,← indicator,← total_mul,← total_mul,← total_add]
  apply Exterior41.total_le
  intro y
  have := top y
  by_cases e : G.adj v y
  · by_cases a : active G y
    · have low : ¬ 6 ≤ Reduction.bareDegree G y := fun h => (part y).mpr h a
      simp only [keep,e,a,anchor e,if_true,true_and]
      omega
    simp only [keep,e,a,anchor e,if_true,false_and,if_false]
    omega
  simp [keep,e,show ¬ Reduction.Bare G v y from fun h => e h.1]

private theorem family_six (k : K4Free G) (cap : Cap G) (v : V)
    (lo : 11 ≤ Reduction.bareDegree G v) : Selection.r G v ≤ 6 := by
  let I := Adapters.collect (Reduction.Bare G v)
  let L := Adapters.collect (fun y => active G y ∧ Reduction.Bare G v y)
  have i : I.card = Reduction.bareDegree G v := (count_eq_card I fun _ => mem_collect).symm
  have l : L.card = Selection.r G v := (count_eq_card L fun _ => mem_collect).symm
  have ind : (toSimple G).IsIndepSet I := by
    intro a ha b hb _ e
    have x := mem_collect.mp ha
    have y := mem_collect.mp hb
    exact x.2 ⟨_,G.symm y.1,G.symm e⟩
  have sub : L ⊆ I := fun _ h => mem_collect.mpr (mem_collect.mp h).2
  have out : v ∉ I := fun h => G.loopless _ (mem_collect.mp h).1
  have low : ∀ y ∈ L, bareDegree (toSimple G) y ≤ 5 := by
    intro y hy
    rw [simple_bare]
    exact WitnessCore.active_low k cap (mem_collect.mp hy).1
  have bare : ∀ y ∈ L, Bare (toSimple G) v y := fun _ hy => (mem_collect.mp hy).2
  rw [← l]
  exact (G11.anchor_limits (simple_k4 k) (simple_cap cap) ind sub out low bare).1 (by omega)

/-- A single formula for the upper limits seven, six, five and four
on the active neighbours of a pure high. -/
theorem family_size (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (done : Complete G) (part : Initial34.Partition G) (v : V)
    (p : degree G v = Reduction.bareDegree G v) (lo : 10 ≤ Reduction.bareDegree G v) :
    Selection.r G v + Reduction.bareDegree G v ≤ 17 := by
  have top := degree_le k cap v
  have br := Initial34.br part v
  have ht := Initial34.ht G v
  by_cases b : Reduction.bareDegree G v = 10
  · have := family_raw k cap part v p
    have := (ten_contacts k cap done p b).1
    omega
  have := family_six k cap v (by omega)
  by_cases c : Reduction.bareDegree G v = 12
  · have ne : highBare G v ≠ 6 := noPure k cap v (by omega) c
    omega
  by_cases d : Reduction.bareDegree G v = 13
  · have := fourLow k cap stop v p d
    omega
  omega

def familyF (b t : Nat) : Int :=
  if b = 10 then 50 else if b = 11 then (if t ≤ 6 then 36 else 37)
  else if b = 12 then 25 else 13

def familyZ (b : Nat) : Int :=
  if b = 10 then 17 else if b = 11 then 8 else if b = 12 then 3 else 0

theorem family_contact (part : Initial34.Partition G) (v : V) :
    privateContact G v = 4 * ((Reduction.highCount G : Int) - Selection.t G v - 1) +
      2 * neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) v := by
  unfold privateContact neighbours
  rw [Initial34.ht,← total_mul]
  congr 1
  apply total_congr
  intro w
  rw [Initial34.ht]
  have := Initial34.br part w
  change keep (Reduction.Bare G v w) _ = 2 * keep (Reduction.Bare G v w) _
  dsimp only; unfold keep
  split <;> omega

theorem family_deficit (part : Initial34.Partition G) (v : V) :
    neighbours (Selection.bareNet G)
      (fun y => (Selection.r G y : Int) + min (Selection.r G y : Int)
        (14 - (Reduction.bareDegree G v : Int))) v + privateDeficit G v =
      neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) v +
        (Reduction.bareDegree G v : Int) * (14 - (Reduction.bareDegree G v : Int)) := by
  have h := total_keep (Reduction.Bare G v) (14 - (Reduction.bareDegree G v : Int))
  change _ = (Reduction.bareDegree G v : Int) * _ at h
  unfold privateDeficit neighbours
  rw [← h,← total_add,← total_add]
  apply total_congr
  intro y
  rw [Initial34.ht]
  have := Initial34.br part y
  change keep (Reduction.Bare G v y) _ + keep (Reduction.Bare G v y) _ =
    keep (Reduction.Bare G v y) _ + keep (Reduction.Bare G v y) _
  simp only [keep,max_def,min_def]
  split <;> first | rfl | (split <;> split <;> omega)

private theorem family_base (cap : Cap G) (v : V)
    (p : degree G v = Reduction.bareDegree G v) (lo : 10 ≤ Reduction.bareDegree G v) :
    4 * (66 - (Reduction.bareDegree G v : Int)) -
      2 * Reduction.bareDegree G v * (14 - (Reduction.bareDegree G v : Int)) +
      2 * privateDeficit G v - 4 * noContact G v ≤ privateContact G v := by
  have h : high G v := by unfold high; omega
  have eq := Pay.lowOut_eq G v
  simp only [marked_zero p,keep,h,not_true_eq_false,if_false] at eq
  have low := low_contacts cap p
  rw [contact_eq p (by omega),Int.mul_assoc 2]
  omega

/-- The sum over all bare neighbours pays the cap-two demands of
low outsiders, including the private-user allowance in the second sum. -/
theorem family_pair (k : K4Free G) (cap : Cap G) (done : Complete G)
    (part : Initial34.Partition G) (hi : Reduction.highCount G = 33) (pr : PureRows G)
    (v : V) (p : degree G v = Reduction.bareDegree G v) (lo : 10 ≤ Reduction.bareDegree G v) :
    2 * (34 - (Selection.r G v : Int)) -
      familyF (Reduction.bareDegree G v) (Selection.t G v) ≤
      neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int)) v ∧
    2 * (34 - (Selection.r G v : Int)) - 2 * familyZ (Reduction.bareDegree G v) ≤
      neighbours (Selection.bareNet G) (fun y => (Selection.r G y : Int) +
        min (Selection.r G y : Int) (14 - (Reduction.bareDegree G v : Int))) v := by
  have eq := family_contact part v
  have df := family_deficit part v
  have br := Initial34.br part v
  have ht := Initial34.ht G v
  have top := degree_le k cap v
  have base := family_base cap v p lo
  rw [Int.mul_assoc 2] at base
  have nonneg : 0 ≤ privateDeficit G v := by
    rw [← total_zero]
    exact Exterior41.total_le fun w => by unfold keep; split <;> omega
  by_cases b : Reduction.bareDegree G v = 10
  · have := zero10 k cap v b
    have := (ten_contacts k cap done p b).2
    simp only [familyF,familyZ,b,if_true]
    rw [b] at df base
    omega
  have e := pr v p (by omega)
  by_cases c : Reduction.bareDegree G v = 11
  · have := e.zero11 c
    have := e.floor11 c
    simp only [familyF,familyZ,c,if_true,show ¬ (11:Nat) = 10 by decide,if_false]
    rw [c] at df base
    by_cases t : Selection.t G v ≤ 6
    · have := e.lift11 c (.inl (by omega))
      rw [if_pos t]
      omega
    rw [if_neg t]
    omega
  by_cases d : Reduction.bareDegree G v = 12
  · have := e.zero12 d
    have := e.floor12 d
    have u : familyF 12 (Selection.t G v) = 25 := rfl
    rw [d,u,show familyZ 12 = 3 from rfl]
    rw [d] at df base
    omega
  have z : Reduction.bareDegree G v = 13 := by omega
  have := e.zero13 z
  have u : familyF 13 (Selection.t G v) = 13 := rfl
  rw [z,u,show familyZ 13 = 0 from rfl]
  rw [z] at df base
  omega

end Erdos151.Order67.Master
