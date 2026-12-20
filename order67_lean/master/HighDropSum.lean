import order67_lean.master.HighDrop

/-! Sum the width bound over all high vertices, retaining the signed
correction for marked incidences with an inactive endpoint. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
variable {G : Host}

theorem high_swap (G F : Host) (f : V → Int) :
    Exterior41.total (fun x => keep (high G x) (neighbours F f x)) =
      Exterior41.total (fun v => (into F (high G) v : Int) * f v) := by
  simp only [neighbours,take_out]
  rw [transpose]
  apply total_congr
  intro v
  unfold into
  rw [← total_keep]
  apply total_congr
  intro x
  have eq := propext (show F.adj x v ↔ F.adj v x from ⟨fun e => F.symm e,fun e => F.symm e⟩)
  by_cases a : high G x <;> by_cases b : F.adj v x <;> simp [keep,a,b,eq]

private theorem high_marked (k : K4Free G) (cap : Cap G) (v : V) :
    2 * ((into (marked G) (high G) v : Int) * (13 + (bareDegree G v : Int))) ≤
    2 * ((into G (high G) v : Int) * ((degree G v : Int) + bareDegree G v)) +
      (2 * (13 - (degree G v : Int)) * Selection.j G v -
        2 * (Selection.t G v : Int) * ((degree G v : Int) + bareDegree G v)) := by
  have le : into (marked G) (high G) v ≤ Selection.j G v := count_mono fun _ h =>
    ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) h.1,h.2⟩
  have part : into G (high G) v = Selection.t G v + into (marked G) (high G) v := by
    apply Nat.le_antisymm
    · apply count_cover_le
      intro y h
      by_cases c : Common G v y
      · exact .inr ⟨h.1,h.2,c⟩
      exact .inl ⟨h.1,h.2,c⟩
    exact count_disjoint_le (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => ⟨h.1,h.2.1⟩)
      (fun _ h m => h.2.2 m.2.2)
  have deg := degree_le k cap v
  have gap := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le)
    (by omega : 0 ≤ 13 - (degree G v : Int))
  rw [part,Int.natCast_add,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 2,
    show 13 + (bareDegree G v : Int) =
      ((degree G v : Int) + bareDegree G v) + (13 - (degree G v : Int)) by omega,
    Int.mul_add,Int.mul_comm _ (13 - (degree G v : Int))]
  omega

/-- The same row is used at high counts 30, 31 and 32. The price
can depend on both degrees of the root and its active neighbours. -/
noncomputable def highSum (G : Host) (H : Nat) (r : V → Nat) (pen : V → Int) : Int :=
  Exterior41.total fun v =>
    let d := degree G v
    let b := bareDegree G v
    ((H : Int) - 2 * (Selection.t G v : Int)) * ((d : Int) + b) +
      2 * (13 - (d : Int)) * Selection.j G v +
      keep (high G v) (highLink G r v - pen v -
        2 * neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v)

theorem high_sum (k : K4Free G) (cap : Cap G) {H : Nat} (size : highCount G = H)
    (r : V → Nat) (pen : V → Int)
    (bound : ∀ x, high G x → pen x ≤ Selection.width G -
      2 * neighbours G (fun v => (degree G v : Int) + bareDegree G v) x + highLink G r x) :
    0 ≤ highSum G H r pen := by
  let w := fun v => (degree G v : Int) + bareDegree G v
  let b := fun v => 13 + (bareDegree G v : Int)
  let m := fun v => highLink G r v - pen v
  let c := fun v => 2 * (13 - (degree G v : Int)) * Selection.j G v -
      2 * (Selection.t G v : Int) * w v
  have sum : 2 * Exterior41.total (fun v => keep (high G v) (neighbours G w v)) ≤
      (H : Int) * Selection.width G + Exterior41.total (fun v => keep (high G v) (m v)) := by
    rw [← size,show highCount G = count (high G) from rfl,← total_keep,← total_add,← total_mul]
    apply Exterior41.total_le
    intro v
    by_cases h : high G v
    · have price := bound v h
      simp only [keep,if_pos h,m]
      change pen v ≤ Selection.width G - 2 * neighbours G w v + highLink G r v at price
      omega
    simp [keep,h]
  have lower : 2 * Exterior41.total (fun v => keep (high G v) (neighbours (marked G) b v)) ≤
      2 * Exterior41.total (fun v => keep (high G v) (neighbours G w v)) + Exterior41.total c := by
    rw [high_swap,high_swap,← total_mul,← total_mul,← total_add]
    exact Exterior41.total_le (high_marked k cap)
  have eq : highSum G H r pen = (H : Int) * Selection.width G +
      Exterior41.total (fun v => keep (high G v) (m v)) + Exterior41.total c -
      2 * Exterior41.total (fun v => keep (high G v) (neighbours (marked G) b v)) := by
    unfold Selection.width
    rw [← total_mul,← total_mul,← total_add,← total_add,← total_sub]
    apply total_congr
    intro v
    change ((H : Int) - 2 * (Selection.t G v : Int)) * w v +
        2 * (13 - (degree G v : Int)) * Selection.j G v +
        keep (high G v) (m v - 2 * neighbours (marked G) b v) = _
    simp only [c,w,Int.sub_mul]
    by_cases h : high G v <;> simp only [keep,h,if_true,if_false] <;> omega
  omega

noncomputable def highPenalty32 (G : Host) (x : V) : Int :=
  if Selection.r G x + Selection.a G x = 0 then
    min (4 * Selection.t12 (66-degree G x)) (4 * Selection.t12 (65-degree G x) + 16)
  else 4 * Selection.t12 (66-degree G x)

theorem high_penalty32 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) (fees : Selection32.Charges12) (low : exc (J G) ≤ 20)
    (x : V) (h : high G x) : highPenalty32 G x ≤ residual G (highExterior G x) := by
  obtain ⟨z,S,good,sub,card,drop,paid,_⟩ := high_walk k cap tables fl ex top x
  have cases : z = 0 ∨ (z = 1 ∧ Selection.r G x + Selection.a G x = 0) := by
    unfold highDrop at drop
    repeat' split at drop
    all_goals omega
  have d := degree_le k cap x
  have := degree_split G x
  unfold high at h
  have term := high_terminal cap sub good (fees _ (by omega) (by omega))
  have scan : (List.range 61).all (fun i => decide (52 ≤ i →
      Selection.t12 i = (ComparisonFloors.val Selection32.reduced12 i : Int))) = true := by
    decide +kernel
  have eq := of_decide_eq_true (List.all_eq_true.mp scan (count S)
    (List.mem_range.mpr (by omega))) (by omega)
  rw [← eq] at term
  unfold highPenalty32
  rcases cases with zero | ⟨one,u⟩
  · rw [show count S = 66 - degree G x by omega] at term
    split <;> omega
  rw [show count S = 65 - degree G x by omega] at term
  rw [if_pos u]
  omega

theorem high_all32 (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (size : highCount G = 32) (fees : Selection32.Charges12) (low : exc (J G) ≤ 20)
    {data : Selection.Data G} (L : Links G data.link) : 0 ≤ Selection.allHigh G data := by
  have top : supportSize G ≤ 37 := by
    have sub : supportSize G + highCount G ≤ count (fun _ : V => True) :=
      count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ a u => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) u)
    rw [count_all] at sub
    omega
  apply high_sum k cap size data.link (highPenalty32 G)
  intro x h
  have p := high_penalty32 k cap tables fl ex top fees low x h
  have link := high_link L x
  have width := high_width G x
  omega


theorem high_bare_balance (G : Host) :
    Exterior41.total (fun v => keep (active G v) (Selection.t G v : Int)) =
      Exterior41.total (fun v => keep (high G v) (Selection.r G v : Int)) :=
  mass_symm (Selection.bareNet G) (active G) (high G)

/-- Each marked neighbour contributes at least six units of width.
The bare contributions keep their full weights. -/
private theorem high_neighbours (k : K4Free G) (cap : Cap G) (done : Complete G) (x : V) :
    neighbours (Selection.bareNet G) (fun v => (degree G v : Int) + bareDegree G v) x +
        6 * (degree (marked G) x : Int) ≤
      neighbours G (fun v => (degree G v : Int) + bareDegree G v) x := by
  rw [Int.mul_comm 6,← neighbours_const]
  unfold neighbours
  rw [← total_add]
  apply Exterior41.total_le
  intro v
  have := degree_ge k cap done v
  change keep (Bare G x v) _ + keep (G.adj x v ∧ Common G x v) _ ≤ _
  by_cases e : G.adj x v
  · by_cases c : Common G x v <;> simp [keep,Bare,e,c] ; omega
  simp [keep,Bare,e]

theorem high_sum_pure (k : K4Free G) (cap : Cap G) (done : Complete G) {H : Nat}
    (size : highCount G = H) (r : V → Nat) (pen : V → Int)
    (bound : ∀ x, high G x → pen x ≤ Selection.width G -
      2 * neighbours G (fun v => (degree G v : Int) + bareDegree G v) x + highLink G r x) :
    0 ≤ Exterior41.total (fun v =>
      ((H : Int) - 2 * (Selection.t G v : Int)) * ((degree G v : Int) + bareDegree G v) +
      keep (high G v) (highLink G r v - pen v - 12 * degree (marked G) v)) := by
  let w := fun v => (degree G v : Int) + bareDegree G v
  let m := fun v => highLink G r v - pen v - 12 * degree (marked G) v
  have sum : 2 * Exterior41.total
      (fun v => keep (high G v) (neighbours (Selection.bareNet G) w v)) ≤
      (H : Int) * Selection.width G + Exterior41.total (fun v => keep (high G v) (m v)) := by
    rw [← size,show highCount G = count (high G) from rfl,← total_keep,← total_add,← total_mul]
    apply Exterior41.total_le
    intro v
    by_cases h : high G v
    · have price := bound v h
      have pay := high_neighbours k cap done v
      change neighbours (Selection.bareNet G) w v + 6 * (degree (marked G) v : Int) ≤
        neighbours G w v at pay
      change pen v ≤ Selection.width G - 2 * neighbours G w v + highLink G r v at price
      simp only [keep,if_pos h,m]
      omega
    simp [keep,h]
  rw [high_swap] at sum
  have eq : Exterior41.total (fun v =>
      ((H : Int) - 2 * (Selection.t G v : Int)) * w v + keep (high G v) (m v)) =
      (H : Int) * Selection.width G + Exterior41.total (fun v => keep (high G v) (m v)) -
      2 * Exterior41.total (fun v => (Selection.t G v : Int) * w v) := by
    unfold Selection.width
    rw [← total_mul,← total_mul,← total_add,← total_sub]
    apply total_congr
    intro v
    simp only [w,Int.sub_mul,Int.mul_assoc]
    omega
  rw [eq]
  unfold Selection.t
  omega

end Erdos151.Order67.Master

