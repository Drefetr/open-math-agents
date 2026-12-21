import order67_lean.master.NineCost30

/-! The price received by a light root depends on which of its heavy
neighbours are large. Check every such submask of every accepted
eight-chart against the same integer bound. -/
namespace Erdos151.Order67.Master.Price30
open PathRank

noncomputable def part8 (big : Bool) (g : Group) (m t : Nat) (i : Fin g.rows.length) : Int :=
  let r := g.rows.get i
  if m.testBit i.val then
    if t.testBit i.val then fee big (bits g.rows.length r) (bits g.rows.length (r &&& m))
    else fee9 big (bits g.rows.length r) (bits g.rows.length (r &&& m)) (bits g.rows.length (r &&& t))
  else 0

open private fast fast_eq from order67_lean.pathrank.SeedSlack

noncomputable def cost8 (big : Bool) (g : Group) (m t : Nat) : Int :=
  ((List.finRange g.rows.length).map fun i =>
    let r := g.rows.get i
    if m.testBit i.val then
      let p := fast g.rows.length r
      let j := fast g.rows.length (r &&& m)
      if t.testBit i.val then fee big p j
      else fee9 big p j (fast g.rows.length (r &&& t))
    else 0).sum

theorem cost8_eq (big : Bool) (g : Group) (m t : Nat) :
    cost8 big g m t = ((List.finRange g.rows.length).map (part8 big g m t)).sum := by
  simp only [cost8,fast_eq]
  rfl

noncomputable def check8 (l : Nat) (g : Group) : Bool :=
  g.rows.length != 8 || g.masks.all fun m => !g.accept m ||
    (List.range' l 32).all fun t => (t &&& m) != t ||
      (decide (86 ≤ cost8 false g m t) && decide (72 ≤ cost8 true g m t))

set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
private theorem check8_0 : batch0.all (check8 0) = true := by decide +kernel
private theorem check8_1 : batch0.all (check8 32) = true := by decide +kernel
private theorem check8_2 : batch0.all (check8 64) = true := by decide +kernel
private theorem check8_3 : batch0.all (check8 96) = true := by decide +kernel
private theorem check8_4 : batch0.all (check8 128) = true := by decide +kernel
private theorem check8_5 : batch0.all (check8 160) = true := by decide +kernel
private theorem check8_6 : batch0.all (check8 192) = true := by decide +kernel
private theorem check8_7 : batch0.all (check8 224) = true := by decide +kernel

private theorem first8 : ∀ g ∈ book, g.rows.length = 8 → g ∈ batch0 := by
  let rest := batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++
    batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12
  have no : rest.all (fun g => g.rows.length != 8) = true := by decide +kernel
  intro g mem d
  have eq : book = batch0 ++ rest := by simp only [book,rest,List.append_assoc]
  rw [eq] at mem
  rcases List.mem_append.mp mem with h | h
  · exact h
  have := List.all_eq_true.mp no g h
  simp [d] at this

theorem eight_cost (big : Bool) (g : Group) (m t : Nat) (hg : g ∈ book) (hm : m ∈ g.masks)
    (acc : g.accept m = true) (d : g.rows.length = 8) (ts : t &&& m = t) (small : t < 256) :
    (if big then 72 else 86) ≤ ((List.finRange g.rows.length).map (part8 big g m t)).sum := by
  have step (l : Nat) (test : batch0.all (check8 l) = true) (inRange : l ≤ t ∧ t < l+32) :
      (if big then 72 else 86) ≤ cost8 big g m t := by
    have ok := List.all_eq_true.mp test g (first8 g hg d)
    simp only [check8,d,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ok
    have h := ok m hm
    simp only [acc,Bool.not_true,Bool.false_or,List.all_eq_true] at h
    have both := h t (List.mem_range'_1.mpr inRange)
    simp only [ts,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at both
    cases big
    · exact both.1
    exact both.2
  rw [← cost8_eq]
  by_cases h0 : t < 32
  · exact step _ check8_0 (by omega)
  by_cases h1 : t < 64
  · exact step _ check8_1 (by omega)
  by_cases h2 : t < 96
  · exact step _ check8_2 (by omega)
  by_cases h3 : t < 128
  · exact step _ check8_3 (by omega)
  by_cases h4 : t < 160
  · exact step _ check8_4 (by omega)
  by_cases h5 : t < 192
  · exact step _ check8_5 (by omega)
  by_cases h6 : t < 224
  · exact step _ check8_6 (by omega)
  exact step _ check8_7 (by omega)

end Erdos151.Order67.Master.Price30
