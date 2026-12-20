import order67_lean.pathrank.Endpoints

/-! The induced link on any six, seven or eight of a light vertex's
neighbours has at most eight, ten or twelve edges, respectively. Check
every subset of the seven distinct degree-eight matrices. -/

namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

namespace LightLinks

private def matrices : List (List Nat) := [
  [40, 96, 192, 81, 136, 131, 14, 52],
  [40, 112, 192, 17, 138, 131, 6, 52],
  [40, 112, 192, 81, 138, 131, 14, 52],
  [44, 112, 193, 81, 138, 131, 14, 52],
  [216, 160, 96, 33, 33, 30, 5, 3],
  [216, 160, 224, 33, 33, 30, 5, 7],
  [216, 224, 224, 33, 33, 30, 7, 7]]

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem covered :
    book.all (fun g => decide (g.rows.length = 8 → g.rows ∈ matrices)) = true := by
  decide +kernel

private def selected (rows : List Nat) (a : Nat) :=
  (List.finRange rows.length).filter fun i => a.testBit i.val

private def pairsOn (rows : List Nat) (a : Nat) :=
  ((selected rows a).map fun i => bits rows.length (rows.get i &&& a)).sum

private def test (rows : List Nat) : Bool :=
  (List.range 256).all fun a =>
    decide (6 ≤ bits rows.length a → pairsOn rows a + 8 ≤ 4 * bits rows.length a)

private theorem checked : matrices.all test = true := by
  simp only [matrices, List.all_cons, Bool.and_eq_true, List.all_nil]
  repeat' first | apply And.intro | decide +kernel

private def pack {n : Nat} (L : List (Fin n)) :=
  L.foldr (fun i a => (2^i.val : Nat) ||| a) 0

private theorem reads {n : Nat} (L : List (Fin n)) (i : Fin n) :
    (pack L).testBit i.val = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pack]
  | cons j js ih =>
    change ((2^j.val : Nat) ||| pack js).testBit i.val = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons]
    simp [Fin.ext_iff,eq_comm]

private theorem represent {n : Nat} (sz : n = 8) (f : Fin n → Prop) :
    ∃ a ∈ List.range 256, ∀ i : Fin n, a.testBit i.val = true ↔ f i := by
  let L := (List.finRange n).filter fun i => decide (f i)
  refine ⟨pack L % (2^8),List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  intro i
  have lt : i.val < 8 := sz ▸ i.isLt
  rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,reads]
  simp [L]

private theorem perm_sum {s t : List Nat} (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons x _ h => rw [List.sum_cons,List.sum_cons,h]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

variable {Q : Host} {v : V} {g : Group} {m a : Nat} {S : Set67}

private theorem transport (c : Chart Q v g m) (sub : ∀ i, S i → Q.adj v i)
    (ok : ∀ i : Fin g.rows.length, a.testBit i.val = true ↔ S (c.f i)) :
    bits g.rows.length a = count S ∧ (pairsOn g.rows a : Int) = twice (cut Q S) := by
  have perm := c.perm S _ sub ok
  refine ⟨?_,?_⟩
  · unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
    exact perm.length_eq
  have row (i : Fin g.rows.length) (hi : i ∈ selected g.rows a) :
      bits g.rows.length (g.rows.get i &&& a) = degree (cut Q S) (c.f i) := by
    have mem : S (c.f i) := (ok i).mp (List.mem_filter.mp hi).2
    unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
    apply List.Perm.length_eq
    apply c.perm ((cut Q S).adj (c.f i)) _ (fun j h => sub j h.2.2)
    intro j
    change _ ↔ Q.adj (c.f i) (c.f j) ∧ S (c.f i) ∧ S (c.f j)
    simp only [Nat.testBit_and,Bool.and_eq_true,c.row,ok,mem,true_and]
  have t := perm_sum (perm.map (degree (cut Q S)))
  rw [List.map_map] at t
  suffices eq : pairsOn g.rows a = pairs (cut Q S).adj by
    unfold twice
    rw [eq]
  unfold pairsOn
  rw [List.map_congr_left row]
  refine t.trans ?_
  unfold pairs degree
  induction List.finRange 67 with
  | nil => rfl
  | cons i is ih =>
    by_cases h : S i
    · simp [h,ih]
    · have nil : count ((cut Q S).adj i) = 0 := count_empty fun _ e => h e.2.1
      simp [h,ih,nil]

theorem bound (cov : CatalogueCover Q) (d : degree Q v = 8)
    (S : Set67) (sub : ∀ i, S i → Q.adj v i) (lo : 6 ≤ count S) :
    twice (cut Q S) ≤ 4 * (count S : Int) - 8 := by
  have sv : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨g,hg,m,_,c,_⟩ := cov v sv (by omega)
  have sz := c.size.trans d
  have mat := of_decide_eq_true (List.all_eq_true.mp covered _ hg) sz
  obtain ⟨a,ha,ok⟩ := represent sz (fun i => S (c.f i))
  obtain ⟨card,price⟩ := transport c sub ok
  have valid := List.all_eq_true.mp checked _ mat
  have := of_decide_eq_true (List.all_eq_true.mp valid _ ha) (by omega)
  omega

end LightLinks

theorem lightLink {Q : Host} {v : V} (cov : CatalogueCover Q) (d : degree Q v = 8)
    (S : Set67) (sub : ∀ i, S i → Q.adj v i) (lo : 6 ≤ count S) :
    twice (cut Q S) ≤ 4 * (count S : Int) - 8 :=
  LightLinks.bound cov d S sub lo

#print axioms lightLink

end Erdos151.Order67.PathRank
