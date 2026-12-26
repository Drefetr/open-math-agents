import WitnessOrder.SmallDensity

/-!
# The link at eight with limited boundary contributions

Assume every effective source has degree ten. A surviving position
with an exit must be an effective source, and has at most one exit. On all seven eight-vertex links the surviving
sets cannot avoid every chosen position with only three tens.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


open Erdos151.Order67 Erdos151.Order67.PathRank Erdos151.Order67.LowerDensity
open Erdos151.Order67.Master
open private pack reads from order67_lean.pathrank.Numbering

namespace FourTens

def exits (r : List ℕ) (z : ℕ) (i : Fin r.length) :=
  (List.finRange r.length).countP fun j =>
    (r.get i).testBit j.val && !(z.testBit j.val)

def possible (r : List ℕ) (z : ℕ) :=
  (List.finRange r.length).all fun i =>
    !(z.testBit i.val) || decide (exits r z i ≤ 1)

def required (r : List ℕ) (z : ℕ) (i : Fin r.length) :=
  z.testBit i.val && decide (0 < exits r z i)

def fits (r : List ℕ) (z t : ℕ) :=
  (List.finRange r.length).all fun i =>
    !(required r z i) || t.testBit i.val

def avoid (r : List ℕ) (t : ℕ) :=
  let zs := (List.range (2^r.length)).filter fun z => z != 0 && possible r z
  (List.finRange r.length).all fun i =>
    zs.any fun z => !(z.testBit i.val) && fits r z t

def check (c : Small.Case) :=
  let r := c.rows
  r.length != 8 || (List.range (2^r.length)).all fun t =>
    decide (4 ≤ bits r.length t) || !avoid r t

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem checked : Small.cases89.all check = true := by decide +kernel

end FourTens

private theorem pack_bound {k} (l : List (Fin k)) : pack l < 2^k := by
  induction l with
  | nil => exact Nat.two_pow_pos _
  | cons i l ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

theorem four_sources {R : SimpleGraph (Fin 67)} {a : Fin 67}
    (k : R.CliqueFree 4) (m : Minimal R) (da : R.degree a = 8)
    (top : ∀ i ∈ sources R (R.neighborFinset a), R.degree i ≤ 10)
    (surv : Survives R (R.neighborFinset a)) :
    4 ≤ (sources R (R.neighborFinset a)).card := by
  let O := toOrderGraph R
  have f := order_free k
  have l := minimal_iff_orderMinimal.mp m
  have d : Reduction.degree O a = 8 := (degree_transport R a).trans da
  have root := R13.root_strong f l (WitnessCore.support_iff_degree_pos.mpr
    (show 0 < Reduction.degree O a by omega))
  obtain ⟨c,hc,⟨g⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 f root
    (fun _ e => l.two_triangles e) (small_census _ d.ge (by rw [d]; decide))
  let r := c.group.rows
  let base : Frame O a r := ⟨g.f,g.inj,g.adj,g.onto,g.row⟩
  let p := base.mask (fun _ => False)
  let h : Chart O a c.group p := base.chart (fun _ => False) c.group.paths c.group.masks
  have size : r.length = 8 := h.size.trans d
  let H := R.neighborFinset a
  let t := pack ((List.finRange r.length).filter fun i => decide (h.f i ∈ sources R H))
  have ten (i : Fin r.length) : t.testBit i.val = true ↔ h.f i ∈ sources R H := by
    simp [t,reads]
  have mask : bits r.length t = (sources R H).card := by
    trans Reduction.count (fun y => O.adj a y ∧ y ∈ sources R H)
    · rw [bits,List.countP_eq_length_filter,← List.length_map (f := h.f)]
      apply List.Perm.length_eq
      apply h.perm _ _ (fun _ t => t.1)
      intro i
      simp only [ten,h.adj,true_and]
    rw [orderCount_eq_gcount,gcount]
    congr 1
    ext y
    rw [Relabel.mem_set]
    exact and_iff_right_of_imp fun hy => (mem_neighborFinset _ _ _).mp (source_inside _ _ hy)
  have ok := List.all_eq_true.mp FourTens.checked _ hc
  change (r.length != 8 || _) = true at ok
  simp only [size,bne_self_eq_false,Bool.false_or] at ok
  have test := List.all_eq_true.mp ok t (List.mem_range.mpr (pack_bound _))
  change (decide (4 ≤ bits r.length t) || !FourTens.avoid r t) = true at test
  suffices yes : FourTens.avoid r t = true by
    simpa [yes,mask] using test
  apply List.all_eq_true.mpr
  intro i _
  obtain ⟨A,s,⟨y,hy⟩,miss⟩ := surv (h.f i) ((mem_neighborFinset _ _ _).mpr (h.adj i))
  let z := pack ((List.finRange r.length).filter fun i => decide (h.f i ∈ A))
  have bit (j : Fin r.length) : z.testBit j.val = true ↔ h.f j ∈ A := by
    simp [z,reads]
  have nonzero : z ≠ 0 := by
    obtain ⟨j,hj⟩ := h.onto y ((mem_neighborFinset _ _ _).mp (s.sub hy))
    have e := (bit j).mpr (hj.symm ▸ hy)
    intro empty
    simp [empty] at e
  have exits (i : Fin r.length) : FourTens.exits r z i = degIn R (H \ A) (h.f i) := by
    trans Reduction.count (fun y => O.adj a y ∧ y ∉ A ∧ O.adj (h.f i) y)
    · rw [FourTens.exits,List.countP_eq_length_filter,← List.length_map (f := h.f)]
      apply List.Perm.length_eq
      apply h.perm _ _ (fun _ t => t.1)
      intro j
      change ((c.group.rows.get i).testBit j.val && !(z.testBit j.val)) = true ↔ _
      rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,bit,h.row i j]
      simp [h.adj,and_comm]
    rw [orderCount_eq_gcount,gcount,degIn]
    congr 1
    ext y
    rw [Relabel.mem_set,mem_filter,mem_sdiff]
    simp only [H,mem_neighborFinset,and_assoc]
    rfl
  have lim (j : Fin r.length) (bj : z.testBit j.val = true) :
      FourTens.exits r z j ≤ 1 ∧ (0 < FourTens.exits r z j → t.testBit j.val = true) := by
    rw [exits,ten]
    have inc : h.f j ∈ A := (bit j).mp bj
    refine ⟨?_,fun q => s.boundary inc q⟩
    by_contra! large
    have cap := top _ (s.boundary inc (by exact lt_trans (by decide) large))
    have b := s.pay _ inc
    change 1 + degIn R (H \ A) (h.f j) ≤ R.degree (h.f j) - 8 at b
    omega
  have poss : FourTens.possible r z = true := by
    apply List.all_eq_true.mpr
    intro j _
    by_cases u : z.testBit j.val
    · simp [u,(lim j u).1]
    simp [u]
  exact List.any_eq_true.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_range.mpr (pack_bound _),
    by simp [nonzero,poss]⟩,Bool.and_eq_true_iff.mpr ⟨by rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,bit]; exact miss,
      List.all_eq_true.mpr fun j _ => by
        by_cases u : FourTens.required r z j
        · have u' := Bool.and_eq_true_iff.mp u
          simp [(lim j u'.1).2 (of_decide_eq_true u'.2)]
        simp [u]⟩⟩

theorem four_tens {R : SimpleGraph (Fin 67)} {a : Fin 67}
    (k : R.CliqueFree 4) (m : Minimal R) (da : R.degree a = 8)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (surv : Survives R (R.neighborFinset a)) :
    4 ≤ (large R (R.neighborFinset a)).card := by
  apply le_trans (four_sources k m da (fun i hi =>
    top i (neighbors_in R _ (source_inside _ _ hi))) surv)
  exact card_le_card fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩

end
end Erdos151.GeneralLower.Order27
