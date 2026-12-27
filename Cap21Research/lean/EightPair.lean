import TenIncidence

/-! Reuse the seven eight-position links and the omission test from
    FourMasks. Mark every ten and allow all unmarked positions the
    more permissive degree-nine budget. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.Order27
open Erdos151.Order67 Erdos151.Order67.PathRank Erdos151.Order67.LowerDensity
open Erdos151.Order67.Master
open private pack reads from order67_lean.pathrank.Numbering
open scoped Classical
noncomputable section

def hasPair (r : List ℕ) (t : ℕ) : Bool :=
  (List.finRange r.length).any fun i => t.testBit i.val &&
    (List.finRange r.length).any fun j => t.testBit j.val && (r.get i).testBit j.val

def candidates (c : Small.Case) :=
  let r := c.rows
  if r.length = 8 then
    (List.range (2^r.length)).filter fun t => decide (4 ≤ bits r.length t) && !hasPair r t
  else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem independent_masks :
    (Small.cases89.filter fun c => c.rows.length == 8).length = 7 ∧
    (Small.cases89.map fun c => (candidates c).length).sum = 10 ∧
    (Small.cases89.all fun c => (candidates c).all fun t => !FourTens.avoid c.rows t) = true :=
  by decide +kernel

private theorem pack_bound {k} (l : List (Fin k)) : pack l < 2^k := by
  induction l with
  | nil => exact Nat.two_pow_pos _
  | cons i l ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

/-- The labelling and stable-set transport follow FourTens.four_sources.
    Here the mask records all ten-neighbours, retaining their adjacencies. -/
theorem eight_pair {R : SimpleGraph (Fin 67)} {a : Fin 67}
    (k : R.CliqueFree 4) (m : Minimal R) (da : R.degree a = 8)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (thin : Thin R) :
    ∃ i ∈ allTens R, ∃ j ∈ allTens R, R.Adj i j := by
  have ok := responds67 k m (fun i hi => (top i hi).trans (by decide)) a
  have surv := eight_survives k m thin da ok
  have many := four_tens k m da top surv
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
  let t := pack ((List.finRange r.length).filter fun i => decide (h.f i ∈ large R H))
  have ten (i : Fin r.length) : t.testBit i.val = true ↔ h.f i ∈ large R H := by
    simp [t,reads]
  have mask : bits r.length t = (large R H).card := by
    trans Reduction.count (fun y => O.adj a y ∧ y ∈ large R H)
    · rw [bits,List.countP_eq_length_filter,← List.length_map (f := h.f)]
      apply List.Perm.length_eq
      apply h.perm _ _ (fun _ t => t.1)
      intro i
      simp only [ten,h.adj,true_and]
    rw [orderCount_eq_gcount,gcount]
    congr 1
    ext y
    rw [Relabel.mem_set]
    exact and_iff_right_of_imp fun hy => (mem_neighborFinset _ _ _).mp ((mem_filter.mp hy).1)
  have ge : 4 ≤ bits r.length t := mask.symm ▸ many
  suffices yes : FourTens.avoid r t = true by
    have pair : hasPair r t = true := by
      by_contra no
      have cand : t ∈ candidates c := by
        unfold candidates
        change t ∈ if r.length = 8 then _ else _
        rw [if_pos size]
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (pack_bound _),
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true ge,(Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr no)⟩⟩
      have test := List.all_eq_true.mp (List.all_eq_true.mp independent_masks.2.2 _ hc) _ cand
      exact Bool.noConfusion (yes.symm.trans ((Bool.not_eq_true' _).mp test))
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp pair
    obtain ⟨it,rows⟩ := Bool.and_eq_true_iff.mp hi
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp rows
    obtain ⟨jt,edge⟩ := Bool.and_eq_true_iff.mp hj
    have mem (v : Fin r.length) (tens : t.testBit v.val = true) : h.f v ∈ allTens R := by
      obtain ⟨nh,lo⟩ := mem_filter.mp ((ten v).mp tens)
      have on := neighbors_in R a nh
      exact mem_filter.mpr ⟨on,le_antisymm (top _ on) lo⟩
    exact ⟨_,mem i it,_,mem j jt,(h.row i j).mp edge⟩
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
    refine ⟨?_,fun q => mem_filter.mpr ⟨s.sub inc,(mem_filter.mp (s.boundary inc q)).2.1⟩⟩
    by_contra! large
    have cap := top _ (neighbors_in R a (s.sub inc))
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

#print axioms independent_masks
#print axioms eight_pair
end
end Erdos151.Adaptive.Intrinsic
