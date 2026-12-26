import WitnessOrder.WeightedMasks
import WitnessOrder.SecondSurvivor

/-!
# Light vertices and the degree-nine exception

Price an effective ten at seven and an eleven at nine. A receipt
below 24 forces three sources and a selection missing one of them
that leaves at least seven positions. Five of those positions have
degree nine. They contribute separately to the total density bound.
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

private theorem pack_limit {k} (l : List (Fin k)) : pack l < 2^k := by
  induction l with
  | nil => exact Nat.two_pow_pos _
  | cons i l ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

def sharpFee (Q : SimpleGraph (Fin n)) (x : Fin n) : ℕ := if Q.degree x = 10 then 7 else 9

def nines (Q : SimpleGraph (Fin n)) := (sites Q).filter fun i => Q.degree i = 9

theorem five_nines (s : Stable Q (Q.neighborFinset x) A) (big : 7 ≤ A.card)
    (few : (sources Q (Q.neighborFinset x)).card ≤ 3)
    (inS : v ∈ sources Q (Q.neighborFinset x)) (miss : v ∉ A) : 5 ≤ (nines Q).card := by
  let S := sources Q (Q.neighborFinset x)
  have sub : A ⊆ S.erase v ∪ nines Q := by
    intro y hy
    by_cases high : 10 ≤ Q.degree y
    · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => miss (eq ▸ hy),s.supports hy high⟩)
    have := (mem_filter.mp (s.heavy_sub hy)).2
    exact mem_union_right _ (mem_filter.mpr ⟨neighbors_in Q x (s.sub hy),by omega⟩)
  have up := (card_le_card sub).trans (card_union_le _ _)
  have gone := card_erase_add_one inS
  unfold S at up
  omega

theorem sharp_eight_charge (k : R.CliqueFree 4) (m : Minimal R) (da : R.degree a = 8)
    (top : ∀ i ∈ sites R, R.degree i ≤ 11) (small : R.edgeFinset.card ≤ 107)
    (out : Outcomes R (R.neighborFinset a)) (surv : Survives R (R.neighborFinset a)) :
    (if 5 ≤ (nines R).card then 23 else 24) ≤
      ∑ y ∈ sources R (R.neighborFinset a), sharpFee R y := by
  let H := R.neighborFinset a
  let S := sources R H
  let M := S.filter fun i => 11 ≤ R.degree i
  have cost : (∑ y ∈ S, sharpFee R y) = 7*S.card + 2*M.card := by
    have term (y) (hy : y ∈ S) : sharpFee R y = 7 + if 11 ≤ R.degree y then 2 else 0 := by
      have h := (mem_filter.mp hy).2.1
      unfold sharpFee
      split_ifs <;> omega
    rw [sum_congr rfl term,sum_add_distrib,← sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_comm _ 7,mul_comm _ 2]
  by_contra! low
  change (∑ y ∈ S, sharpFee R y) < (if 5 ≤ (nines R).card then 23 else 24) at low
  have few : (∑ y ∈ S, sharpFee R y) < 24 := by split at low <;> omega
  have num : S.card ≤ 3 := by omega
  have ne : M.Nonempty := by
    by_contra empty
    have four : 4 ≤ S.card := four_sources k m da (fun i hi =>
      le_of_not_gt fun high => empty ⟨i,mem_filter.mpr ⟨hi,high⟩⟩) surv
    omega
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
  obtain ⟨special,choice⟩ : ∃ f : Fin r.length,
      ∀ i ∈ M, S.card ≤ 2 ∨ i = h.f f := by
    obtain ⟨y,hy⟩ := ne
    have sub : M ⊆ H := (filter_subset _ _).trans (source_inside R H)
    obtain ⟨j,hj⟩ := h.onto y ((mem_neighborFinset _ _ _).mp (sub hy))
    refine ⟨j,fun i hi => ?_⟩
    by_cases b : S.card ≤ 2
    · exact .inl b
    exact .inr ((card_le_one.mp (show M.card ≤ 1 by omega) _ hi _ hy).trans hj.symm)
  have ok := List.all_eq_true.mp FourTens.weighted_checked _ hc
  change (r.length != 8 || _) = true at ok
  simp only [size,bne_self_eq_false,Bool.false_or] at ok
  have test := List.all_eq_true.mp ok t (List.mem_range.mpr (pack_limit _))
  change (decide (4 ≤ bits r.length t) || (List.finRange r.length).all fun f =>
    !FourTens.loose r t f || FourTens.forced r t f) = true at test
  have nt : ¬ 4 ≤ bits r.length t := by rw [mask]; exact num.not_gt
  have part := (Bool.or_eq_true_iff.mp test).resolve_left (by simpa using nt)
  have no := List.all_eq_true.mp part special (by simp)
  have through (i : Fin r.length) :
      ∃ z ∈ FourTens.allowed r t special, z.testBit i.val ≠ true ∧
        (7 ≤ bits r.length z → h.f i ∈ S → 5 ≤ (nines R).card) := by
    obtain ⟨A,s,wide,miss⟩ := two_survive k m da small out surv
      (h.f i) ((mem_neighborFinset _ _ _).mpr (h.adj i))
    let z := pack ((List.finRange r.length).filter fun i => decide (h.f i ∈ A))
    have bit (j : Fin r.length) : z.testBit j.val = true ↔ h.f j ∈ A := by
      simp [z,reads]
    have zsize : bits r.length z = A.card := by
      trans Reduction.count (fun y => y ∈ A)
      · rw [bits,List.countP_eq_length_filter,← List.length_map (f := h.f)]
        apply List.Perm.length_eq
        apply h.perm _ _ (fun _ hy => (mem_neighborFinset _ _ _).mp (s.sub hy))
        intro j
        exact bit j
      rw [orderCount_eq_gcount,gcount]
      congr 1
      ext y
      rw [Relabel.mem_set]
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
    have fit : FourTens.fits r z t = true := by
      apply List.all_eq_true.mpr
      intro j _
      by_cases b : FourTens.required r z j
      · have qb := Bool.and_eq_true_iff.mp b
        have y := (bit j).mp qb.1
        have e := of_decide_eq_true qb.2
        rw [exits] at e
        simp [b,(ten j).mpr (s.boundary y e)]
      simp [b]
    have flex : FourTens.flexible r z special (decide (bits r.length t ≤ 2)) = true := by
      apply List.all_eq_true.mpr
      intro j _
      by_cases bitSet : z.testBit j.val
      · have present := (bit j).mp bitSet
        have bound := s.pay _ present
        have high := top _ (neighbors_in R _ (s.sub present))
        change 1 + degIn R (H \ A) (h.f j) ≤ R.degree (h.f j) - 8 at bound
        have ok : 1 < FourTens.exits r z j → S.card ≤ 2 ∨ j = special := by
          intro e
          rw [exits] at e
          have ys : h.f j ∈ S := s.boundary present (Nat.zero_lt_of_lt e)
          exact (choice _ (mem_filter.mpr ⟨ys,by omega⟩)).imp_right (fun eq => h.inj eq)
        simp only [bitSet,Bool.not_true,Bool.false_or,decide_eq_true_eq,Bool.or_eq_true,
          beq_iff_eq,mask]
        change FourTens.exits r z j ≤ if S.card ≤ 2 ∨ j = special then 2 else 1
        split
        · rw [exits]
          omega
        next no => exact le_of_not_gt fun e => no (ok e)
      simp [bitSet]
    refine ⟨z,List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_range.mpr (pack_limit _),by simp [zsize,wide,fit]⟩,flex⟩,?_,?_⟩
    · exact fun e => miss ((bit i).mp e)
    intro many src
    rw [zsize] at many
    exact five_nines s many num src miss
  have can : FourTens.loose r t special = true := by
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨z,mem,away,_⟩ := through i
    exact List.any_eq_true.mpr ⟨z,mem,by simpa using away⟩
  have force : FourTens.forced r t special = true := by simpa [can] using no
  obtain ⟨count,witness⟩ := Bool.and_eq_true_iff.mp force
  have three := of_decide_eq_true count
  rw [mask] at three
  change 3 ≤ S.card at three
  obtain ⟨i,_,src⟩ := List.any_eq_true.mp witness
  obtain ⟨yes,all⟩ := Bool.and_eq_true_iff.mp src
  obtain ⟨z,mem,away,more⟩ := through i
  have enough := of_decide_eq_true ((Bool.or_eq_true_iff.mp
    (List.all_eq_true.mp all z mem)).resolve_left away)
  have nine := more enough ((ten i).mp yes)
  rw [if_pos nine] at low
  have high := card_pos.mpr ne
  omega

end
end Erdos151.GeneralLower.Order27
