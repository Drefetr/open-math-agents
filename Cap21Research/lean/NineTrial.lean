import NinePrices
import SurvivorBound

/-! Realise each choice of survivors directly on the attached rows.
    The excess payment uses the initial marked degree in the support. -/
namespace Erdos151.PriceCheck.Paired.Live.Nine
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

noncomputable section
variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}

/-- The same graph-to-row argument works for any selector of nonlive
    survivors. Keeping the count allows a fixed charge per chosen row. -/
abbrev Selector := CutRow → ℤ → Label → Bool

def selectedSize (pick : Selector) (x : CutRow) (d : ℤ) (l : Label) : ℤ :=
  if pick x d l then 1 else 0

def selectedLoss (pick : Selector) (x : CutRow) (d : ℤ) (l : Label) :=
  if pick x d l then (x.q:ℤ) - marked x d l.loss else 0

def selectedExcess (pick : Selector) (x : CutRow) (d : ℤ) (l : Label) :=
  if pick x d l then (x.q:ℤ) - 8 else 0

def selectedBoundary (pick : Selector) (x : CutRow) (d : ℤ) (l : Label) :=
  if pick x d l then 0 else marked x d l.loss + l.link - 8*l.onSet - l.extra

theorem selected_rows (pick : Selector)
    (offSet : ∀ x d l, pick x d l = true → l.onSet = 0)
    (s : Series M.C M.q M.beta G T z D univ k p)
    {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let S := T.erase z ∩ activeSet G
    let l y := label G T z y
    let R := univ \ T.erase z
    let U := S.filter fun y => pick (cutRow G y) (degrees v y) (l y)
    Survivors G T z U ∧
      (∑ y ∈ S, selectedSize pick (cutRow G y) (degrees v y) (l y)) = (U.card:ℤ) ∧
      (∑ y ∈ S, selectedExcess pick (cutRow G y) (degrees v y) (l y)) = initialExcess G U ∧
      (∑ y ∈ S, selectedLoss pick (cutRow G y) (degrees v y) (l y)) = cutMass (markedGraph G) U R ∧
      cutMass (markedGraph G) U (S \ U) ≤
        ∑ y ∈ S, selectedBoundary pick (cutRow G y) (degrees v y) (l y) := by
  intro v S l R U
  let H := markedGraph G
  have qrow (y) : ((cutRow G y).q:ℤ) = into H (activeSet G) y := by
    rw [into_card]
    rfl
  have u : Survivors G T z U := by
    refine ⟨filter_subset _ _,disjoint_left.mpr ?_⟩
    intro y hy live
    have off := (mem_filter.mp hy).2
    have zero := offSet _ _ _ off
    simp [l,label,live] at zero
  have real (y) (hy : y ∈ S) :
      marked (cutRow G y) (degrees v y) (l y).loss = into H S y :=
    (remaining (M:=M) s good y hy).1
  have count : (∑ y ∈ S, selectedExcess pick (cutRow G y) (degrees v y) (l y)) = initialExcess G U := by
    simp only [selectedExcess,← sum_filter,qrow]
    rfl
  have diff : activeSet G \ S = R := by
    ext i
    simp only [S,R,mem_sdiff,mem_univ,true_and,mem_inter]
    have := s.inactiveRemain (x:=i)
    simp only [mem_compl] at this
    tauto
  have loss : (∑ y ∈ S, selectedLoss pick (cutRow G y) (degrees v y) (l y)) = cutMass H U R := by
    simp only [selectedLoss,← sum_filter]
    apply sum_congr rfl
    intro y hy
    have split : into H (activeSet G \ S) y + into H S y = into H (activeSet G) y :=
      sum_sdiff inter_subset_right
    rw [diff] at split
    rw [real y (u.sub hy),qrow]
    omega
  have outside : cutMass H U (S \ U) ≤
      ∑ y ∈ S, selectedBoundary pick (cutRow G y) (degrees v y) (l y) := by
    rw [Order27.cross_comm,← sum_sdiff u.sub]
    have zero : (∑ y ∈ U, selectedBoundary pick (cutRow G y) (degrees v y) (l y)) = 0 :=
      sum_eq_zero fun y hy => if_pos (mem_filter.mp hy).2
    rw [zero,add_zero]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨ys,off⟩ := mem_sdiff.mp hy
    rw [selectedBoundary,if_neg (fun h => off (mem_filter.mpr ⟨ys,h⟩)),real y ys]
    exact Components.boundary_row s.last.2.1 u
  refine ⟨u,?_,count,loss,outside⟩
  simp only [selectedSize,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem survivor_selection (pick : Selector)
    (offSet : ∀ x d l, pick x d l = true → l.onSet = 0)
    (s : Series M.C M.q M.beta G T z D univ k p)
    {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let S := T.erase z ∩ activeSet G
    let l y := label G T z y
    let R := univ \ T.erase z
    ∃ U, Survivors G T z U ∧
      (∑ y ∈ S, selectedSize pick (cutRow G y) (degrees v y) (l y)) = (U.card:ℤ) ∧
      (∑ y ∈ S, selectedExcess pick (cutRow G y) (degrees v y) (l y)) = initialExcess G U ∧
      (∑ y ∈ S, selectedLoss pick (cutRow G y) (degrees v y) (l y)) = cutMass (markedGraph G) U R ∧
      cutMass (markedGraph G) U (S \ U) ≤
        ∑ y ∈ S, selectedBoundary pick (cutRow G y) (degrees v y) (l y) := by
  exact ⟨_,selected_rows (M:=M) pick offSet s good⟩

theorem survivor_rows (r : Test) (s : Series M.C M.q M.beta G T z D univ k p)
    {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let S := T.erase z ∩ activeSet G
    let l y := label G T z y
    let R := univ \ T.erase z
    ∃ U, Survivors G T z U ∧
      (∑ y ∈ S, excess r (cutRow G y) (degrees v y) (l y)) = initialExcess G U ∧
      (∑ y ∈ S, lost r (cutRow G y) (degrees v y) (l y)) = cutMass (markedGraph G) U R ∧
      cutMass (markedGraph G) U (S \ U) ≤
        ∑ y ∈ S, boundary r (cutRow G y) (degrees v y) (l y) := by
  have off (x d l) : chosen r x d l = true → l.onSet = 0 :=
    fun h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨U,u,_,count,loss,outside⟩ := survivor_selection (M:=M) (chosen r) off s good
  exact ⟨U,u,count,loss,outside⟩

set_option maxHeartbeats 1400000 in
theorem survivor_record (r : Test) (s : Series M.C M.q M.beta G T z D univ k p)
    (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    0 ≤ (∑ y ∈ T.erase z ∩ activeSet G,
        gain r (cutRow G y) (degrees v y) (label G T z y)) +
      ((threshold r:ℤ)+5)*t.seven.slack2 + ∑ x ∈ univ \ T.erase z, overflow r (t.e x) := by
  intro v t
  obtain ⟨U,u,count,loss,outside⟩ := survivor_rows (M:=M) r s good
  have bound := survivor_bound (M:=(threshold r:ℤ)) h4 (by unfold threshold; omega) u s
  dsimp only at bound
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have over_eq (x) : overflow r (t.e x) =
      10*max 0 (8+extraAt G (D x) x-threshold r) +
        2*(threshold r:ℤ)*max 0 (extraAt G (D x) x-11) := rfl
  have box := mul_le_mul_of_nonneg_left outside (Int.natCast_nonneg (threshold r))
  dsimp only [v] at count loss outside ⊢
  simp only [gain,sum_sub_distrib,sum_add_distrib,← mul_sum,count,loss,slack,over_eq]
  linarith only [bound,box]

#print axioms selected_rows
#print axioms survivor_selection
#print axioms survivor_rows
#print axioms survivor_record
end
end Erdos151.PriceCheck.Paired.Live.Nine
