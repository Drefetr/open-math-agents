import PriorityCredit175
import PriorityPeak175
import PriorityEnergy175
import PriorityFit175

/-! Aggregate a fitted bid over the four classes of initial vertices. -/
namespace Erdos151.Cap21.Priority
open Erdos151.Cap19 (Slice Bounds)
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open Reach (large remnant links supply drop cost gap width off Direction budget twenty)
open scoped Classical
noncomputable section
variable {n : ℕ}

def charge (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (b : Direction) (m : ℤ) (y : Fin n) : ℤ :=
  if y ∈ liveSet G univ then
    if y ∈ T.erase z then stay b m (cutRow G y) (into (bare G) (T.erase z) y)
    else selected b m (cutRow G y) (decide (y ∉ T)) (large G D y) (extraAt G (D y) y) (into (bare G) (D y) y)
  else off b (supportSize G) (cutRow G y)

variable {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k : ℕ} {p m : ℤ}
  {b : Direction} {l : Bounds}

private theorem chosen_sub (s : Run 21 20 16 G T z D univ k p) :
    univ \ T.erase z ⊆ liveSet G univ := by
  intro y hy
  have live := (s.chosen hy).2
  exact liveSet_subset (subset_univ (D y)) (mem_filter.mpr ⟨live.mem, live⟩)

theorem class_counts (s : Run 21 20 16 G T z D univ k p) :
    (univ \ liveSet G univ).card = n - supportSize G ∧
    (T.erase z ∩ liveSet G univ).card = supportSize G - (k+1) := by
  have root : (liveSet G univ).card = supportSize G := by rw [root_live]; rfl
  have len := s.length
  have cut := card_erase_add_one s.last.2.1.mem
  have erased : (univ \ T.erase z).card = k+1 := by
    rw [card_sdiff_of_subset (subset_univ T)] at len
    rw [card_sdiff_of_subset (subset_univ _)]
    have := card_le_card (subset_univ T)
    omega
  have stay : T.erase z ∩ liveSet G univ = liveSet G univ \ (univ \ T.erase z) := by
    ext y
    simp only [mem_inter,mem_sdiff,mem_univ,true_and,not_not,and_comm]
  rw [card_sdiff_of_subset (subset_univ (liveSet G univ)),root,card_univ,
    Fintype.card_fin,stay,card_sdiff_of_subset (chosen_sub s),erased,root]
  exact ⟨rfl,rfl⟩

theorem label_bounds (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) {y : Fin n}
    (hy : y ∈ univ \ T.erase z) :
    (cutRow G y).live = true ∧
    0 ≤ extraAt G (D y) y ∧ extraAt G (D y) y ≤ (cutRow G y).excess ∧
    ((cutRow G y).h : ℤ) ≤ into (bare G) (D y) y ∧
    into (bare G) (D y) y ≤ (cutRow G y).b ∧
    levelAt 21 G D y = 2*extraAt G (D y) y + into (bare G) (D y) y := by
  have live := chosen_sub s hy
  obtain ⟨lo,hi,ext,top,_,score⟩ := s.labels179 h4 cap hy
  rw [row_excess179 live,row_live179,row_h179,row_b179]
  exact ⟨live,lo,hi,ext,top,score⟩

theorem charge_bound (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (fit : Fits b (supportSize G) k m l)
    (pre : ∀ x ∈ univ \ T, m ≤ levelAt 21 G D x) (last : levelAt 21 G D z ≤ m) :
    (∑ y, charge G T z D b m y) +
      (∑ y ∈ T.erase z ∩ liveSet G univ, cost b (cutRow G y) (into (bare G) (T.erase z) y)) -
      (∑ y ∈ univ \ T.erase z, b.toDirection.fee (cutRow G y)) ≤
      ((supportSize G-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last +
      ((n-supportSize G:ℕ):ℤ)*l.idle := by
  let f := fun y => charge G T z D b m y +
    (if y ∈ T.erase z ∩ liveSet G univ then cost b (cutRow G y) (into (bare G) (T.erase z) y) else 0) -
    (if y ∈ univ \ T.erase z then b.toDirection.fee (cutRow G y) else 0)
  have valid := validRow179 h4 cap
  have inactive : (∑ y ∈ univ \ liveSet G univ, f y) ≤
      ∑ _y ∈ univ \ liveSet G univ, l.idle := by
    apply sum_le_sum
    intro y hy
    have inactive := (mem_sdiff.mp hy).2
    have keep := s.outside179 hy
    simp only [f, charge, mem_inter, mem_sdiff, inactive, keep,
      and_false,not_true_eq_false,if_false,add_zero,sub_zero]
    apply fit.off _ (valid y)
    exact Bool.eq_false_iff.mpr (mt (row_live179 G y).mp inactive)
  have surv : (∑ y ∈ T.erase z ∩ liveSet G univ, f y) ≤
      ∑ _y ∈ T.erase z ∩ liveSet G univ, l.stay := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hs,hl⟩ := mem_inter.mp hy
    simp only [f,charge,if_pos hl,if_pos hy,mem_sdiff,hs,
      not_true_eq_false,and_false,if_false,sub_zero]
    apply fit.stay _ (valid y) ((row_live179 G y).mpr hl)
    · rw [row_h179,root_live]
      exact into_mono _ s.inactiveRemain _
    · rw [row_b179]
      exact into_mono _ (subset_univ _) _
  have prior : (∑ y ∈ univ \ T, f y) ≤ ∑ _y ∈ univ \ T, l.pre := by
    apply sum_le_sum
    intro y hy
    have he := (mem_sdiff.mp hy).2
    have erased : y ∈ univ \ T.erase z :=
      mem_sdiff.mpr ⟨mem_univ y, fun mem => he (mem_erase.mp mem).2⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := label_bounds s h4 cap erased
    have gone : y ∉ T.erase z ∩ liveSet G univ := fun h => (mem_sdiff.mp erased).2 (mem_inter.mp h).1
    simp only [f,if_pos erased,if_neg gone,add_zero,charge,if_pos (chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
      decide_eq_true he]
    exact fit.pre _ (valid y) live _ _ lo hi ext top (score ▸ pre y hy) _
  have term : f z ≤ l.last := by
    have erased : z ∈ univ \ T.erase z := mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := label_bounds s h4 cap erased
    have gone : z ∉ T.erase z ∩ liveSet G univ := fun h => (mem_sdiff.mp erased).2 (mem_inter.mp h).1
    simp only [f,if_pos erased,if_neg gone,add_zero,charge,if_pos (chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
      s.last.2.1.mem,not_true_eq_false,decide_false]
    have eq : selected b m (cutRow G z) false (large G D z) (extraAt G (D z) z) (into (bare G) (D z) z) =
        selected b m (cutRow G z) false false (extraAt G (D z) z) (into (bare G) (D z) z) := by simp [selected,slice]
    rw [eq]
    exact fit.last _ (valid z) live _ _ lo hi ext top (score ▸ last)
  have split := sum_sdiff (f := f) (subset_univ (liveSet G univ))
  have act := sum_sdiff (f := f) (chosen_sub s)
  have erased := add_sum_erase (univ \ T.erase z) f
    (mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩)
  rw [show liveSet G univ \ (univ \ T.erase z) = T.erase z ∩ liveSet G univ by
    ext y; simp only [mem_inter,mem_sdiff,mem_univ,true_and,not_not,and_comm]] at act
  rw [show (univ \ T.erase z).erase z = univ \ T by
    ext y; by_cases h : y = z <;> simp [h,s.last.2.1.mem]] at erased
  obtain ⟨io,st⟩ := class_counts s
  simp only [sum_const,nsmul_eq_mul,io,st,s.length] at inactive surv prior
  have eq : (∑ y, f y) = (∑ y, charge G T z D b m y) +
      (∑ y ∈ T.erase z ∩ liveSet G univ, cost b (cutRow G y) (into (bare G) (T.erase z) y)) -
      (∑ y ∈ univ \ T.erase z, b.toDirection.fee (cutRow G y)) := by
    simp only [f,sum_sub_distrib,sum_add_distrib,sum_ite_mem,univ_inter]
  rw [← eq]
  linarith only [inactive,surv,prior,term,split,act,erased]


#print axioms charge_bound
end
end Erdos151.Cap21.Priority
