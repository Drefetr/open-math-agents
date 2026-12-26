import HostPrice21
import Peak179
import Suffix179

/-! Aggregate a fitted bid over the four classes of initial vertices. -/
namespace Erdos151.Cap21
open Erdos151.Cap19 (Slice Bounds)
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical
noncomputable section

def groupPrice (G : SimpleGraph (Fin 179)) (T : Finset (Fin 179)) (z : Fin 179)
    (D : Fin 179 → Finset (Fin 179)) (b : Bid) (m : ℤ) (y : Fin 179) : ℤ :=
  if y ∈ liveSet G univ then
    if y ∈ T.erase z then b.surv m (cutRow G y)
    else b.selected m (cutRow G y) (decide (y ∉ T)) (extraAt G (D y) y) (into (bare G) (D y) y)
  else b.off (supportSize G) (cutRow G y)

variable {G : SimpleGraph (Fin 179)} {T : Finset (Fin 179)}
  {z : Fin 179} {D : Fin 179 → Finset (Fin 179)} {k : ℕ} {p m : ℤ}
  {b : Bid} {l : Bounds}

private theorem chosen_sub (s : Series 21 20 16 G T z D univ k p) :
    univ \ T.erase z ⊆ liveSet G univ := by
  intro y hy
  have live := (s.chosen hy).2
  exact liveSet_subset (subset_univ (D y)) (mem_filter.mpr ⟨live.mem, live⟩)

private theorem class_counts (s : Series 21 20 16 G T z D univ k p) :
    (univ \ liveSet G univ).card = 179 - supportSize G ∧
    (T.erase z ∩ liveSet G univ).card = supportSize G - (k+1) := by
  have root : (liveSet G univ).card = supportSize G := by rw [root_live]; rfl
  have len := length179 s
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

private theorem label_bounds (s : Series 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) {y : Fin 179}
    (hy : y ∈ univ \ T.erase z) :
    (cutRow G y).live = true ∧
    0 ≤ extraAt G (D y) y ∧ extraAt G (D y) y ≤ (cutRow G y).excess ∧
    ((cutRow G y).h : ℤ) ≤ into (bare G) (D y) y ∧
    into (bare G) (D y) y ≤ (cutRow G y).b ∧
    peakAt 21 G D y = 3*extraAt G (D y) y + 2*into (bare G) (D y) y - 26 := by
  have live := chosen_sub s hy
  obtain ⟨lo,hi,ext,top,_,score⟩ := s.labels179 h4 cap hy
  rw [row_excess179 live,row_live179,row_h179,row_b179]
  exact ⟨live,lo,hi,ext,top,score⟩

theorem group_bound179 (s : Series 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (fit : b.fits (supportSize G) k m l)
    (pre : ∀ x ∈ univ \ T, m ≤ peakAt 21 G D x) (last : peakAt 21 G D z ≤ m) :
    (∑ y, groupPrice G T z D b m y) ≤
      ((supportSize G-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last +
      ((179-supportSize G:ℕ):ℤ)*l.idle := by
  let f := groupPrice G T z D b m
  obtain ⟨off, stay, early, final, _⟩ := fit
  have valid := validRow179 h4 cap
  have inactive : (∑ y ∈ univ \ liveSet G univ, f y) ≤
      ∑ _y ∈ univ \ liveSet G univ, l.idle := by
    apply sum_le_sum
    intro y hy
    have inactive := (mem_sdiff.mp hy).2
    simp only [f, groupPrice, if_neg inactive]
    apply off _ (valid y)
    exact Bool.eq_false_iff.mpr (mt (row_live179 G y).mp inactive)
  have surv : (∑ y ∈ T.erase z ∩ liveSet G univ, f y) ≤
      ∑ _y ∈ T.erase z ∩ liveSet G univ, l.stay := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hs,hl⟩ := mem_inter.mp hy
    simp only [f,groupPrice,if_pos hl,if_pos hs]
    exact stay _ (valid y) ((row_live179 G y).mpr hl)
  have prior : (∑ y ∈ univ \ T, f y) ≤ ∑ _y ∈ univ \ T, l.pre := by
    apply sum_le_sum
    intro y hy
    have he := (mem_sdiff.mp hy).2
    have erased : y ∈ univ \ T.erase z :=
      mem_sdiff.mpr ⟨mem_univ y, fun mem => he (mem_erase.mp mem).2⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := label_bounds s h4 cap erased
    simp only [f,groupPrice,if_pos (chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
      decide_eq_true he]
    exact early _ (valid y) live _ _ lo hi ext top (score ▸ pre y hy)
  have term : f z ≤ l.last := by
    have erased : z ∈ univ \ T.erase z := mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := label_bounds s h4 cap erased
    simp only [f,groupPrice,if_pos (chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
      s.last.2.1.mem,not_true_eq_false,decide_false]
    exact final _ (valid z) live _ _ lo hi ext top (score ▸ last)
  have split := sum_sdiff (f := f) (subset_univ (liveSet G univ))
  have act := sum_sdiff (f := f) (chosen_sub s)
  have erased := add_sum_erase (univ \ T.erase z) f
    (mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩)
  rw [show liveSet G univ \ (univ \ T.erase z) = T.erase z ∩ liveSet G univ by
    ext y; simp only [mem_inter,mem_sdiff,mem_univ,true_and,not_not,and_comm]] at act
  rw [show (univ \ T.erase z).erase z = univ \ T by
    ext y; by_cases h : y = z <;> simp [h,s.last.2.1.mem]] at erased
  obtain ⟨io,st⟩ := class_counts s
  simp only [sum_const,nsmul_eq_mul,io,st,length179 s] at inactive surv prior
  change (∑ y, f y) ≤ _
  linarith only [inactive,surv,prior,term,split,act,erased]

#print axioms group_bound179
end
end Erdos151.Cap21
