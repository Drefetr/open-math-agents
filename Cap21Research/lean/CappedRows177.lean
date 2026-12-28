import Balance179
import CappedFit177

/-! Aggregate a fitted bid over the four classes of initial vertices. -/
namespace Erdos151.Cap21.Capped
open Erdos151.Cap19 (Slice Bounds)
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical
noncomputable section
variable {n : ℕ}

def charge (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (b : Bid) (m : ℤ) (y : Fin n) : ℤ :=
  if y ∈ liveSet G univ then
    if y ∈ T.erase z then b.surv m (cutRow G y)
    else selected b m (cutRow G y) (decide (y ∉ T)) (extraAt G (D y) y) (into (bare G) (D y) y)
  else b.off (supportSize G) (cutRow G y)

variable {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k : ℕ} {p m : ℤ}
  {b : Bid} {l : Bounds}

private theorem chosen_sub (s : Series 21 20 16 G T z D univ k p) :
    univ \ T.erase z ⊆ liveSet G univ := by
  intro y hy
  have live := (s.chosen hy).2
  exact liveSet_subset (subset_univ (D y)) (mem_filter.mpr ⟨live.mem, live⟩)

theorem charge_bound (s : Series 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (cost fee : CutRow → ℤ)
    (off : ∀ x, ValidRow x → x.live = false → b.off (supportSize G) x ≤ l.idle)
    (stay : ∀ x, ValidRow x → x.live = true → b.surv m x + cost x ≤ l.stay)
    (early : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
      (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 3*e+2*B-26 → selected b m x true e B - fee x ≤ l.pre)
    (final : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
      (x.h:ℤ) ≤ B → B ≤ x.b → 3*e+2*B-26 ≤ m → selected b m x false e B - fee x ≤ l.last)
    (pre : ∀ x ∈ univ \ T, m ≤ peakAt 21 G D x) (last : peakAt 21 G D z ≤ m) :
    (∑ y, charge G T z D b m y) +
      (∑ y ∈ T.erase z ∩ liveSet G univ, cost (cutRow G y)) -
      (∑ y ∈ univ \ T.erase z, fee (cutRow G y)) ≤
      ((supportSize G-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last +
      ((n-supportSize G:ℕ):ℤ)*l.idle := by
  let f := fun y => charge G T z D b m y +
    (if y ∈ T.erase z ∩ liveSet G univ then cost (cutRow G y) else 0) -
    (if y ∈ univ \ T.erase z then fee (cutRow G y) else 0)
  have valid := validRow179 h4 cap
  have inactive : (∑ y ∈ univ \ liveSet G univ, f y) ≤
      ∑ _y ∈ univ \ liveSet G univ, l.idle := by
    apply sum_le_sum
    intro y hy
    have inactive := (mem_sdiff.mp hy).2
    have keep := s.outside179 hy
    simp only [f, charge, mem_inter, mem_sdiff, inactive, keep,
      and_false,not_true_eq_false,if_false,add_zero,sub_zero]
    apply off _ (valid y)
    exact Bool.eq_false_iff.mpr (mt (row_live179 G y).mp inactive)
  have surv : (∑ y ∈ T.erase z ∩ liveSet G univ, f y) ≤
      ∑ _y ∈ T.erase z ∩ liveSet G univ, l.stay := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hs,hl⟩ := mem_inter.mp hy
    simp only [f,charge,if_pos hl,if_pos hy,mem_sdiff,hs,
      not_true_eq_false,and_false,if_false,sub_zero]
    exact stay _ (valid y) ((row_live179 G y).mpr hl)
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
    exact early _ (valid y) live _ _ lo hi ext top (score ▸ pre y hy)
  have term : f z ≤ l.last := by
    have erased : z ∈ univ \ T.erase z := mem_sdiff.mpr ⟨mem_univ z,notMem_erase z T⟩
    obtain ⟨live,lo,hi,ext,top,score⟩ := label_bounds s h4 cap erased
    have gone : z ∉ T.erase z ∩ liveSet G univ := fun h => (mem_sdiff.mp erased).2 (mem_inter.mp h).1
    simp only [f,if_pos erased,if_neg gone,add_zero,charge,if_pos (chosen_sub s erased),if_neg (mem_sdiff.mp erased).2,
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
  have eq : (∑ y, f y) = (∑ y, charge G T z D b m y) +
      (∑ y ∈ T.erase z ∩ liveSet G univ, cost (cutRow G y)) -
      (∑ y ∈ univ \ T.erase z, fee (cutRow G y)) := by
    simp only [f,sum_sub_distrib,sum_add_distrib,sum_ite_mem,univ_inter]
  rw [← eq]
  linarith only [inactive,surv,prior,term,split,act,erased]

def cutSum (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (D : Fin n → Finset (Fin n)) (b : Bid) (m : ℤ) (y : Fin n) :=
  (b.cuts.map fun j => cappedRow j m (cutRow G y) (decide (y ∉ T))
    (extraAt G (D y) y) (into (bare G) (D y) y)).sum

private theorem row_balance (s : Series 21 20 16 G T z D univ k p)
    (b : Bid) (m : ℤ) (y : Fin n) :
    charge G T z D b m y =
      b.host (supportSize G) (cutRow G y) -
      (if y ∈ univ \ T.erase z then b.inactive*inactiveAt G y else 0) -
      (if y ∈ univ \ T.erase z then (b.paid:ℤ)*(16+2*extraAt G (D y) y+
        4*into (bare G) (D y) y) else 0) -
      (if y ∈ univ \ T then (b.energy:ℤ)*(2*extraAt G (D y) y) else 0) +
      (if y ∈ eligible179 G T z m then (b.reserve:ℤ) else 0) +
      (if y ∈ liveSet G univ then cutSum G T D b m y else 0) +
      (if y ∈ univ \ T.erase z then (b.crossing:ℤ)*(2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y) else 0) := by
  unfold charge
  by_cases live : y ∈ liveSet G univ
  · rw [if_pos live,host_live179 _ _ _ ((row_live179 G y).mpr live)]
    by_cases keep : y ∈ T.erase z
    · have mem := (mem_erase.mp keep).2
      have same (j : Slice) : cappedRow j m (cutRow G y) false (extraAt G (D y) y)
          (into (bare G) (D y) y) = cappedRow j m (cutRow G y) false 0 0 := by simp [cappedRow]
      have eq (j : Slice) : row21 j m (cutRow G y) false 0 0 = cappedRow j m (cutRow G y) false 0 0 := rfl
      simp only [Bid.surv,eq,eligible179,mem_filter,mem_inter,keep,live,mem_sdiff,
        mem_univ,mem,not_true_eq_false,and_false,true_and,if_false,if_true,
        cutSum,decide_false,same,sub_zero,row_h179,add_zero]
    · simp only [selected,eligible179,mem_filter,mem_inter,keep,live,mem_sdiff,
        mem_univ,not_false_eq_true,true_and,false_and,if_false,if_true,
        cutSum,decide_eq_true_eq,row_bill179,add_zero]
      rw [row_h179,row_b179]
  · have keep := s.outside179 (mem_sdiff.mpr ⟨mem_univ y,live⟩)
    have mem := (mem_erase.mp keep).2
    simp only [live,if_false,Bid.off,mem_sdiff,mem_univ,keep,mem,not_true_eq_false,
      and_false,eligible179,mem_filter,mem_inter,false_and,sub_zero,add_zero]

variable {a U : ℤ}

theorem sum_charge (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (b : Bid) (m : ℤ) :
    (∑ y, charge G T z D b m y) =
      (∑ y, b.host (supportSize G) (cutRow G y)) -
      b.inactive*U - (b.paid:ℤ)*p -
      (b.energy:ℤ)*(∑ y ∈ univ \ T, 2*extraAt G (D y) y) +
      ((eligible179 G T z m).card:ℤ)*b.reserve +
      (∑ y ∈ liveSet G univ, cutSum G T D b m y) +
      (b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) := by
  simp only [row_balance s b m,sum_add_distrib,sum_sub_distrib,sum_ite_mem,
    univ_inter,← mul_sum,L.bill,s.bill,sum_const,nsmul_eq_mul]

#print axioms charge_bound
#print axioms sum_charge
end
end Erdos151.Cap21.Capped
