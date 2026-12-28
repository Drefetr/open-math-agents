import PriorityCredit175
import PriorityRows175
import PriorityCuts175
import PairCredit178

/-! Count the selected twenty inside the terminal live set. A bare
edge to an erased vertex is credited at the deletion and debited from
the surviving endpoint at the same signed rate. -/
namespace Erdos151.Cap21.Priority
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Reach (large remnant links supply drop cost gap width off Direction budget twenty)
open scoped Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {T A : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k : ℕ} {m p a U : ℤ}

def cutSum (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (b : Bid) (m : ℤ) (y : Fin n) :=
  (b.cuts.map fun j => slice j m (cutRow G y) (decide (y ∉ T)) (large G D y)
    (extraAt G (D y) y) (remnant G T z D y)).sum

def flag (G : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n)) (y : Fin n) : ℕ :=
  if large G D y then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem row_balance (s : Run 21 20 16 G T z D univ k p)
    (sub : A ⊆ T.erase z ∩ liveSet G univ)
    (low : ∀ y ∈ A, into (bare G) (T.erase z) y ≤ m) (d : Direction) (y : Fin n) :
    d.b.host (supportSize G) (cutRow G y) + (d.rate:ℤ)*supply (cutRow G y) -
      (if y ∈ univ \ T.erase z then d.b.inactive*inactiveAt G y else 0) -
      (if y ∈ univ \ T.erase z then (d.b.paid:ℤ)*(16+2*extraAt G (D y) y+
        4*into (bare G) (D y) y) else 0) -
      (if y ∈ univ \ T then (d.b.energy:ℤ)*(2*extraAt G (D y) y) else 0) +
      (if y ∈ A then (d.b.reserve:ℤ) + d.rate*(links (cutRow G y):ℤ) else 0) +
      (if y ∈ liveSet G univ then cutSum G T z D d.b m y else 0) +
      (if y ∈ univ \ T.erase z then d.cross*(2*into (bare G) (D y) y -
        (cutRow G y).b - (cutRow G y).h) else 0) -
      (if y ∈ T.erase z ∩ liveSet G univ then d.cross*into (bare G) (univ \ T.erase z) y else 0) +
      (if y = z then (d.rate:ℤ)*links (cutRow G y) else 0) -
      (if y ∈ univ \ T then (d.counter:ℤ)*flag G D y else 0) ≤ charge G T z D d m y := by
  unfold charge
  by_cases live : y ∈ liveSet G univ
  · rw [if_pos live,host_live179 _ _ _ ((row_live179 G y).mpr live)]
    by_cases keep : y ∈ T.erase z
    · have mem := (mem_erase.mp keep).2
      have ne := (mem_erase.mp keep).1
      have same (j : Erdos151.Cap19.Slice) :
          slice j m (cutRow G y) false (large G D y) (extraAt G (D y) y) (into (bare G) (T.erase z) y) =
          slice j m (cutRow G y) false false 0 (into (bare G) (T.erase z) y) := by simp [slice]
      have bill : into (bare G) (univ \ T.erase z) y =
          (cutRow G y).b - into (bare G) (T.erase z) y := by
        rw [row_b179]
        exact eq_sub_of_add_eq (sum_sdiff (subset_univ _))
      simp only [stay,mem_inter,keep,live,mem_sdiff,mem_univ,mem,ne,bill,not_true_eq_false,
        and_false,true_and,if_false,if_true,cutSum,remnant,decide_false,same,sub_zero,add_zero]
      by_cases inA : y ∈ A
      · rw [if_pos inA,if_pos (low y inA)]
        omega
      · rw [if_neg inA]
        have pos : 0 ≤ (d.rate:ℤ)*links (cutRow G y) := by positivity
        split <;> omega
    · have no : y ∉ A := fun h => keep (mem_inter.mp (sub h)).1
      have eq : y ∈ T ↔ y = z :=
        ⟨fun hy => by by_contra h; exact keep (mem_erase.mpr ⟨h,hy⟩),fun h => h.symm ▸ s.last.2.1.mem⟩
      simp only [selected,mem_inter,keep,live,mem_sdiff,no,
        mem_univ,not_false_eq_true,true_and,false_and,if_false,if_true,
        cutSum,remnant,decide_eq_true_eq,row_bill179,add_zero,eq,flag]
      by_cases hy : y = z <;> by_cases big : large G D y <;>
        simp only [hy,big,not_true_eq_false,not_false_eq_true,decide_false,decide_true,
          Bool.false_eq_true,if_true,if_false,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero] <;> ring_nf <;> omega
  · have keep := s.outside179 (mem_sdiff.mpr ⟨mem_univ y,live⟩)
    have mem := (mem_erase.mp keep).2
    have no : y ∉ A := fun h => live (mem_inter.mp (sub h)).2
    simp only [off,live,no,if_false,Bid.off,mem_sdiff,mem_univ,keep,mem,(mem_erase.mp keep).1,
      not_true_eq_false,and_false,mem_inter,sub_zero,add_zero,le_refl]

theorem sum_charge (s : Run 21 20 16 G T z D univ k p)
    (L : Record 21 20 16 G (T.erase z) k p a U)
    (sub : A ⊆ T.erase z ∩ liveSet G univ)
    (low : ∀ y ∈ A, into (bare G) (T.erase z) y ≤ m) (d : Direction) :
    (∑ y, d.b.host (supportSize G) (cutRow G y)) +
      (d.rate:ℤ)*(∑ y, (supply (cutRow G y):ℤ)) - d.b.inactive*U - (d.b.paid:ℤ)*p -
      (d.b.energy:ℤ)*(∑ y ∈ univ \ T, 2*extraAt G (D y) y) +
      (A.card:ℤ)*d.b.reserve + (d.rate:ℤ)*(∑ y ∈ A, (links (cutRow G y):ℤ)) +
      (∑ y ∈ liveSet G univ, cutSum G T z D d.b m y) + (d.rate:ℤ)*links (cutRow G z) -
      (d.counter:ℤ)*(∑ y ∈ univ \ T, (flag G D y:ℤ)) ≤ ∑ y, charge G T z D d m y := by
  have agg := sum_le_sum (s:=univ) (fun y _ => row_balance s sub low d y)
  have cross := s.bareCrossing
  rw [← root_live] at cross
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_mem,univ_inter,← mul_sum,L.bill,
    s.bill,sum_const,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true,cross] at agg
  rw [← mul_sum]
  linarith only [agg]

#print axioms sum_charge
end
end Erdos151.Cap21.Priority
