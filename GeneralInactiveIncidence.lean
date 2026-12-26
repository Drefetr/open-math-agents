import GeneralCap15Direct
import Cap94.Offsets

/-!
# Local contact demand on the inactive side of a cut

Apply an affine lower allowance separately at each source before
summing the contributions of its neighbours. Negative demands at
other sources cannot subsidise a shortage. All incidences use the
ambient bare and marked graphs. The target set can be arbitrary.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical

namespace CutRow

theorem demand_mono (x : CutRow) (p : Offset) (cost : Nat → Nat → Nat)
    {s t : Nat} (le : s ≤ t) : x.demand p cost s ≤ x.demand p cost t := by
  unfold demand
  split <;> omega

end CutRow

noncomputable section

variable {n C : Nat} {G : SimpleGraph (Fin n)} {cost : Nat → Nat → Nat}
variable {Y : Finset (Fin n)} {v : Fin n}

def rowTo (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) : CutRow :=
  ⟨graphMarkedDegree G v, bareDegree G v, bareInto G Y v,
    degTo (markedGraph G) Y v, decide (v ∈ Y)⟩

theorem rowTo_active (G : SimpleGraph (Fin n)) (v : Fin n) :
    rowTo G (activeSet G) v = cutRow G v := by
  simp [rowTo,cutRow,mem_activeSet]

private theorem rowTo_h (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (rowTo G Y v).h = degTo (bare G) Yᶜ v := by
  have := degTo_compl (bare G) Y v
  change degTo (bare G) univ v - degTo (bare G) Y v = _
  omega

private theorem rowTo_r (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (rowTo G Y v).r = degTo (markedGraph G) Yᶜ v := by
  have := degTo_compl (markedGraph G) Y v
  rw [mark_univ] at this
  change graphMarkedDegree G v - degTo (markedGraph G) Y v = _
  omega

private theorem rowTo_d (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (rowTo G Y v).d = G.degree v := split G v

private theorem partition_sum (G : SimpleGraph (Fin n)) (v : Fin n) (f : Fin n → Int) :
    ∑ y ∈ univ.filter (G.Adj v), f y =
      (∑ y ∈ univ.filter ((bare G).Adj v), f y) +
      ∑ y ∈ univ.filter ((markedGraph G).Adj v), f y := by
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases b : (bare G).Adj v y
  · have off : ¬ (markedGraph G).Adj v y := fun e => b.2 e.2
    simp [b,b.1,off]
  have iff : (markedGraph G).Adj v y ↔ G.Adj v y :=
    ⟨fun e => e.1,fun e => ⟨e,by by_contra h; exact b ⟨e,h⟩⟩⟩
  simp [b,iff]

/-- Resolve an inactive source's two-step budget into signed contributions
of the middle vertices, keeping the deduction for unused bare columns. -/
theorem priced_paths (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    (∑ x ∈ Y, (budget G v x : Int)) - 2*unusedColumns G Y v =
      (∑ y ∈ univ.filter ((bare G).Adj v), (rowTo G Y y).barePrice) +
        ∑ y ∈ univ.filter ((markedGraph G).Adj v), (rowTo G Y y).markedPrice := by
  rw [← Nat.cast_sum,unused_columns_eq]
  unfold budget
  rw [sum_add_distrib,← mul_sum,paths_from,paths_from,neighborFinset_eq_filter,
    neighborFinset_eq_filter]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  rw [partition_sum]
  unfold CutRow.barePrice CutRow.markedPrice rowTo
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  change 2 * ((∑ y ∈ univ.filter ((bare G).Adj v), (bareInto G Y y : Int)) +
    ∑ y ∈ univ.filter ((markedGraph G).Adj v), (bareInto G Y y : Int)) + _ - _ = _
  have ii : (∑ x ∈ univ.filter ((bare G).Adj v),
      if bareInto G Y x = 0 then (2 : Int) else 0) =
      (((univ.filter ((bare G).Adj v)).filter fun x => bareInto G Y x = 0).card : Int) * 2 := by
    rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_zero,add_zero]
  rw [ii]
  simp only [sum_ite,sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero]
  ring

private theorem offset_sum (F : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n)
    (i o : Int) :
    (∑ y ∈ univ.filter (F.Adj v), if y ∈ Y then i else o) =
      degTo F Y v * i + degTo F Yᶜ v * o := by
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hi : (univ.filter (F.Adj v)).filter (fun y => y ∈ Y) = Y.filter (F.Adj v) := by
    ext y
    simp [and_comm]
  have ho : (univ.filter (F.Adj v)).filter (fun y => y ∉ Y) = Yᶜ.filter (F.Adj v) := by
    ext y
    simp [and_comm]
  rw [hi,ho]
  rfl

private theorem offset_le (F : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n)
    (i o : Int) (price : Fin n → Int) :
    (∑ y ∈ univ.filter (F.Adj v), price y) ≤
      degTo F Y v * i + degTo F Yᶜ v * o +
        ∑ y ∈ univ.filter (F.Adj v), max 0 (price y - if y ∈ Y then i else o) := by
  rw [← offset_sum,← sum_add_distrib]
  exact sum_le_sum fun y _ => by omega

/-- Charge positive demand at each source. Taking a positive part here,
before reversing the path count, is essential. -/
theorem demand_le_neighbours (valid : Covers C cost) (free : G.CliqueFree 4)
    (cap : graphCap G C) (p : Offset) (off : v ∉ Y) :
    (rowTo G Y v).demand p cost Y.card ≤
      (∑ y ∈ univ.filter ((bare G).Adj v), (rowTo G Y y).bareAbove p) +
      ∑ y ∈ univ.filter ((markedGraph G).Adj v), (rowTo G Y y).markedAbove p := by
  have outgoing := inactive_outgoing G v Y
  have expense := directional_repair_of valid free cap Y v
  have size := contact_room G Y v
  rw [degTo_partition,if_neg off,add_zero] at size
  have splitBudget := priced_paths G Y v
  rw [← Nat.cast_sum] at splitBudget
  have bareBound := offset_le (bare G) Y v p.inside p.outside (fun y => (rowTo G Y y).barePrice)
  have markBound := offset_le (markedGraph G) Y v p.markedIn p.markedOut
    (fun y => (rowTo G Y y).markedPrice)
  rw [CutRow.demand,CutRow.base,rowTo_d,rowTo_h,rowTo_r]
  simp only [CutRow.bareAbove,CutRow.markedAbove,rowTo,decide_eq_true_eq,off,if_false] at *
  apply max_le
  · exact add_nonneg (sum_nonneg fun _ _ => le_max_left ..)
      (sum_nonneg fun _ _ => le_max_left ..)
  rw [show degTo (bare G) Y v = bareInto G Y v from rfl] at bareBound
  omega

private theorem reverse_sum (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (f : Fin n → Int) :
    (∑ v ∈ X, ∑ y ∈ univ.filter (F.Adj v), f y) = ∑ y, (degTo F X y : Int) * f y := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [show X.filter (fun v => F.Adj v y) = X.filter (F.Adj y) by
        ext v
        simp [adj_comm]]
  rfl

theorem demand_le_supply (valid : Covers C cost) (free : G.CliqueFree 4)
    (cap : graphCap G C) (p : Offset) (Y : Finset (Fin n)) :
    (∑ v, (rowTo G Y v).demand p cost Y.card) ≤ ∑ v, (rowTo G Y v).supply p := by
  have h := sum_le_sum (s := Yᶜ) fun v hv =>
    demand_le_neighbours valid free cap p (mem_compl.mp hv)
  rw [sum_add_distrib,reverse_sum,reverse_sum] at h
  have zero : ∑ v ∈ Y, (rowTo G Y v).demand p cost Y.card = 0 := by
    apply sum_eq_zero
    intro v hv
    simp [CutRow.demand,rowTo,hv]
  rw [← sum_add_sum_compl Y (fun v => (rowTo G Y v).demand p cost Y.card),zero,zero_add]
  simp only [CutRow.supply,rowTo_h,rowTo_r,sum_add_distrib]
  exact h

theorem inactive_incidence (valid : Covers C cost) (free : G.CliqueFree 4) (cap : graphCap G C)
    (p : Offset) {s : Nat} (lo : s ≤ supportSize G) :
    (∑ v, (cutRow G v).demand p cost s) ≤ ∑ v, (cutRow G v).supply p := by
  have total := demand_le_supply valid free cap p (activeSet G)
  simp_rw [rowTo_active] at total
  exact (sum_le_sum fun v _ => CutRow.demand_mono _ _ _ lo).trans total

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
