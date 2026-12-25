import GeneralCap14Average
import GeneralCap14Endpoint
import GeneralCap14Width

/-!
Comparison on a set selected by weighted incidence alone. Every set with
fewer active positions than the witness order floor is colourable. This
part uses neither a terminal walk nor the exclusion theorem.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

noncomputable section

variable {n : ℕ} {G Q : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {x : Fin n}

theorem below_order {q : ℕ} (ord : OrderFloor G q) (few : (P ∩ activeSet G).card < q) :
    GraphColourable (restrict (markedGraph G) P) := by
  by_contra bad
  obtain ⟨x,Q,w,inside,_⟩ := exists_live_of_bad bad
  have inc : graphSupport (fun v => ∃ y, Q.Adj v y) ⊆ P ∩ activeSet G := by
    intro v hv
    have use_support (p : Fin n → Prop) (h : v ∈ graphSupport p) : p v := (mem_filter.mp h).2
    have used : ∃ y, Q.Adj v y := use_support _ hv
    exact mem_inter.mpr ⟨inside v used,mem_activeSet.mpr ⟨Q,w,used⟩⟩
  exact few.not_ge ((ord Q w).trans (card_le_card inc))

theorem mass_lower_of_good (cap : graphCap G 14)
    (good : GraphColourable (restrict (markedGraph G) P)) {b : ℕ}
    (floor : GeneralAllowance.ComparisonEdgeFloor (N := n) 14 P.card b) :
    4 * (b : ℤ) ≤ residual G P := by
  obtain ⟨c,ok⟩ := good
  let t := untrimmed ok
  have price (j : Bool) : 2 * (b : ℤ) ≤ mass (side t j) P := by
    have low := floor P (side t j) rfl (side_triangleFree t j) (fun {_ _} e => e.2)
      (side_cap14 t j cap)
    have eq : mass (side t j) P = 2 * ((side t j).edgeFinset.card : ℤ) :=
      supported_mass (F := side t j) (fun {_ _} e => e.2)
    omega
  have combined := add_le_add (price false) (price true)
  rw [side_mass] at combined
  unfold residual
  omega

/-- Active incidences include twice the ambient bare degree and all
internal marked incidences. Dropping crossing marks only weakens this. -/
theorem support_load (G : SimpleGraph (Fin n)) :
    20 * (supportSize G : ℤ) + exc (J G) - 2*D14 G ≤
    loadOn G univ (activeSet G) := by
  have low := sum_le_sum (s := activeSet G) (fun x _ =>
    into_mono (markedGraph G) (subset_univ (activeSet G)) x)
  rw [← debt_root,← energy_root,energy_sum,debtOn,root_live]
  simp only [debtAt,loadOn,weighted,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul]
  change 20 * (supportSize G : ℤ) +
    ((∑ x ∈ activeSet G, into (markedGraph G) (activeSet G) x) - (supportSize G : ℤ)*8)
    - 2*((supportSize G : ℤ)*6 - _) ≤ _
  omega

/-- A vertex whose deletion leaves a colourable remainder has small
weighted degree. Only the comparison at order n−1 is used. -/
theorem single_deletion_price (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q)
    (good : GraphColourable (restrict (markedGraph G) (univ.erase x))) :
    weighted G univ x + D14 G ≤ 27 := by
  have hi := order_upper h4 cap w
  obtain ⟨q,e⟩ := intrinsic_floors h4 w
  have upper := width_upper (k := 0) lo h4 cap w (q.trans (support_witness w))
    (by have := energy_witness h4 w; omega)
  have size : ((univ : Finset (Fin n)).erase x).card = n-1 := by
    rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
  have lower := mass_lower_of_good (b := (edgeLine (n-1)).1) cap good (by
    rw [size]
    exact edgeFloor (by omega) (by omega))
  have drop := weighted_drop G (mem_univ x)
  rw [residual_root_eq_graphWidth] at drop
  have row := List.all_eq_true.mp endpoints_checked 0 (List.mem_range.mpr (by decide))
  have entry := List.all_eq_true.mp row (n-85) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at entry
  have bounds := of_decide_eq_true entry
  rw [Nat.sub_zero,show fee 0 = 56 by decide +kernel] at bounds
  omega

/-- A maximum weighted degree on the active set cannot hit all
witnesses. This uses only the intrinsic floors 21 and 8. -/
theorem survives_max_weight (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q)
    (mx : ∀ y ∈ activeSet G, weighted G univ y ≤ weighted G univ x) :
    ¬ GraphColourable (restrict (markedGraph G) (univ.erase x)) := by
  intro good
  have price := single_deletion_price lo h4 cap w good
  obtain ⟨q,e⟩ := intrinsic_floors h4 w
  have s := q.trans (support_witness w)
  have en := e.trans (energy_witness h4 w)
  have le := debt_energy (P := univ) h4 cap
  rw [energy_root,debt_root] at le
  have row (y) (hy : y ∈ activeSet G) : weighted G univ y ≤ 27 - D14 G := by
    have := mx y hy
    omega
  have total := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at total
  change loadOn G univ (activeSet G) ≤ (supportSize G : ℤ) * (27 - D14 G) at total
  have pos := mul_le_mul_of_nonneg_right (show (21 : ℤ) ≤ supportSize G by omega)
    (show (0 : ℤ) ≤ D14 G - 7 by omega)
  linarith only [total,support_load G,pos,en,le]

/-- Aggregate energy sixteen without requiring sixteen at any
individual witness, or a global order floor of 27. -/
theorem active_energy_sixteen (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q) : 16 ≤ exc (J G) := by
  have s := (intrinsic_floors h4 w).1.trans (support_witness w)
  have pos : 0 < (activeSet G).card := show 0 < supportSize G by omega
  obtain ⟨x,hx,mx⟩ := exists_max_image _ (weighted G univ) (card_pos.mp pos)
  obtain ⟨_,R,r,inside,_⟩ := exists_live_of_bad (survives_max_weight lo h4 cap w mx)
  have live : Live G univ x :=
    (mem_filter.mp (show x ∈ liveSet G univ by rwa [root_live])).2
  have cut := energy_erase h4 (fun _ h => (intrinsic_floors h4 h).2) live
  rw [energy_root] at cut
  have left := (intrinsic_floors h4 r).2.trans (energy_contains h4 r inside)
  omega

/-- A comparison bound simultaneously for every allowable retention
order t. The crossing edges do not require any payment estimate. -/
theorem support_comparison (cap : graphCap G 14)
    {q t b : ℕ} (ord : OrderFloor G q) (lo : 2 ≤ t) (small : t < q)
    (enough : t ≤ supportSize G)
    (floor : GeneralAllowance.ComparisonEdgeFloor (N := n) 14 (n + t - supportSize G) b) :
    (orderedPairs (supportSize G) - orderedPairs t) *
        (20 * (supportSize G : ℤ) + exc (J G) - 2*D14 G) ≤
      orderedPairs (supportSize G) * (graphWidth G - 4*(b : ℤ)) := by
  obtain ⟨P,_,count,total,drop⟩ := restrict_average G (subset_univ (activeSet G)) lo enough
  rw [card_univ,Fintype.card_fin] at total
  have size : n + t - supportSize G = P.card := by
    change P.card + supportSize G = n + t at total
    omega
  rw [size] at floor
  have low := mass_lower_of_good cap (below_order ord (count.trans_lt small)) floor
  rw [residual_root_eq_graphWidth] at drop
  have sign : 0 ≤ orderedPairs (supportSize G) := mul_nonneg (by omega) (by omega)
  have pos : 0 ≤ orderedPairs (supportSize G) - orderedPairs t :=
    sub_nonneg.mpr (mul_le_mul (by omega) (by omega) (by omega) (by omega))
  exact ((mul_le_mul_of_nonneg_left (support_load G) pos).trans drop).trans
    (mul_le_mul_of_nonneg_left (by omega) sign)

/-- The support argument also needs the 79-position line. -/
def supportFloor (m : ℕ) : ℕ := if m = 79 then 449 else (edgeLine m).1

set_option maxRecDepth 10000 in
private theorem at_seventy_nine :
    (List.range 15).all (fun d => decide
      (9 * (d : ℤ) + 346 ≤ (d : ℤ)*d + CoreBand.core13Floor (79-d-1))) = true := by
  decide +kernel

theorem supportFloor_valid {m : ℕ} (lo : 79 ≤ m) (hi : m ≤ 89) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 14 m (supportFloor m) := by
  by_cases low : m = 79
  · subst m
    change GeneralAllowance.ComparisonEdgeFloor (N := n) 14 79 449
    apply comparisonEdgeFloor_supportingLine (slope := 9)
      (intercept := 346) (b := fun d => CoreBand.core13Floor (79-d-1))
    · intro d _ _
      exact CoreBand.core13Floor_valid _
    · intro d hd _
      exact of_decide_eq_true (List.all_eq_true.mp at_seventy_nine d
        (List.mem_range.mpr (by omega)))
    · intro e he
      omega
  rw [supportFloor,if_neg low]
  exact edgeFloor (by omega) hi

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
