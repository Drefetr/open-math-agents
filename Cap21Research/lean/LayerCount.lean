import SurvivorBound

/-! Count the nonempty extinction layers before eliminating the integer
    count. Both estimates use the same U and the same delayed contacts. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P T U : Finset (Fin n)} {x z : Fin n} {D : Fin n → Finset (Fin n)}

def layerCount (G : SimpleGraph (Fin n)) (U R : Finset (Fin n)) (D : Fin n → Finset (Fin n)) : ℕ :=
  (R.filter fun x => (layer G U (D x) x).Nonempty).card

theorem count_step (h4 : G.CliqueFree 4) (sel : Live G P x) (outside : x ∉ U)
    (F : Finset (Fin n)) (M : ℤ) :
    let H := markedGraph G
    let K := layer G U P x
    let V := (F ∩ activeSet G) \ U
    let A := U ∩ liveSet G (P.erase x)
    let B := (P \ F).erase x
    let t : ℤ := if K.Nonempty then 1 else 0
    5*t ≤ cutMass H K V + cutMass H K A + cutMass H K B +
        (∑ i ∈ K, extraAt G P i) + max 0 (extraAt G P x - 11) ∧
      into H K x ≤ M*t + max 0 (8+extraAt G P x-M) := by
  intro H K V A B t
  by_cases hit : K.Nonempty
  · have hi : into H K x ≤ 8 + extraAt G P x := by
      have le : into (markedGraph G) K x ≤ into (markedGraph G) (liveSet G P) x :=
        into_mono _ layer_on _
      unfold extraAt H
      omega
    have enough := live_charge h4 sel (show K ⊆ liveSet G P from layer_on)
      (fun h => outside (layer_sub h)) hit
    have le : cutMass H K ((liveSet G P \ K).erase x) ≤
        cutMass H K V + cutMass H K A + cutMass H K B := live_crossings G U P F x
    simp only [t,if_pos hit,mul_one]
    exact ⟨enough.trans (add_le_add_left (add_le_add_left le _) _), by omega⟩
  · have zero : K = ∅ := not_nonempty_iff_eq_empty.mp hit
    simp only [t,if_neg hit,zero,cutMass,into,sum_empty,zero_add,mul_zero]
    exact ⟨le_max_left .., le_max_left ..⟩

/-- The count upper bound and contact upper bound retain the same delayed
    term with opposite signs. The overflow threshold M is arbitrary. -/
theorem count_contracts (h4 : G.CliqueFree 4) (u : Survivors G T z U)
    (s : Series C q β G T z D univ k p) (M : ℤ) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    let P := ∑ x ∈ R, max 0 (extraAt G (D x) x-11)
    let L : ℤ := layerCount G U R D
    let d := ∑ x ∈ R, into H (U ∩ liveSet G ((D x).erase x)) x
    0 ≤ d ∧ d ≤ initialExcess G U ∧
    5*L + d ≤ cutMass H U V + initialExcess G U + δ + P ∧
    cutMass H U R ≤ M*L + O + d + δ := by
  intro H R V δ O P L d
  let K x := layer G U (D x) x
  let A x := U ∩ liveSet G ((D x).erase x)
  let B x := ((D x) \ T.erase z).erase x
  have costs (x) (hx : x ∈ R) := count_step h4 (s.chosen hx).2
    (show x ∉ U from fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (u.sub h)).1) (T.erase z) M
  have count : (∑ x ∈ R, if (K x).Nonempty then (1:ℤ) else 0) = L := by
    rw [sum_boole]
    rfl
  have boundary : (∑ x ∈ R, cutMass H (K x) V) = cutMass H U V :=
    (layer_sum_general s u (into H V)).trans (by
      rw [root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)]; rfl)
  have high := sum_le_sum fun x hx => (costs x hx).1
  have low := sum_le_sum fun x hx => (costs x hx).2
  simp only [sum_add_distrib,← mul_sum] at high low
  have edges : 0 ≤ ∑ x ∈ R, cutMass H (K x) (A x) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => into_nonneg ..
  have energy : 0 ≤ ∑ x ∈ R, ∑ i ∈ K x, extraAt G (D x) i :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => live_weight_nonneg h4 (layer_on h)
  obtain ⟨eq,le⟩ := future_contacts s u
  have stockLimit := earlier_loss s u
  refine ⟨sum_nonneg fun _ _ => into_nonneg .., ?_, ?_, ?_⟩
  · linear_combination stockLimit + edges + energy
  · rw [← count,← boundary]
    linear_combination high + stockLimit + le
  · rw [← eq,← count]
    linear_combination low + le

/-- In the degree-eight set S vanishes, hence there are no delayed
    contacts. The integer L can be used before any prices are chosen. -/
theorem light_contracts (h4 : G.CliqueFree 4) (u : Eligible G T z U)
    (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let P := ∑ x ∈ R, max 0 (extraAt G (D x) x-11)
    let L := layerCount G U R D
    (L ≤ 2 → ∀ M : ℕ, cutMass H U R ≤ 2*(M:ℤ) +
      (∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)) + δ) ∧
    (3 ≤ L → 15 ≤ cutMass H U V + δ + P) := by
  intro H R V δ P L
  have zero : initialExcess G U = 0 :=
    sum_eq_zero fun y hy => sub_eq_zero.mpr (u.eight y hy)
  constructor
  · intro few M
    obtain ⟨_,d,_,lo⟩ := count_contracts h4 u.survivors s M
    have bound : (M:ℤ)*L ≤ (M:ℤ)*2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast few) (Int.natCast_nonneg M)
    rw [zero] at d
    dsimp only [L,R,H,δ] at bound ⊢
    omega
  · intro many
    obtain ⟨pos,_,hi,_⟩ := count_contracts h4 u.survivors s 11
    rw [zero] at hi
    dsimp only [L,R,H,δ,P,V] at many ⊢
    omega

#print axioms count_step
#print axioms count_contracts
#print axioms light_contracts
end
end Erdos151.Adaptive.Component
