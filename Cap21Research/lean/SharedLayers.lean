import EightCut
import LayerProjection

/-! Shared trigger sets and the capacity left after paying a layer. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P T U W K V R : Finset (Fin n)} {x z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Equal counts of nested selections mean equality of deletion indices,
    even for an arbitrary intermediate selection. -/
theorem shared_triggers (a : U ⊆ W) (b : W ⊆ V)
    (eq : layerCount G U R D = layerCount G V R D) :
    (R.filter fun x => (layer G W (D x) x).Nonempty) =
      (R.filter fun x => (layer G V (D x) x).Nonempty) := by
  refine eq_of_subset_of_card_le ?_ (eq ▸ (layerCount_mono (G:=G) (R:=R) (D:=D) a) :
    layerCount G V R D ≤ layerCount G W R D)
  intro x hx
  obtain ⟨hx,y,on⟩ := mem_filter.mp hx
  obtain ⟨here,off⟩ := mem_sdiff.mp on
  obtain ⟨yw,live⟩ := mem_inter.mp here
  exact mem_filter.mpr ⟨hx,y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨b yw,live⟩,
    fun h => off (mem_inter.mpr ⟨yw,(mem_inter.mp h).2⟩)⟩⟩

/-- Put the trigger inside the cut. Its contacts with the layer cannot
    also pay for edges leaving the enlarged set. -/
theorem trigger_charge (h4 : G.CliqueFree 4) (sel : Live G P x)
    (on : K ⊆ liveSet G P) (off : x ∉ K) (hit : K.Nonempty) :
    let H := markedGraph G
    8 + into H K x ≤ cutMass H K ((liveSet G P \ K).erase x) +
      (8 + extraAt G P x) + (∑ i ∈ K, extraAt G P i) + max 0 (extraAt G P x - 8) := by
  intro H
  let Y := (liveSet G P \ K).erase x
  have bound : 8 ≤ cutMass H (insert x K) Y + (∑ i ∈ K, extraAt G P i) +
      max 0 (extraAt G P x - 8) := by
    obtain ⟨i,ik⟩ := hit
    obtain ⟨Q,w,sp,si⟩ := (mem_filter.mp (on ik)).2
    by_cases inside : sites Q ⊆ insert x K
    · have pack : insert x K ⊆ liveSet G P := insert_subset (mem_filter.mpr ⟨sel.mem,sel⟩) on
      have := confined_charge h4 w inside pack off
      have nn : 0 ≤ cutMass H (insert x K) Y := sum_nonneg fun _ _ => into_nonneg ..
      omega
    have live : sites Q ⊆ liveSet G P := fun j hj =>
      mem_filter.mpr ⟨sp j (mem_sites.mp hj),Q,w,sp,mem_sites.mp hj⟩
    let A := insert x K
    have far : ∃ j ∈ Aᶜ, j ∈ sites Q := by
      obtain ⟨j,hj,out⟩ := not_subset.mp inside
      exact ⟨j,mem_compl.mpr out,hj⟩
    have free : Q.CliqueFree 4 := h4.anti fun _ _ e => (w.1 e).1
    have need := witness_eight (L:=A) free w.2 (fun _ a b => mem_compl.mp b a)
      (by intro j; simp; tauto) ⟨i,mem_insert_of_mem ik,mem_sites.mpr si⟩ far
    have mono : cutMass Q A Aᶜ ≤ cutMass H (insert x K) Y := by
      refine sum_le_sum fun a _ => ?_
      rw [into_card,into_card]
      apply Int.ofNat_le.mpr
      apply card_le_card
      intro b hb
      obtain ⟨bc,ab⟩ := mem_filter.mp hb
      obtain ⟨bx,bk⟩ := not_or.mp (mt mem_insert.mpr (mem_compl.mp bc))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨bx,mem_sdiff.mpr
        ⟨live (mem_sites.mpr ⟨a,ab.symm⟩),bk⟩⟩,w.1 ab⟩
    have nn : 0 ≤ ∑ i ∈ K, extraAt G P i := sum_nonneg fun i hi => live_weight_nonneg h4 (on hi)
    omega
  have add : into H (liveSet G P \ K) x + into H K x = into H (liveSet G P) x := sum_sdiff on
  have le : into H Y x ≤ into H (liveSet G P \ K) x := into_mono _ (erase_subset ..) _
  rw [cutMass,sum_insert off] at bound
  change 8 + into H K x ≤ cutMass H K Y + (8 + (into H (liveSet G P) x - 8)) +
    (∑ i ∈ K, extraAt G P i) + max 0 ((into H (liveSet G P) x - 8) - 8)
  change 8 ≤ into H Y x + cutMass H K Y + (∑ i ∈ K, extraAt G P i) +
    max 0 ((into H (liveSet G P) x - 8) - 8) at bound
  omega

theorem trigger_step (h4 : G.CliqueFree 4) (sel : Live G P x) (outside : x ∉ U)
    (F : Finset (Fin n)) (M : ℤ) :
    let H := markedGraph G
    let K := layer G U P x
    let V := (F ∩ activeSet G) \ U
    let A := U ∩ liveSet G (P.erase x)
    let B := (P \ F).erase x
    let t : ℤ := if K.Nonempty then 1 else 0
    into H K x ≤ (M-8)*t + cutMass H K V + cutMass H K A + cutMass H K B +
        (∑ i ∈ K, extraAt G P i) + max 0 (extraAt G P x - 8) + max 0 (8+extraAt G P x-M) := by
  intro H K V A B t
  by_cases hit : K.Nonempty
  · have enough := trigger_charge h4 sel (show K ⊆ liveSet G P from layer_on)
      (fun h => outside (layer_sub h)) hit
    have le : cutMass H K ((liveSet G P \ K).erase x) ≤
        cutMass H K V + cutMass H K A + cutMass H K B := live_crossings G U P F x
    simp only [t,if_pos hit,mul_one]
    dsimp only [H] at le ⊢
    omega
  · have zero : K = ∅ := not_nonempty_iff_eq_empty.mp hit
    simp only [t,if_neg hit,zero,cutMass,into,sum_empty,zero_add,mul_zero]
    omega

/-- The same inequality holds on *every* selection, without a cap
    hypothesis. In particular it can be used on unequal branches too. -/
theorem trigger_contract (h4 : G.CliqueFree 4) (u : Survivors G T z U)
    (s : Series C q β G T z D univ k p) (M : ℤ) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    let P := ∑ x ∈ R, max 0 (extraAt G (D x) x-8)
    let L : ℤ := layerCount G U R D
    cutMass H U R ≤ (M-8)*L + O + cutMass H U V + initialExcess G U + P + 2*δ := by
  intro H R V δ O P L
  let K x := layer G U (D x) x
  have count : (∑ x ∈ R, if (K x).Nonempty then (1:ℤ) else 0) = L := by
    rw [sum_boole]
    rfl
  have boundary : (∑ x ∈ R, cutMass H (K x) V) = cutMass H U V :=
    (layer_sum_general s u (into H V)).trans (by
      rw [root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)]; rfl)
  have total := sum_le_sum fun x (hx : x ∈ R) => trigger_step h4 (s.chosen hx).2
    (show x ∉ U from fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (u.sub h)).1) (T.erase z) M
  simp only [sum_add_distrib,← mul_sum] at total
  obtain ⟨eq,le⟩ := future_contacts s u
  have stock := earlier_loss s u
  rw [← eq,← count,← boundary]
  linear_combination total + stock + 2*le

#print axioms shared_triggers
#print axioms trigger_charge
#print axioms trigger_step
#print axioms trigger_contract
end
end Erdos151.Adaptive.Component
