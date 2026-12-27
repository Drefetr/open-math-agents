import SharedLayers

/-! The outside cut keeps x on the opposite side. A witness at a
    disappearing vertex has to use x. This time the future contacts
    cancel, leaving two copies of the delayed mass. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section
variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K : Finset (Fin n)} {x i z : Fin n} {D : Fin n → Finset (Fin n)}

theorem forced_trigger (hi : i ∈ layer G U P x) (sub : ∀ v, v ∈ Q.support → v ∈ P)
    (w : Witness G Q) (si : i ∈ Q.support) : x ∈ sites Q := by
  by_contra off
  have sp (v) (hv : v ∈ Q.support) : v ∈ P.erase x :=
    mem_erase.mpr ⟨fun h => off (h ▸ mem_sites.mpr hv),sub v hv⟩
  exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨layer_sub hi,
    mem_filter.mpr ⟨sp i si,Q,w,sp,si⟩⟩)

theorem outer_step (h4 : G.CliqueFree 4) (sel : Live G P x) (outside : x ∉ U)
    (F : Finset (Fin n)) :
    let H := markedGraph G
    let K := layer G U P x
    let V := (F ∩ activeSet G) \ U
    let A := U ∩ liveSet G (P.erase x)
    let B := (P \ F).erase x
    8*(if K.Nonempty then (1:ℤ) else 0) ≤
      into H K x + cutMass H K V + cutMass H K A + cutMass H K B := by
  intro H K V A B
  by_cases hit : K.Nonempty
  · obtain ⟨i,ik⟩ := hit
    obtain ⟨Q,w,sp,si⟩ := (mem_filter.mp (layer_on ik)).2
    have free : Q.CliqueFree 4 := h4.anti fun _ _ e => (w.1 e).1
    have off : x ∉ K := fun h => outside (layer_sub h)
    have need := witness_eight (L:=K) (R:=Kᶜ) free w.2 (fun _ a b => mem_compl.mp b a)
      (by intro j; simp; tauto) ⟨i,ik,mem_sites.mpr si⟩
      ⟨x,mem_compl.mpr off,forced_trigger ik sp w si⟩
    let Y := liveSet G P \ K
    have mono : cutMass Q K Kᶜ ≤ cutMass H K Y := by
      refine sum_le_sum fun a _ => ?_
      rw [into_card,into_card]
      apply Int.ofNat_le.mpr
      apply card_le_card
      intro b hb
      obtain ⟨bc,ab⟩ := mem_filter.mp hb
      have bs : b ∈ Q.support := ⟨a,ab.symm⟩
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨sp b bs,Q,w,sp,bs⟩,
        mem_compl.mp bc⟩,w.1 ab⟩
    have split : cutMass H K (Y.erase x) + into H K x = cutMass H K Y := by
      rw [cross_comm H K (Y.erase x), cross_comm H K Y]
      exact sum_erase_add Y (into H K) (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sel.mem,sel⟩,off⟩)
    have cross : cutMass H K (Y.erase x) ≤ cutMass H K V + cutMass H K A + cutMass H K B :=
      live_crossings G U P F x
    simp only [if_pos (show K.Nonempty from ⟨i,ik⟩),mul_one]
    omega
  · simp only [not_nonempty_iff_eq_empty.mp hit,cutMass,into,sum_empty,add_zero]
    exact le_rfl

theorem outer_ledger (h4 : G.CliqueFree 4) (u : Survivors G T z U)
    (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let L : ℤ := layerCount G U R D
    let d := ∑ x ∈ R, into H (U ∩ liveSet G ((D x).erase x)) x
    let E := ∑ x ∈ R, ∑ i ∈ layer G U (D x) x, extraAt G (D x) i
    0 ≤ E ∧ 8*L + 2*d + E ≤ cutMass H U R + cutMass H U V + initialExcess G U := by
  intro H R V L d E
  let K x := layer G U (D x) x
  have count : (∑ x ∈ R, if (K x).Nonempty then (1:ℤ) else 0) = L := by
    rw [sum_boole]
    rfl
  have boundary : (∑ x ∈ R, cutMass H (K x) V) = cutMass H U V :=
    (layer_sum_general s u (into H V)).trans (by
      rw [root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)]; rfl)
  have total := sum_le_sum fun x (hx : x ∈ R) => outer_step h4 (s.chosen hx).2
    (show x ∉ U from fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (u.sub h)).1) (T.erase z)
  simp only [sum_add_distrib,← mul_sum] at total
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ h => live_weight_nonneg h4 (layer_on h),?_⟩
  rw [← (future_contacts s u).1,← count,← boundary]
  linear_combination total + earlier_loss s u

theorem outer_bounds (h4 : G.CliqueFree 4) (u : Survivors G T z U)
    (s : Series C q β G T z D univ k p) (M : ℤ) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let L : ℤ := layerCount G U R D
    let F := cutMass H U R
    let B := cutMass H U V
    let S := initialExcess G U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    8*L ≤ F+B+S ∧ F ≤ (2*M-8)*L + 2*O+B+S+2*δ := by
  intro H R V L F B S δ O
  obtain ⟨nn,high⟩ := outer_ledger h4 u s
  obtain ⟨pos,_,_,low⟩ := count_contracts h4 u s M
  exact ⟨by linear_combination high + nn + 2*pos,
         by linear_combination high + nn + 2*low⟩

#print axioms forced_trigger
#print axioms outer_step
#print axioms outer_ledger
#print axioms outer_bounds
end
end Erdos151.Adaptive.Component
