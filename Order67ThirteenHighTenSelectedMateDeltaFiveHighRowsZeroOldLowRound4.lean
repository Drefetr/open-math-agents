import Order67ThirteenHighTenSelectedMateDeltaFiveDeficientCycleRound4
import Order67ThirteenHighTenSelectedMateSelectedCutEraseRound4
/-! Four actual y-row high vertices each meet one of the residual selected highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_five_columns {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_high_rows_zero_old_low_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) :
    ∀ r ∈ bareRow G y ∩ H, bareContacts G (K \ H) r = 0 := by
  let T := K ∩ H
  have hyT := mem_of_mem_erase hy
  have hyw := (mem_erase.mp hy).1
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := mem_filter.mpr ⟨ hw,bare_flip_five_columns hwu⟩
  have hyu : ¬ Bare G y u := by
    intro hyu
    have hyP : y ∈ P := mem_filter.mpr ⟨ hyT,bare_flip_five_columns hyu⟩
    have hh : 1 < P.card := one_lt_card.mpr ⟨ w,hwP,y,hyP,hyw.symm⟩
    change P.card = 1 at huContact
    omega
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  intro r hr
  have hrH := (mem_inter.mp hr).2
  have hyr := (mem_filter.mp (mem_inter.mp hr).1).2
  have hrK : r ∉ K := by
    intro hrK
    exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
  have hrv : r ≠ v := by intro he; subst r; exact hNoVY hyr.1.symm
  have hru : r ≠ u := by intro he; subst r; exact hyu hyr
  have hrz : r ≠ z := by
    intro he; subst r
    have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨ hyT,bare_flip_five_columns hyr⟩
    have hp : 0 < bareContacts G T z := card_pos.mpr ⟨ y,hyF⟩
    change bareContacts G T z = 0 at hzContact
    omega
  have hrCols : r ∈ (((H \ K).erase v).erase z).erase u :=
    mem_erase.mpr ⟨ hru,mem_erase.mpr ⟨ hrz,mem_erase.mpr ⟨ hrv,mem_sdiff.mpr ⟨ hrH,hrK⟩⟩⟩⟩
  exact (hCols r hrCols).2

#print axioms thirteen_ten_delta_five_high_rows_zero_old_low_round4
end
end Erdos151.Order67.ElevenHighThirteen
