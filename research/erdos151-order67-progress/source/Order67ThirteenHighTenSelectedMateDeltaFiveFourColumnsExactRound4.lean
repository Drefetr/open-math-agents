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
theorem thirteen_ten_delta_five_deficient_root_miss_four_columns_exact_round4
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
    let S := ((K ∩ H).erase w).erase y
    let R := bareRow G y ∩ H
    S.card = 3 ∧ R.card = 4 ∧
      (∀ r ∈ R, bareContacts G S r = 1) ∧
      (∀ t ∈ S, bareContacts G H t = 3) := by
  let T := K ∩ H
  let S := (T.erase w).erase y
  let R := bareRow G y ∩ H
  have hyT := mem_of_mem_erase hy
  have hyw := (mem_erase.mp hy).1
  have hy9 := hOther y hyT hyw
  have hS3 : S.card = 3 := by
    have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨hyw,hyT⟩
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hw]
    change (K ∩ H).card - 1 - 1 = 3
    omega
  have hR4 : R.card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change R.card + spokes G H y = bareDegree G y at hh
    omega
  have huOuter := (mem_erase.mp hu).2
  have huHout := (mem_erase.mp huOuter).2
  have huH := (mem_sdiff.mp huHout).1
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have hwU : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
  have hWmiss (q : Fin 67) (hqH : q ∈ H) (hqu : q ≠ u) : ¬ Bare G q w := by
    intro hqw
    have hqW : q ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hqH,bare_flip_five_columns hqw⟩
    have he := card_le_one.mp hWone u hwU q hqW
    exact hqu he.symm
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,bare_flip_five_columns hwu⟩
  have hyu : ¬ Bare G y u := by
    intro hyu
    have hyP : y ∈ P := mem_filter.mpr ⟨hyT,bare_flip_five_columns hyu⟩
    have hh : 1 < P.card := one_lt_card.mpr ⟨w,hwP,y,hyP,hyw.symm⟩
    change P.card = 1 at huContact
    omega
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  have hRcross (r : Fin 67) (hr : r ∈ R) : bareContacts G S r = 1 := by
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hyr := (mem_filter.mp hrA).2
    have hrK : r ∉ K := by
      intro hrK
      exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
    have hrv : r ≠ v := by intro he; subst r; exact hNoVY hyr.1.symm
    have hru : r ≠ u := by intro he; subst r; exact hyu hyr
    have hrz : r ≠ z := by
      intro he
      have hzy : Bare G z y := bare_flip_five_columns (he ▸ hyr)
      have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,hzy⟩
      have hpos : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
      change bareContacts G T z = 0 at hzContact
      omega
    have hrCols : r ∈ (((H \ K).erase v).erase z).erase u :=
      mem_erase.mpr ⟨hru,mem_erase.mpr ⟨hrz,mem_erase.mpr ⟨hrv,mem_sdiff.mpr ⟨hrH,hrK⟩⟩⟩⟩
    have hrContact := (hCols r hrCols).1
    have hW := hWmiss r hrH hru
    have hErase := thirteen_ten_erase_selected_mark_contact_exact_round4 hyT hW
    have hry : Bare G r y := bare_flip_five_columns hyr
    simp only [hry,if_true] at hErase
    change bareContacts G S r + 1 = bareContacts G T r at hErase
    change bareContacts G T r = 2 at hrContact
    omega
  obtain ⟨y',hy',hy'5,hOther6⟩ := thirteen_ten_selected_delta_five_unique_five_spoke_round4
    hG hNo14 hAlpha hLow hGrade hSpokes hWidth hw hw7 hOther hDelta
  have hyEq : y' = y := by
    by_contra hne
    have hyRest : y ∈ ((K ∩ H).erase w).erase y' := mem_erase.mpr ⟨Ne.symm hne,hy⟩
    have hh := hOther6 y hyRest
    omega
  subst y'
  refine ⟨hS3,hR4,hRcross,?_⟩
  intro t ht
  have htT := mem_of_mem_erase (mem_of_mem_erase ht)
  have htw := (mem_erase.mp (mem_of_mem_erase ht)).1
  have ht9 := hOther t htT htw
  have ht6 := hOther6 t ht
  have hh := bare_grade_spoke_split (G := G) (H := H) t
  omega

#print axioms thirteen_ten_delta_five_deficient_root_miss_four_columns_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
