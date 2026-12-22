import Order67ThirteenHighTenJointProjection

/-! A finite necessary bare-row window on a labelled thirteen-high shape. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

def BareWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (ceiling : Fin 13 → ℕ)
    (i : Fin 13) (a : ℕ) : Prop :=
  ∃ (S : Finset (Fin 13)) (n u f : ℕ), AtlasIndependentMask F S ∧ i ∉ S ∧
    ((n = 9 ∧ f = 7) ∨ (n = 10 ∧ f = 13)) ∧ n = a + u ∧
    let t := (S.filter (F.Adj i)).card
    let E := ∑ y ∈ univ \ S, ((S.filter (F.Adj y)).card - 2)
    (univ.filter (F.Adj i)).card ≤ t + u ∧ S.card ≤ t + 2 * u ∧
    f + E + ((a - u) - max 2 t) ≤ ∑ y ∈ S, (ceiling y - 5)

theorem bare_window_of_actual_grade {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {ceiling : Fin 13 → ℕ}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCeiling : ∀ i, bareDegree G (e i) ≤ ceiling i) (i : Fin 13)
    (hGrade : 7 ≤ bareDegree G (e i)) : BareWindow F ceiling i (bareDegree G (e i)) := by
  let x := e i
  obtain ⟨J,u,hJ,hLoc,_,hxJ,hOrder,hSize,hBare,hCross,hWidth,_⟩ := actual_bare_probe ctx hAlpha hGrade
  let S := selectedLabels e J
  obtain ⟨hInd,hS⟩ := labeled_selected_shape hImage hAdj hJ
  have hiO : i ∉ S := fun h => hxJ (mem_filter.mp h).2
  have hxH : x ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hx : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hF := local_nine_or_ten_floors ctx hJ hLoc
  have ht : (S.filter (F.Adj i)).card = bareContacts G (J ∩ H) x := by
    rw [labeled_contacts hAdj S i]
    change bareContacts G ((selectedLabels e J).map e) x = _
    rw [selectedLabels_map hImage]
  have hh : (univ.filter (F.Adj i)).card = bareContacts G H x := by
    rw [labeled_contacts hAdj univ i,hImage]
  have he := labeled_bare_high_excess (J := J) hImage hAdj
  have hb : bareDegree G x - u ≤ bareContacts G J x := Nat.sub_le_iff_le_add.mpr hBare
  have hA : gradeBonus G H J ≤ ∑ y ∈ S, (ceiling y - 5) := by
    unfold gradeBonus
    rw [← selectedLabels_map (J := J) hImage,sum_map]
    exact sum_le_sum (fun y _ => Nat.sub_le_sub_right (hCeiling y) 5)
  have hBuild (f : ℕ) (hf : 5 * J.card + f ≤ ElevenHighThirteen.effective G J)
      (hCase : (J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13)) : BareWindow F ceiling i (bareDegree G x) := by
    refine ⟨S,J.card,u,f,hInd,hiO,hCase,hSize,?_⟩
    change (univ.filter (F.Adj i)).card ≤ (S.filter (F.Adj i)).card + u ∧
      S.card ≤ (S.filter (F.Adj i)).card + 2 * u ∧ _
    refine ⟨by rwa [hh,ht],by rwa [hS,ht],?_⟩
    rw [ht]
    change f + (∑ y ∈ univ \ selectedLabels e J, (((selectedLabels e J).filter (F.Adj y)).card - 2)) +
      ((bareDegree G x - u) - max 2 (bareContacts G (J ∩ H) x)) ≤ _
    rw [he]
    exact (raw_joint_root ctx hHigh hJ hx hf hb).trans hA
  rcases hOrder with h9 | h10
  · exact hBuild 7 (hF.1 h9) (Or.inl ⟨h9,rfl⟩)
  · exact hBuild 13 (hF.2 h10) (Or.inr ⟨h10,rfl⟩)

theorem sound_bare_grade_lowering {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {ceiling : Fin 13 → ℕ}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCeiling : ∀ i, bareDegree G (e i) ≤ ceiling i) (i : Fin 13) {a : ℕ}
    (ha : 6 ≤ a) (hReject : ∀ b, a < b → b ≤ ceiling i → ¬ BareWindow F ceiling i b) :
    ∀ j, bareDegree G (e j) ≤ Function.update ceiling i a j := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    by_contra! hTooHigh
    exact hReject _ hTooHigh (hCeiling i) (bare_window_of_actual_grade ctx hAlpha hHigh hImage hAdj hCeiling i (by omega))
  · rw [Function.update_of_ne hj]
    exact hCeiling j

#print axioms bare_window_of_actual_grade
#print axioms sound_bare_grade_lowering
end Erdos151.Order67.RankTenJoint
