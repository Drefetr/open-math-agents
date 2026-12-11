import Order67ThirteenHighTenSelectedMateDeltaFiveFourColumnsRound4
/-! Every residual selected (9,6) high meets the four-high y row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem flip_bare_five_residual_row {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_residual_selected_meets_high_row_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) :
    ∀ q ∈ ((K ∩ H).erase w).erase y, 1 ≤ bareContacts G (bareRow G y ∩ H) q := by
  let T := K ∩ H
  let R := bareRow G y ∩ H
  let O := H \ K
  have hyT := mem_of_mem_erase hy
  have hy9 := hOther y hyT (mem_erase.mp hy).1
  have hvK := (mem_sdiff.mp hv).2
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have huOuter := (mem_erase.mp hu).2
  have huHout := (mem_erase.mp huOuter).2
  have huH := (mem_sdiff.mp huHout).1
  have huv := (mem_erase.mp huOuter).1
  have huzne := (mem_erase.mp hu).1
  have hzv : z ≠ v := by intro he; subst z; omega
  have hR4 : R.card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change R.card + spokes G H y = bareDegree G y at hh
    omega
  have hRsub : R ⊆ O := by
    intro p hp
    have hpA := (mem_inter.mp hp).1
    have hpH := (mem_inter.mp hp).2
    have hyp := (mem_filter.mp hpA).2
    have hpK : p ∉ K := by
      intro hpK
      exact hK (mem_inter.mp hyT).1 hpK hyp.1.ne hyp.1
    exact mem_sdiff.mpr ⟨hpH,hpK⟩
  have hO8 : O.card = 8 := by
    have hh := card_sdiff_add_card_inter H K
    rw [inter_comm H K,hWidth,hH] at hh
    change O.card + 5 = 13 at hh
    omega
  have hOR4 : (O \ R).card = 4 := by
    have hh := card_sdiff_add_card_inter O R
    rw [inter_eq_right.mpr hRsub,hO8,hR4] at hh
    omega
  have hvR : v ∉ R := by
    intro hvR
    exact hNoVY (mem_filter.mp (mem_inter.mp hvR).1).2.1.symm
  have hzR : z ∉ R := by
    intro hzR
    have hyz := (mem_filter.mp (mem_inter.mp hzR).1).2
    have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,flip_bare_five_residual_row hyz⟩
    have hh : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
    change bareContacts G T z = 0 at hzContact
    omega
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,flip_bare_five_residual_row hwu⟩
  have huR : u ∉ R := by
    intro huR
    have hyu := (mem_filter.mp (mem_inter.mp huR).1).2
    have hyP : y ∈ P := mem_filter.mpr ⟨hyT,flip_bare_five_residual_row hyu⟩
    have hh : 1 < P.card := one_lt_card.mpr ⟨w,hwP,y,hyP,(mem_erase.mp hy).1.symm⟩
    change P.card = 1 at huContact
    omega
  have hvOR : v ∈ O \ R := mem_sdiff.mpr ⟨hv,hvR⟩
  have hzORv : z ∈ (O \ R).erase v :=
    mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzK⟩,hzR⟩⟩
  have huORvz : u ∈ ((O \ R).erase v).erase z :=
    mem_erase.mpr ⟨huzne,mem_erase.mpr ⟨huv,mem_sdiff.mpr ⟨huHout,huR⟩⟩⟩
  let C := (((O \ R).erase v).erase z).erase u
  have hC1 : C.card = 1 := by
    change ((((O \ R).erase v).erase z).erase u).card = 1
    rw [card_erase_of_mem huORvz,card_erase_of_mem hzORv,card_erase_of_mem hvOR,hOR4]
  obtain ⟨r,hCeq⟩ := card_eq_one.mp hC1
  obtain ⟨y',hy',hy'5,hOther6⟩ := thirteen_ten_selected_delta_five_unique_five_spoke_round4
    hG hNo14 hAlpha hLow hGrade hSpokes hWidth hw hw7 hOther hDelta
  have hyEq : y' = y := by
    by_contra hn
    have hyRest : y ∈ ((K ∩ H).erase w).erase y' := mem_erase.mpr ⟨Ne.symm hn,hy⟩
    have hh := hOther6 y hyRest
    omega
  subst y'
  intro q hq
  change 1 ≤ bareContacts G R q
  have hqT := mem_of_mem_erase (mem_of_mem_erase hq)
  have hqw := (mem_erase.mp (mem_of_mem_erase hq)).1
  have hqK := (mem_inter.mp hqT).1
  have hq9 := hOther q hqT hqw
  have hq6 := hOther6 q hq
  have hqSplit := bare_grade_spoke_split (G := G) (H := H) q
  let Q := H.filter (Bare G q)
  have hQ3 : Q.card = 3 := by
    change bareContacts G H q = 3
    omega
  by_contra hZero
  have hQsub : Q ⊆ ({v,r} : Finset (Fin 67)) := by
    intro b hb
    have hbH := (mem_filter.mp hb).1
    have hqb := (mem_filter.mp hb).2
    by_cases hbK : b ∈ K
    · exact False.elim (hK hqK hbK hqb.1.ne hqb.1)
    by_cases hbR : b ∈ R
    · have hbF : b ∈ R.filter (Bare G q) := mem_filter.mpr ⟨hbR,hqb⟩
      have hh : 0 < bareContacts G R q := card_pos.mpr ⟨b,hbF⟩
      omega
    by_cases hbv : b = v
    · simp [hbv]
    by_cases hbz : b = z
    · have hzq : Bare G z q := flip_bare_five_residual_row (hbz ▸ hqb)
      have hqF : q ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hqT,hzq⟩
      have hh : 0 < bareContacts G T z := card_pos.mpr ⟨q,hqF⟩
      change bareContacts G T z = 0 at hzContact
      omega
    by_cases hbu : b = u
    · have huq : Bare G u q := flip_bare_five_residual_row (hbu ▸ hqb)
      have hqP : q ∈ P := mem_filter.mpr ⟨hqT,huq⟩
      have hpone : P.card ≤ 1 := by change P.card = 1 at huContact; omega
      exact False.elim (hqw (card_le_one.mp hpone q hqP w hwP))
    have hbC : b ∈ C := mem_erase.mpr ⟨hbu,mem_erase.mpr ⟨hbz,mem_erase.mpr
      ⟨hbv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbH,hbK⟩,hbR⟩⟩⟩⟩
    rw [hCeq] at hbC
    have he := mem_singleton.mp hbC
    simp [he]
  have hQcap : Q.card ≤ 2 := by
    have hh := card_le_card hQsub
    have hc := card_insert_le v ({r} : Finset (Fin 67))
    simp only [card_singleton] at hc
    omega
  omega

#print axioms thirteen_ten_delta_five_residual_selected_meets_high_row_round4
end
end Erdos151.Order67.ElevenHighThirteen
