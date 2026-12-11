import Order67ThirteenHighTenSelectedMateDeltaFivePrivateMateSharedRound4
/-! The deficient mate cannot be paired with a second high private vertex. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem flip_bare_five_mate_exclude {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_private_mate_no_other_high_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a q : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hu8 : bareDegree G u = 8) (huDegree : 11 ≤ G.degree u)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) (ha : a ∈ bareRow G y \ H)
    (huPrivate : OrdinaryPrivateAt G (bareRow G y) a u)
    (hqH : q ∈ H) (hqv : q ≠ v) (huq : u ≠ q)
    (hqPrivate : OrdinaryPrivateAt G (bareRow G y) a q) (hMiss : ¬ G.Adj u q) : False := by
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
  have huK := (mem_sdiff.mp huHout).2
  have huv := (mem_erase.mp huOuter).1
  have huzne := (mem_erase.mp hu).1
  have hzv : z ≠ v := by intro he; subst z; omega
  obtain ⟨huz,hz8,hu5,r,hrO,hrv,hrz,hru,hrNotRow,hur⟩ :=
    thirteen_ten_delta_five_private_mate_shared_by_marks_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hz hzContact hu hwu huContact hu8 huDegree hy hy9 hy5 hNoVY ha huPrivate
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
  have huR : u ∉ R := fun h => huPrivate.1 (mem_inter.mp h).1
  have hzR : z ∉ R := by
    intro hzR
    have hyz := (mem_filter.mp (mem_inter.mp hzR).1).2
    have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,flip_bare_five_mate_exclude hyz⟩
    have hh : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
    change bareContacts G T z = 0 at hzContact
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
  have hrR : r ∉ R := fun hr => hrNotRow (mem_inter.mp hr).1
  have hrC : r ∈ C := mem_erase.mpr ⟨hru,mem_erase.mpr ⟨hrz,mem_erase.mpr
    ⟨hrv,mem_sdiff.mpr ⟨hrO,hrR⟩⟩⟩⟩
  obtain ⟨r',hCeq⟩ := card_eq_one.mp hC1
  have hrEq : r = r' := by rw [hCeq] at hrC; exact mem_singleton.mp hrC
  have hCeqr : C = {r} := by rw [hCeq,hrEq]
  have hqR : q ∉ R := fun h => hqPrivate.1 (mem_inter.mp h).1
  have hqz : q ≠ z := by intro he; subst q; exact hMiss huz.1
  have hqr : q ≠ r := by intro he; subst q; exact hMiss hur.1
  have hqK : q ∈ K := by
    by_contra hn
    have hqC : q ∈ C := mem_erase.mpr ⟨huq.symm,mem_erase.mpr ⟨hqz,mem_erase.mpr
      ⟨hqv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hqH,hn⟩,hqR⟩⟩⟩⟩
    rw [hCeqr] at hqC
    exact hqr (mem_singleton.mp hqC)
  have hqw : q ≠ w := by intro he; subst q; exact hMiss hwu.1.symm
  have hqy : q ≠ y := by
    intro he; subst q
    let A := bareRow G y
    have haA : a ∈ A := (mem_sdiff.mp ha).1
    have hA9 : A.card = 9 := (bare_row_card y).trans hy9
    obtain ⟨b,hb⟩ := card_pos.mp (by rw [card_erase_of_mem haA,hA9]; decide : 0 < (A.erase a).card)
    exact hqPrivate.2.2 b (mem_of_mem_erase hb) (mem_erase.mp hb).1 (mem_filter.mp (mem_of_mem_erase hb)).2.1
  have hqT : q ∈ T := mem_inter.mpr ⟨hqK,hqH⟩
  have hq9 := hOther q hqT hqw
  obtain ⟨y',hy',hy'5,hOther6⟩ := thirteen_ten_selected_delta_five_unique_five_spoke_round4
    hG hNo14 hAlpha hLow hGrade hSpokes hWidth hw hw7 hOther hDelta
  have hyEq : y' = y := by
    by_contra hn
    have hyRest : y ∈ ((K ∩ H).erase w).erase y' := mem_erase.mpr ⟨Ne.symm hn,hy⟩
    have hh := hOther6 y hyRest
    omega
  subst y'
  have hqS : q ∈ ((K ∩ H).erase w).erase y := mem_erase.mpr ⟨hqy,mem_erase.mpr ⟨hqw,hqT⟩⟩
  have hq6 := hOther6 q hqS
  have hqSplit := bare_grade_spoke_split (G := G) (H := H) q
  let Q := H.filter (Bare G q)
  have hQ3 : Q.card = 3 := by
    change bareContacts G H q = 3
    omega
  have hQsub : Q ⊆ ({v,r} : Finset (Fin 67)) := by
    intro b hb
    have hbH := (mem_filter.mp hb).1
    have hqb := (mem_filter.mp hb).2
    by_cases hbK : b ∈ K
    · exact False.elim (hK hqK hbK hqb.1.ne hqb.1)
    by_cases hbR : b ∈ R
    · have hbA := (mem_inter.mp hbR).1
      have hba : b ≠ a := by intro he; subst b; exact (mem_sdiff.mp ha).2 hbH
      exact False.elim (hqPrivate.2.2 b hbA hba hqb.1)
    by_cases hbv : b = v
    · simp [hbv]
    by_cases hbz : b = z
    · have hzb : Bare G z q := flip_bare_five_mate_exclude (hbz ▸ hqb)
      have hqF : q ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hqT,hzb⟩
      have hh : 0 < bareContacts G T z := card_pos.mpr ⟨q,hqF⟩
      change bareContacts G T z = 0 at hzContact
      omega
    by_cases hbu : b = u
    · subst b; exact False.elim (hMiss hqb.1.symm)
    have hbC : b ∈ C := mem_erase.mpr ⟨hbu,mem_erase.mpr ⟨hbz,mem_erase.mpr
      ⟨hbv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbH,hbK⟩,hbR⟩⟩⟩⟩
    rw [hCeqr] at hbC
    have he := mem_singleton.mp hbC
    simp [he]
  have hQcap : Q.card ≤ 2 := by
    have hh := card_le_card hQsub
    have hc := card_insert_le v ({r} : Finset (Fin 67))
    simp only [card_singleton] at hc
    omega
  omega

#print axioms thirteen_ten_delta_five_private_mate_no_other_high_round4
end
end Erdos151.Order67.ElevenHighThirteen
