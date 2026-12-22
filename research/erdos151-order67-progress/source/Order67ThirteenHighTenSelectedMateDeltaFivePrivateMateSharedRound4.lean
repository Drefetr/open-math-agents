import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorSpecialGradeEightRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootNeighborsRound4
/-! If the deficient mate is the private replacement, it is the shared mate of both marks. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_five_shared {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_private_mate_shared_by_marks_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hu8 : bareDegree G u = 8) (huDegree : 11 ≤ G.degree u)
    (hy : y ∈ (K ∩ H).erase w) (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) (ha : a ∈ bareRow G y \ H)
    (huPrivate : OrdinaryPrivateAt G (bareRow G y) a u) :
    Bare G u z ∧ bareDegree G z = 8 ∧ spokes G H u = 5 ∧
      ∃ r ∈ H \ K, r ≠ v ∧ r ≠ z ∧ r ≠ u ∧ r ∉ bareRow G y ∧ Bare G u r := by
  let T := K ∩ H
  let R := bareRow G y ∩ H
  let O := H \ K
  let B := H.filter (Bare G u)
  have hyT := mem_of_mem_erase hy
  have hvH := (mem_sdiff.mp hv).1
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
  have hzw : z ≠ w := by intro he; subst z; exact hzK (mem_inter.mp hw).1
  have hR4 : R.card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change R.card + spokes G H y = bareDegree G y at hh
    omega
  have hRsub : R ⊆ O := by
    intro r hr
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hyr := (mem_filter.mp hrA).2
    have hrK : r ∉ K := by
      intro hrK
      exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
    exact mem_sdiff.mpr ⟨hrH,hrK⟩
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
    have hvA := (mem_inter.mp hvR).1
    exact hNoVY (mem_filter.mp hvA).2.1.symm
  have huR : u ∉ R := fun h => huPrivate.1 (mem_inter.mp h).1
  have hzR : z ∉ R := by
    intro hzR
    have hyz := (mem_filter.mp (mem_inter.mp hzR).1).2
    have hzy := bare_flip_five_shared hyz
    have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,hzy⟩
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
  have hu5 := thirteen_ten_selected_mate_bare_eight_spokes_le_five_round4
    hG hNo14 hAlpha hLow hH hSpokes hGrade huH (mem_inter.mp hw).2 huDegree hu8 (bare_flip_five_shared hwu)
  have huSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hB3 : 3 ≤ B.card := by
    change 3 ≤ bareContacts G H u
    omega
  let P := T.filter (Bare G u)
  have hP1 : P.card = 1 := huContact
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,bare_flip_five_shared hwu⟩
  obtain ⟨hRootSelected,_⟩ := thirteen_ten_grade_nine_root_high_neighbors_selected_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 hvK hv9 hv6 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hClass (r : Fin 67) (hrB : r ∈ B) : r = w ∨ r = z ∨ r ∈ C := by
    have hrH := (mem_filter.mp hrB).1
    have hur := (mem_filter.mp hrB).2
    by_cases hrK : r ∈ K
    · have hrP : r ∈ P := mem_filter.mpr ⟨mem_inter.mpr ⟨hrK,hrH⟩,hur⟩
      have hpone : P.card ≤ 1 := by omega
      exact Or.inl (card_le_one.mp hpone r hrP w hwP)
    · by_cases hrz : r = z
      · exact Or.inr (Or.inl hrz)
      have hrR : r ∉ R := by
        intro hrR
        have hrA := (mem_inter.mp hrR).1
        have hra : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
        exact huPrivate.2.2 r hrA hra hur.1
      have hrv : r ≠ v := by
        intro he; subst r
        have huK' := hRootSelected u huH hur.1.symm
        exact huK huK'
      have hru : r ≠ u := hur.1.ne.symm
      exact Or.inr (Or.inr (mem_erase.mpr ⟨hru,mem_erase.mpr ⟨hrz,mem_erase.mpr
        ⟨hrv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hrH,hrK⟩,hrR⟩⟩⟩⟩))
  have hBsub : B ⊆ insert w (insert z C) := by
    intro r hr
    rcases hClass r hr with he | he | he
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl he)))
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr he)))
  have hB3upper : B.card ≤ 3 := by
    have hh := card_le_card hBsub
    have h1 := card_insert_le w (insert z C)
    have h2 := card_insert_le z C
    omega
  have hBexact : B.card = 3 := by omega
  have huz : Bare G u z := by
    by_contra hn
    have hSub : B ⊆ insert w C := by
      intro r hr
      rcases hClass r hr with he | he | he
      · exact mem_insert.mpr (Or.inl he)
      · subst r; exact False.elim (hn (mem_filter.mp hr).2)
      · exact mem_insert.mpr (Or.inr he)
    have hh := card_le_card hSub
    have hc := card_insert_le w C
    omega
  have hz8 : bareDegree G z = 8 := by
    have hzCap := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade hzH hz7
    have hZu : Bare G z u := bare_flip_five_shared huz
    have huF : u ∈ H.filter (Bare G z) := mem_filter.mpr ⟨huH,hZu⟩
    have hPos : 0 < bareContacts G H z := card_pos.mpr ⟨u,huF⟩
    have hh := bare_grade_spoke_split (G := G) (H := H) z
    omega
  have huExact5 : spokes G H u = 5 := by
    change bareContacts G H u = 3 at hBexact
    omega
  have hwB : w ∈ B := mem_filter.mpr ⟨(mem_inter.mp hw).2,bare_flip_five_shared hwu⟩
  have hzB : z ∈ B := mem_filter.mpr ⟨hzH,huz⟩
  have hzBw : z ∈ B.erase w := mem_erase.mpr ⟨hzw,hzB⟩
  have hRemPos : 0 < ((B.erase w).erase z).card := by
    rw [card_erase_of_mem hzBw,card_erase_of_mem hwB,hBexact]
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hRemPos
  have hrz := (mem_erase.mp hr).1
  have hrBw := (mem_erase.mp hr).2
  have hrw := (mem_erase.mp hrBw).1
  have hrB := (mem_erase.mp hrBw).2
  have hrC : r ∈ C := by
    rcases hClass r hrB with he | he | he
    · exact False.elim (hrw he)
    · exact False.elim (hrz he)
    · exact he
  have hrCzv := (mem_erase.mp hrC).2
  have hrCv := (mem_erase.mp hrCzv).2
  have hrOR := (mem_erase.mp hrCv).2
  have hrO := (mem_sdiff.mp hrOR).1
  have hrNotR := (mem_sdiff.mp hrOR).2
  have hrH := (mem_filter.mp hrB).1
  have hrNotA : r ∉ bareRow G y := by
    intro hrA
    exact hrNotR (mem_inter.mpr ⟨hrA,hrH⟩)
  exact ⟨huz,hz8,huExact5,r,hrO,(mem_erase.mp hrCv).1,(mem_erase.mp hrCzv).1,
    (mem_erase.mp hrC).1,hrNotA,(mem_filter.mp hrB).2⟩

#print axioms thirteen_ten_delta_five_private_mate_shared_by_marks_round4
end
end Erdos151.Order67.ElevenHighThirteen
