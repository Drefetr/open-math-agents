import Order67ThirteenHighTenJointBounds
import Order67ThirteenHighTenJointProjection
import Order67ThirteenHighTen445477Finite

/-! Lift the exact finite pair profiles back to the actual high set. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent)
open scoped Classical

def atlasCap445477 (i : Fin 13) : Nat := if i.val = 12 then 10 else 9

private theorem labeled_grade_bonus
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map e = H) (J : Finset (Fin 67)) :
    gradeBonus G H J =
      ∑ i ∈ selectedLabels e J, (bareDegree G (e i) - 5) := by
  unfold gradeBonus
  rw [← selectedLabels_map (J := J) hImage, sum_map]

private theorem enlargement_chain_zero_eq
    {G : SimpleGraph (Fin 67)} {I J : Finset (Fin 67)}
    (h : OrdinaryEnlargementChain G I J 0) : I = J := by
  cases h
  rfl

private theorem labeled_outside_excess_split
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (J : Finset (Fin 67)) (i : Fin 13) (hiJ : e i ∉ J)
    (hContacts : ((selectedLabels e J).filter (F.Adj i)).card = 3) :
    bareHighExcess G H J = excess F i (selectedLabels e J) + 1 := by
  classical
  let S := selectedLabels e J
  have hiS : i ∉ S := by
    intro h
    exact hiJ ((mem_filter.mp h).2)
  have hAll := labeled_bare_high_excess (G := G) (H := H) (e := e) (J := J) hImage hAdj
  change (∑ z ∈ Finset.univ \ S, ((S.filter (F.Adj z)).card - 2)) =
      bareHighExcess G H J at hAll
  have hSet : Finset.univ \ S = insert i (Finset.univ \ insert i S) := by
    ext z
    by_cases hzi : z = i <;> simp [hzi,hiS]
  have hDis : i ∉ Finset.univ \ insert i S := by simp
  rw [hSet, sum_insert hDis] at hAll
  have hCenter : (S.filter (F.Adj i)).card - 2 = 1 := by rw [hContacts]
  change (S.filter (F.Adj i)).card - 2 + excess F i S = bareHighExcess G H J at hAll
  rw [hCenter] at hAll
  simpa [Nat.add_comm] using hAll.symm

theorem grade_nine_bare_row_not_local
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hiH : e i ∈ H) (hiGrade : bareDegree G (e i) = 9)
    (hRowCard : (highNeighbors F i).card = 3)
    (hRowCap : (∑ j ∈ highNeighbors F i, atlasCap445477 j) ≤ 28)
    (hCap : ∀ j, bareDegree G (e j) ≤ atlasCap445477 j) :
    ¬ OrdinaryLocal G (bareRow G (e i)) := by
  classical
  let x := e i
  let I := bareRow G x
  have hxI : x ∉ I := by
    intro hx
    exact (mem_filter.mp hx).2.1.ne rfl
  have hIind : G.IsIndepSet I := bare_row_independent x
  have hIcard : I.card = 9 := (bare_row_card (G := G) x).trans hiGrade
  have hRoot : x ∈ H \ I := mem_sdiff.mpr ⟨hiH,hxI⟩
  have hLabels : selectedLabels e I = highNeighbors F i := by
    ext j
    simp only [selectedLabels, highNeighbors, mem_filter, mem_univ, true_and]
    change (e j ∈ I) ↔ F.Adj i j
    simp only [I, x, bareRow, mem_filter, mem_univ, true_and]
    exact (hAdj i j).symm
  have hIHighCard : (I ∩ H).card = 3 := by
    have h := labeled_selected_shape (F := F) hImage hAdj hIind
    rw [hLabels] at h
    exact h.2.symm.trans hRowCard
  have hRootHigh : bareContacts G H x = 3 := by
    have h := labeled_contacts (G := G) (e := e) hAdj (Finset.univ) i
    rw [hImage] at h
    simpa [highNeighbors, x] using h.symm.trans hRowCard
  have hIHighSet : (I ∩ H).filter (Bare G x) = H.filter (Bare G x) := by
    ext y
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨⟨hyI,hyH⟩,hyB⟩
      exact ⟨hyH,hyB⟩
    · rintro ⟨hyH,hyB⟩
      exact ⟨⟨mem_filter.mpr ⟨mem_univ _, hyB⟩,hyH⟩,hyB⟩
  have hIHighContacts : bareContacts G (I ∩ H) x = 3 := by
    unfold bareContacts
    rw [hIHighSet]
    exact hRootHigh
  have hBareRoot : bareContacts G I x = 9 := by
    unfold bareContacts
    have hFilter : I.filter (Bare G x) = I := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp hy).2
    rw [hFilter,hIcard]
  intro hLocal
  have hFloor : 5 * I.card + 7 ≤ effective G I :=
    (local_nine_or_ten_floors ctx hIind hLocal).1 hIcard
  have hRootEx : 1 ≤ bareHighExcess G H I := by
    have hSingle := single_le_sum (s := H \ I)
      (f := fun y => bareContacts G (I ∩ H) y - 2)
      (fun _ _ => Nat.zero_le _) hRoot
    change bareContacts G (I ∩ H) x - 2 ≤ bareHighExcess G H I at hSingle
    rw [hIHighContacts] at hSingle
    exact hSingle
  have hRaw := raw_joint_root ctx hHigh hIind hRoot hFloor (by rw [hBareRoot])
  rw [show max 2 (bareContacts G (I ∩ H) x) = 3 by rw [hIHighContacts]; omega] at hRaw
  have hBonus : 14 ≤ gradeBonus G H I := by omega
  let S := selectedLabels e I
  have hBonusLabels : gradeBonus G H I =
      ∑ j ∈ S, (bareDegree G (e j) - 5) := by
    simpa [S] using labeled_grade_bonus (G := G) hImage I
  have hDegreeEq : gradeBonus G H I + 5 * S.card =
      ∑ j ∈ S, bareDegree G (e j) := by
    rw [hBonusLabels]
    calc
      _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (hHigh (e j) (by
          rw [← hImage]
          exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  have hSumLower : 29 ≤ ∑ j ∈ S, bareDegree G (e j) := by
    have hSCard : S.card = 3 := by
      change (selectedLabels e I).card = 3
      rw [hLabels]
      exact hRowCard
    rw [hSCard] at hDegreeEq
    omega
  have hSumUpper : (∑ j ∈ S, bareDegree G (e j)) ≤ 28 := by
    change (∑ j ∈ selectedLabels e I, bareDegree G (e j)) ≤ 28
    rw [hLabels]
    exact (sum_le_sum (fun j _ => hCap j)).trans hRowCap
  omega

theorem grade_nine_actual_local_ten_endpoint
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hiH : e i ∈ H) (hiGrade : bareDegree G (e i) = 9)
    (hRowCard : (highNeighbors F i).card = 3)
    (hRowCap : (∑ j ∈ highNeighbors F i, atlasCap445477 j) ≤ 28)
    (hCap : ∀ j, bareDegree G (e j) ≤ atlasCap445477 j)
    (hCapBudget : ∀ S : Finset (Fin 13),
      (∑ j ∈ S, atlasCap445477 j) ≤ 9 * S.card + 1) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e i ∉ J ∧ 8 ≤ bareContacts G J (e i) ∧
      bareContacts G H (e i) = 3 ∧ bareContacts G (J ∩ H) (e i) = 3 ∧
      (J ∩ H).card = 5 := by
  classical
  let x := e i
  have hxNotLocal := grade_nine_bare_row_not_local ctx hH hAlpha hHigh hImage hAdj i hiH hiGrade
    hRowCard hRowCap hCap
  obtain ⟨J,u,hJ,hLocal,hChain,hxJ,hOrder,hSize,hBare,hCross,hWidth,_⟩ :=
    actual_bare_probe (ctx := ctx) hAlpha (by rw [hiGrade]; omega)
  have hRootHigh : bareContacts G H x = 3 := by
    have h := labeled_contacts (G := G) (e := e) hAdj (Finset.univ) i
    rw [hImage] at h
    simpa [highNeighbors,x] using h.symm.trans hRowCard
  have hRoot : x ∈ H \ J := mem_sdiff.mpr ⟨hiH,hxJ⟩
  have hOrder9False : J.card ≠ 9 := by
    intro h9
    rw [hiGrade] at hSize
    have hu0 : u = 0 := by omega
    subst u
    have hSame : bareRow G x = J := enlargement_chain_zero_eq hChain
    have hLocalRow : OrdinaryLocal G (bareRow G (e i)) := by
      simpa [hSame,x] using hLocal
    exact hxNotLocal hLocalRow
  have hOrderTen : J.card = 10 := by
    rcases hOrder with h9 | h10
    · exact False.elim (hOrder9False h9)
    · exact h10
  have hRootFloor : 5 * J.card + 13 ≤ effective G J :=
    (local_nine_or_ten_floors ctx hJ hLocal).2 hOrderTen
  have huOne : u = 1 := by rw [hiGrade] at hSize; omega
  have hBare' : 9 ≤ bareContacts G J x + u := by simpa [x,hiGrade] using hBare
  have hBareJ : 8 ≤ bareContacts G J x := by rw [huOne] at hBare'; omega
  let t := bareContacts G (J ∩ H) x
  have htLower : 2 ≤ t := by
    have h := hCross
    change bareContacts G H x ≤ t + u at h
    rw [hRootHigh,huOne] at h
    omega
  have htUpper : t ≤ 3 := by
    have hSub : (J ∩ H).filter (Bare G x) ⊆ H.filter (Bare G x) := by
      intro y hy
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩
    have h := card_le_card hSub
    change t ≤ bareContacts G H x at h
    rw [hRootHigh] at h
    exact h
  let S := selectedLabels e J
  have hSshape := labeled_selected_shape (F := F) hImage hAdj hJ
  have hScard : S.card = (J ∩ H).card := by simpa [S] using hSshape.2
  have hSWidth : S.card ≤ t + 2 := by
    have h := hWidth
    change (J ∩ H).card ≤ t + 2 * u at h
    rw [huOne] at h
    rw [hScard]
    exact h
  have hRootEx : (t = 3 → 1 ≤ bareHighExcess G H J) := by
    intro ht3
    have hSingle := single_le_sum (s := H \ J)
      (f := fun y => bareContacts G (J ∩ H) y - 2)
      (fun _ _ => Nat.zero_le _) hRoot
    change t - 2 ≤ bareHighExcess G H J at hSingle
    rw [ht3] at hSingle
    exact hSingle
  have hBonus : 19 ≤ gradeBonus G H J := by
    by_cases ht3 : t = 3
    · have hRaw := raw_joint_root ctx hHigh hJ hRoot hRootFloor hBareJ
      rw [show max 2 t = 3 by rw [ht3]; omega] at hRaw
      have hE := hRootEx ht3
      omega
    · have ht2 : t = 2 := by omega
      have hRaw := raw_joint_root ctx hHigh hJ hRoot hRootFloor hBareJ
      rw [show max 2 t = 2 by rw [ht2]; omega] at hRaw
      omega
  have hDegreeLower : 5 * S.card + gradeBonus G H J ≤
      ∑ j ∈ S, bareDegree G (e j) := by
    have hBonusLabels : gradeBonus G H J =
        ∑ j ∈ S, (bareDegree G (e j) - 5) := by
      simpa [S] using labeled_grade_bonus (G := G) hImage J
    have hEq : gradeBonus G H J + 5 * S.card =
        ∑ j ∈ S, bareDegree G (e j) := by
      rw [hBonusLabels]
      calc
        _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : Nat) := by simp [Nat.mul_comm]
        _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
        _ = _ := by
          apply sum_congr rfl
          intro j hj
          exact Nat.sub_add_cancel (hHigh (e j) (by
            rw [← hImage]
            exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
    exact le_of_eq ((Nat.add_comm _ _).trans hEq)
  have hDegreeUpper : (∑ j ∈ S, bareDegree G (e j)) ≤
      ∑ j ∈ S, atlasCap445477 j := sum_le_sum (fun j _ => hCap j)
  have hCardLower : 5 ≤ S.card := by
    by_contra hlt
    have hSmall : S.card ≤ 4 := by omega
    have hCapS := hCapBudget S
    omega
  have hSCard : S.card = 5 := by omega
  have ht3 : t = 3 := by omega
  have hJHCard : (J ∩ H).card = 5 := by rw [← hScard]; exact hSCard
  refine ⟨J,hJ,hLocal,hOrderTen,hxJ,?_,?_,?_,hJHCard⟩
  · rw [hiGrade] at hBare
    omega
  · exact hRootHigh
  · simpa [t] using ht3

theorem endpoint_selected_support_and_caps
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (targetPair targetSupport : Finset (Fin 13))
    (hRowCard : (highNeighbors F i).card = 3)
    (hRootInH : e i ∈ H) (hiJ : e i ∉ J)
    (hRootH : bareContacts G H (e i) = 3)
    (hRetained : bareContacts G (J ∩ H) (e i) = 3)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJcard : J.card = 10)
    (hBareRoot : 8 ≤ bareContacts G J (e i))
    (hWide : (J ∩ H).card ≤ 5)
    (hOutside : excess F i (selectedLabels e J) ≤ 2)
    (hCap : ∀ j, bareDegree G (e j) ≤ atlasCap445477 j)
    (hCapBudget : ∀ S : Finset (Fin 13),
      (∑ j ∈ S, atlasCap445477 j) ≤ 9 * S.card + 1)
    (hProfile : ∀ a b : Fin 13,
      a ∈ pairPool F i → b ∈ pairPool F i → a ≠ b → ¬ F.Adj a b →
      excess F i (selectedLabels e J) ≤ 2 →
      44 + excess F i (selectedLabels e J) ≤
        (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors F i ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = targetPair)
    (hTarget : highNeighbors F i ∪ targetPair = targetSupport)
    (hTargetCap : (∑ j ∈ targetSupport, atlasCap445477 j) =
      44 + excess F i targetSupport) :
    selectedLabels e J = targetSupport ∧
      ∀ j ∈ targetSupport, bareDegree G (e j) = atlasCap445477 j := by
  classical
  let S := selectedLabels e J
  let U := highNeighbors F i
  have hUcard : U.card = 3 := by simpa [U] using hRowCard
  have hSshape := labeled_selected_shape (F := F) hImage hAdj hJ
  have hSind : AtlasIndependentMask F S := by simpa [S] using hSshape.1
  have hScard : S.card = (J ∩ H).card := by simpa [S] using hSshape.2
  have hSUContacts : (S.filter (F.Adj i)).card = 3 := by
    have hC := labeled_contacts (G := G) (e := e) hAdj S i
    have hMap := selectedLabels_map (J := J) hImage
    change (S.filter (F.Adj i)).card = bareContacts G (S.map e) (e i) at hC
    rw [hMap] at hC
    rw [hRetained] at hC
    exact hC
  have hUSub : U ⊆ S := by
    have hEq : U.filter (fun j => j ∈ S) = S.filter (F.Adj i) := by
      ext j
      simp only [mem_filter, U, highNeighbors, mem_univ, true_and]
      constructor
      · rintro ⟨hAdjij,hjS⟩
        exact ⟨hjS,hAdjij⟩
      · rintro ⟨hjS,hAdjij⟩
        exact ⟨hAdjij,hjS⟩
    have hCard : (U.filter (fun j => j ∈ S)).card = U.card := by
      rw [hEq,hSUContacts,hUcard]
    have hFilterEq : U.filter (fun j => j ∈ S) = U :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hCard])
    intro j hj
    have hj' : j ∈ U.filter (fun k => k ∈ S) := by rw [hFilterEq]; exact hj
    exact (mem_filter.mp hj').2
  have hSCard : S.card = 5 := by
    have hScardJ : S.card = (J ∩ H).card := hScard
    rw [hScardJ]
    exact le_antisymm hWide (by
      by_contra hlt
      have hSmall : (J ∩ H).card ≤ 4 := by omega
      have hRoot : e i ∈ H \ J := mem_sdiff.mpr ⟨hRootInH,hiJ⟩
      have hFloor : 63 ≤ effective G J := by
        have hF := (local_nine_or_ten_floors ctx hJ hLocal).2 hJcard
        omega
      have hRootEx : 1 ≤ bareHighExcess G H J := by
        have hSingle := single_le_sum (s := H \ J)
          (f := fun y => bareContacts G (J ∩ H) y - 2)
          (fun _ _ => Nat.zero_le _) hRoot
        change bareContacts G (J ∩ H) (e i) - 2 ≤ bareHighExcess G H J at hSingle
        rw [hRetained] at hSingle
        exact hSingle
      have hFloorRaw : 5 * J.card + 13 ≤ effective G J := by
        exact (local_nine_or_ten_floors ctx hJ hLocal).2 hJcard
      have hRaw := raw_joint_root ctx hHigh hJ hRoot hFloorRaw hBareRoot
      rw [show max 2 (bareContacts G (J ∩ H) (e i)) = 3 by rw [hRetained]; omega] at hRaw
      have hBonus : 19 ≤ gradeBonus G H J := by omega
      have hBonusLabels : gradeBonus G H J =
          ∑ j ∈ S, (bareDegree G (e j) - 5) := by
        simpa [S] using labeled_grade_bonus (G := G) hImage J
      have hDegreeLower : 5 * S.card + gradeBonus G H J ≤
          ∑ j ∈ S, bareDegree G (e j) := by
        have hEq : gradeBonus G H J + 5 * S.card =
            ∑ j ∈ S, bareDegree G (e j) := by
          rw [hBonusLabels]
          calc
            _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : Nat) := by simp [Nat.mul_comm]
            _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
            _ = _ := by
              apply sum_congr rfl
              intro j hj
              exact Nat.sub_add_cancel (hHigh (e j) (by
                rw [← hImage]
                exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
        omega
      have hCapSum := hCapBudget S
      have hDegreeUpper : (∑ j ∈ S, bareDegree G (e j)) ≤
          ∑ j ∈ S, atlasCap445477 j := sum_le_sum (fun j _ => hCap j)
      have hSsmall : S.card ≤ 4 := by omega
      omega)
  have hDiffCard : (S \ U).card = 2 := by
    rw [card_sdiff_of_subset hUSub, hSCard, hUcard]
  obtain ⟨a,b,hab,hPair⟩ := card_eq_two.mp hDiffCard
  have haDiff : a ∈ S \ U := by rw [hPair]; simp
  have hbDiff : b ∈ S \ U := by rw [hPair]; simp
  have haS : a ∈ S := (mem_sdiff.mp haDiff).1
  have hbS : b ∈ S := (mem_sdiff.mp hbDiff).1
  have haU : a ∉ U := (mem_sdiff.mp haDiff).2
  have hbU : b ∉ U := (mem_sdiff.mp hbDiff).2
  have hiS : i ∉ S := by
    intro h
    have : e i ∈ J := by simpa [S, selectedLabels] using h
    exact hiJ this
  have hPairPoolA : a ∈ pairPool F i := by
    rw [pairPool]
    simp only [mem_sdiff, mem_univ, true_and]
    intro hbad
    rcases mem_insert.mp hbad with heq | hbad
    · exact hiS (heq ▸ haS)
    · rcases mem_union.mp hbad with haU' | haN
      · exact haU haU'
      · obtain ⟨z,hzU,hza⟩ := mem_biUnion.mp haN
        have hza' : F.Adj z a := by simpa [highNeighbors] using hza
        exact hSind z (hUSub hzU) a haS hza'
  have hPairPoolB : b ∈ pairPool F i := by
    rw [pairPool]
    simp only [mem_sdiff, mem_univ, true_and]
    intro hbad
    rcases mem_insert.mp hbad with heq | hbad
    · exact hiS (heq ▸ hbS)
    · rcases mem_union.mp hbad with hbU' | hbN
      · exact hbU hbU'
      · obtain ⟨z,hzU,hzb⟩ := mem_biUnion.mp hbN
        have hzb' : F.Adj z b := by simpa [highNeighbors] using hzb
        exact hSind z (hUSub hzU) b hbS hzb'
  have hNoEdge : ¬ F.Adj a b := fun h => hSind a haS b hbS h
  have hSdecomp : S = U ∪ (S \ U) := by
    ext z
    constructor
    · intro hz
      by_cases hzU : z ∈ U
      · exact mem_union.mpr (Or.inl hzU)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hz,hzU⟩))
    · intro hz
      rcases mem_union.mp hz with hzU | hzDiff
      · exact hUSub hzU
      · exact (mem_sdiff.mp hzDiff).1
  have hSrepr : S = U ∪ insert a ({b} : Finset (Fin 13)) := by rw [hSdecomp,hPair]
  have hRoot : e i ∈ H \ J := mem_sdiff.mpr ⟨hRootInH,hiJ⟩
  have hFloorRaw : 5 * J.card + 13 ≤ effective G J :=
    (local_nine_or_ten_floors ctx hJ hLocal).2 hJcard
  have hRawForPair := raw_joint_root ctx hHigh hJ hRoot hFloorRaw hBareRoot
  rw [show max 2 (bareContacts G (J ∩ H) (e i)) = 3 by rw [hRetained]; omega] at hRawForPair
  have hExSplitForPair := labeled_outside_excess_split hImage hAdj J i hiJ hSUContacts
  have hTotalExcessForPair : bareHighExcess G H J =
      excess F i (selectedLabels e J) + 1 := by rw [hExSplitForPair]
  have hBonusLowerForPair : 18 + bareHighExcess G H J ≤ gradeBonus G H J := by
    have hFloorRel : 13 + bareHighExcess G H J + (8 - 3) ≤ gradeBonus G H J := by omega
    omega
  have hBonusLabelsForPair : gradeBonus G H J =
      ∑ j ∈ S, (bareDegree G (e j) - 5) := by
    simpa [S] using labeled_grade_bonus (G := G) hImage J
  have hDegreeEqForPair : gradeBonus G H J + 5 * S.card =
      ∑ j ∈ S, bareDegree G (e j) := by
    rw [hBonusLabelsForPair]
    calc
      _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (hHigh (e j) (by
          rw [← hImage]
          exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  have hDegreeLowerForPair : 44 + excess F i (selectedLabels e J) ≤
      ∑ j ∈ S, bareDegree G (e j) := by
    rw [hSCard] at hDegreeEqForPair
    omega
  have hDegreeUpperForPair : (∑ j ∈ S, bareDegree G (e j)) ≤
      (∑ j ∈ S, atlasCap445477 j) := sum_le_sum (fun j _ => hCap j)
  have hCapLowerForPair : 44 + excess F i (selectedLabels e J) ≤
      (∑ j ∈ selectedLabels e J, atlasCap445477 j) := by
    simpa [S] using hDegreeLowerForPair.trans hDegreeUpperForPair
  have hPairResult := hProfile a b hPairPoolA hPairPoolB hab hNoEdge
    (by simpa [S] using hOutside) (by simpa using hCapLowerForPair) hSrepr
  have hSelected : S = targetSupport := by rw [hSrepr,hPairResult,hTarget]
  have hOutsideEq : excess F i S = excess F i targetSupport := by simpa [hSelected,S]
  have hExSplit := labeled_outside_excess_split hImage hAdj J i hiJ hSUContacts
  have hTotalExcess : bareHighExcess G H J = excess F i targetSupport + 1 := by
    rw [hExSplit,hOutsideEq]
  have hRoot : e i ∈ H \ J := mem_sdiff.mpr ⟨hRootInH,hiJ⟩
  have hFloor : 63 ≤ effective G J := by
    have hF := (local_nine_or_ten_floors ctx hJ hLocal).2 hJcard
    omega
  have hRootEx : 1 ≤ bareHighExcess G H J := by
    have hSingle := single_le_sum (s := H \ J)
      (f := fun y => bareContacts G (J ∩ H) y - 2)
      (fun _ _ => Nat.zero_le _) hRoot
    change bareContacts G (J ∩ H) (e i) - 2 ≤ bareHighExcess G H J at hSingle
    rw [hRetained] at hSingle
    exact hSingle
  have hFloorRaw : 5 * J.card + 13 ≤ effective G J := by
    exact (local_nine_or_ten_floors ctx hJ hLocal).2 hJcard
  have hRaw := raw_joint_root ctx hHigh hJ hRoot hFloorRaw hBareRoot
  rw [show max 2 (bareContacts G (J ∩ H) (e i)) = 3 by rw [hRetained]; omega] at hRaw
  have hBonusLower : 18 + bareHighExcess G H J ≤ gradeBonus G H J := by
    have hFloorRel : 13 + bareHighExcess G H J + (8 - 3) ≤ gradeBonus G H J := by omega
    omega
  have hBonusLabels : gradeBonus G H J =
      ∑ j ∈ S, (bareDegree G (e j) - 5) := by
    simpa [S] using labeled_grade_bonus (G := G) hImage J
  have hDegreeEq : gradeBonus G H J + 5 * S.card =
      ∑ j ∈ S, bareDegree G (e j) := by
    rw [hBonusLabels]
    calc
      _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (hHigh (e j) (by
          rw [← hImage]
          exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  have hDegreeLower : 44 + excess F i targetSupport ≤
      ∑ j ∈ S, bareDegree G (e j) := by
    rw [hSCard] at hDegreeEq
    omega
  have hTargetCapS : (∑ j ∈ S, atlasCap445477 j) =
      44 + excess F i targetSupport := by
    rw [hSelected]
    exact hTargetCap
  have hDegreeUpper : (∑ j ∈ S, bareDegree G (e j)) ≤
      ∑ j ∈ S, atlasCap445477 j := sum_le_sum (fun j _ => hCap j)
  have hDegreeEqCap : (∑ j ∈ S, bareDegree G (e j)) =
      ∑ j ∈ S, atlasCap445477 j := by omega
  have hPoint (j : Fin 13) (hj : j ∈ S) :
      bareDegree G (e j) = atlasCap445477 j := by
    by_contra hne
    have hjCap := hCap j
    have hlt : bareDegree G (e j) < atlasCap445477 j := by omega
    have hOther := sum_le_sum (s := S.erase j)
      (fun k _ => hCap k)
    have hDsum := sum_erase_add S (fun k => bareDegree G (e k)) hj
    have hCsum := sum_erase_add S (fun k => atlasCap445477 k) hj
    rw [← hDsum] at hDegreeEqCap
    rw [← hCsum] at hTargetCapS
    omega
  refine ⟨by simpa [S] using hSelected, ?_⟩
  intro j hj
  apply hPoint j
  rw [hSelected]
  exact hj

theorem grade_nine_graph_selected_support
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hiH : e i ∈ H) (hiGrade : bareDegree G (e i) = 9)
    (targetPair targetSupport : Finset (Fin 13))
    (hRowCard : (highNeighbors F i).card = 3)
    (hRowCap : (∑ j ∈ highNeighbors F i, atlasCap445477 j) ≤ 28)
    (hCap : ∀ j, bareDegree G (e j) ≤ atlasCap445477 j)
    (hCapBudget : ∀ S : Finset (Fin 13),
      (∑ j ∈ S, atlasCap445477 j) ≤ 9 * S.card + 1)
    (hProfile : ∀ J : Finset (Fin 67), ∀ a b : Fin 13,
      a ∈ pairPool F i → b ∈ pairPool F i → a ≠ b → ¬ F.Adj a b →
      excess F i (selectedLabels e J) ≤ 2 →
      44 + excess F i (selectedLabels e J) ≤
        (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors F i ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = targetPair)
    (hTarget : highNeighbors F i ∪ targetPair = targetSupport)
    (hTargetCap : (∑ j ∈ targetSupport, atlasCap445477 j) =
      44 + excess F i targetSupport) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e i ∉ J ∧ selectedLabels e J = targetSupport ∧
      ∀ j ∈ targetSupport, bareDegree G (e j) = atlasCap445477 j := by
  classical
  obtain ⟨J,hJ,hLocal,hJcard,hiJ,hBareJ,hRootH,hRetained,hJHCard⟩ :=
    grade_nine_actual_local_ten_endpoint ctx hH hAlpha hHigh hImage hAdj i hiH hiGrade
      hRowCard hRowCap hCap hCapBudget
  have hSshape := labeled_selected_shape (F := F) hImage hAdj hJ
  let S := selectedLabels e J
  have hScard : S.card = (J ∩ H).card := by simpa [S] using hSshape.2
  have hFloor : 5 * J.card + 13 ≤ effective G J :=
    (local_nine_or_ten_floors ctx hJ hLocal).2 hJcard
  have hRoot : e i ∈ H \ J := mem_sdiff.mpr ⟨hiH,hiJ⟩
  have hRaw := raw_joint_root ctx hHigh hJ hRoot hFloor hBareJ
  rw [show max 2 (bareContacts G (J ∩ H) (e i)) = 3 by rw [hRetained]; omega] at hRaw
  have hDegreeEq : gradeBonus G H J + 5 * S.card =
      ∑ j ∈ S, bareDegree G (e j) := by
    have hBonusLabels : gradeBonus G H J =
        ∑ j ∈ S, (bareDegree G (e j) - 5) := by
      simpa [S] using labeled_grade_bonus (G := G) hImage J
    rw [hBonusLabels]
    calc
      _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (hHigh (e j) (by
          rw [← hImage]
          exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  have hDegreeUpper : (∑ j ∈ S, bareDegree G (e j)) ≤
      ∑ j ∈ S, atlasCap445477 j := sum_le_sum (fun j _ => hCap j)
  have hCapSum : (∑ j ∈ S, atlasCap445477 j) ≤ 46 := by
    have h := hCapBudget S
    rw [hScard,hJHCard] at h
    omega
  have hTotalUpper : bareHighExcess G H J ≤ 3 := by
    have hBonusLower : 43 + bareHighExcess G H J ≤
        ∑ j ∈ S, bareDegree G (e j) := by
      rw [hScard,hJHCard] at hDegreeEq
      omega
    omega
  have hOutsideSplit := labeled_outside_excess_split hImage hAdj J i hiJ (by
    have h := labeled_contacts (G := G) (e := e) hAdj S i
    have hMap := selectedLabels_map (J := J) hImage
    change (S.filter (F.Adj i)).card = bareContacts G (S.map e) (e i) at h
    rw [hMap,hRetained] at h
    exact h)
  have hOutsideLabels : excess F i (selectedLabels e J) ≤ 2 := by
    rw [hOutsideSplit] at hTotalUpper
    omega
  have hOutside : excess F i S ≤ 2 := by simpa [S] using hOutsideLabels
  have hWide : (J ∩ H).card ≤ 5 := by rw [hJHCard]
  have hResult := endpoint_selected_support_and_caps ctx hAlpha hHigh hImage hAdj i
    targetPair targetSupport hRowCard hiH hiJ hRootH hRetained hJ hLocal hJcard hBareJ
    hWide hOutside hCap hCapBudget (hProfile J) hTarget hTargetCap
  refine ⟨J,hJ,hLocal,hJcard,hiJ,?_,?_⟩
  · exact hResult.1
  · exact hResult.2

end Erdos151.Order67.RankTenJoint
