import Order67ThirteenHighTenSelectedMateDeltaFiveNinePrivateFullRound4
/-! The unique grade-nine replacement is an actual full omitted high column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_added_nine_is_full_column_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a x q : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) (ha : a ∈ bareRow G y \ H)
    (hxH : x ∈ H) (hqH : q ∈ H) (hxv : x ≠ v) (hqv : q ≠ v)
    (hx : OrdinaryPrivateAt G (bareRow G y) a x)
    (hq : OrdinaryPrivateAt G (bareRow G y) a q)
    (hPair : (bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
      (bareDegree G x = 9 ∧ bareDegree G q = 8)) :
    ∃ p, (p = x ∨ p = q) ∧ bareDegree G p = 9 ∧
      p ∈ (((H \ K).erase v).erase z).erase u ∧
      bareContacts G (K ∩ H) p = 2 ∧ bareContacts G (K \ H) p = 0 := by
  rcases hPair with hX | hQ
  · have hFull := thirteen_ten_delta_five_grade_nine_private_is_full_column_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY ha hqH hX.2 hqv hq
    exact ⟨q,Or.inr rfl,hX.2,hFull.1,hFull.2.1,hFull.2.2⟩
  · have hFull := thirteen_ten_delta_five_grade_nine_private_is_full_column_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY ha hxH hQ.1 hxv hx
    exact ⟨x,Or.inl rfl,hQ.1,hFull.1,hFull.2.1,hFull.2.2⟩

#print axioms thirteen_ten_delta_five_added_nine_is_full_column_round4
end
end Erdos151.Order67.ElevenHighThirteen
