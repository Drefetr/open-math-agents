import Order67ThirteenHighNineGradeEightRetained

/-! No maximum nine-set at thirteen highs can contain a grade-eight bare eight-set. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- If `u` has bare degree eight, its bare eight-neighbourhood is contained in no
maximum nine-set avoiding `u`. -/
theorem thirteen_no_nine_containing_grade_eight_bare
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → u ∉ I →
      ¬ ((univ.filter (Bare G u)) ⊆ I) := by
  classical
  intro I hI hI9 huI hSub
  let S := I ∩ H
  let q := bareContacts G (I \ H) u
  have hOrdLow : ∀ v ∈ H,
      ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) :=
    fun v hv => grade_eight_ordinary_low_cap_thirteen hG hNo14 hH hAlpha
      hHigh hLow hSpokes hGrade hv
  have hRet := nine_retained_thirteen_budget hG hNo14 hH hAlpha hLow hGrade
    hOrdLow hI hI9 hu huI
  change S.card + q + 3 * bareContacts G I u ≤ 30 at hRet
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hSubA : A ⊆ I := by
    intro x hx
    exact hSub (by simpa [A] using hx)
  have hFilterSub : I.filter (Bare G u) = A := by
    ext x
    constructor
    · intro hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · intro hx
      exact mem_filter.mpr ⟨hSubA hx, (mem_filter.mp hx).2⟩
  have hr8 : bareContacts G I u = 8 := by
    change (I.filter (Bare G u)).card = 8
    rw [hFilterSub, hA8]
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  change q + bareContacts G S u = bareContacts G I u at hPart
  have hLe : bareContacts G S u ≤ S.card := by
    change (S.filter (Bare G u)).card ≤ S.card
    exact card_filter_le _ _
  omega

#print axioms thirteen_no_nine_containing_grade_eight_bare

end Erdos151.Order67.ElevenHighThirteen
