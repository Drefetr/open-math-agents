import Order67ElevenHighNineGradeEightBudget

/-! Low non-bare neighbour bounds for a grade-seven high. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- With at most three low bare spokes, a grade-seven high has at most five
low non-bare neighbours. -/
theorem grade_seven_low_extras_le_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu7 : bareDegree G u = 7) (hc : spokes G H u ≤ 3) :
    ((lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)).card ≤ 5 := by
  classical
  let E := (lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)
  change E.card ≤ 5
  have hE (v : Fin 67) (hv : v ∈ E) : G.Adj u v ∧ ¬ Bare G u v := (mem_filter.mp hv).2
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact hG _ (hTC.insert (a := u) fun v hv => (hE v (hTE hv)).1)
  have hNoTriple (T : Finset (Fin 67)) (hTE : T ⊆ E) (hT : G.IsIndepSet T) :
      T.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    let B := (univ : Finset (Fin 67)).filter (Bare G u)
    have hB7 : B.card = 7 := hu7
    have hDis : Disjoint B R := disjoint_left.mpr fun v hv hvR =>
      (hE v (hRT.trans hTE hvR)).2 (mem_filter.mp hv).2
    have hI := TenHighThirteen.bare_neighborhood_union_extra_independent
      (fun v hv => hE v (hRT.trans hTE hv)) (hT.mono (coe_subset.mpr hRT))
    have hSize := card_union_of_disjoint hDis
    have hCap := hI.card_le_indepNum
    change (B ∪ R).card ≤ G.indepNum at hCap
    omega
  exact triangleFree_independentTwo_card_le_five hTri hNoTriple

open Classical in
/-- With at least four low bare spokes, a grade-seven high has at most two
low non-bare neighbours. -/
theorem grade_seven_low_extras_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7)
    (hc : 4 ≤ spokes G H u) :
    ((lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)).card ≤ 2 := by
  classical
  let E := (lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)
  change E.card ≤ 2
  have hE (v : Fin 67) (hv : v ∈ E) : G.Adj u v ∧ ¬ Bare G u v := (mem_filter.mp hv).2
  have hEL : E ⊆ lows H := filter_subset _ _
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    let T : Finset (Fin 67) := insert x (singleton y)
    have hT2 : T.card = 2 := by
      rw [show T = insert x (singleton y) from rfl,
        card_insert_of_notMem (by simpa using hxy), card_singleton]
    have hTE : T ⊆ E := by
      intro z hz
      rw [show T = insert x (singleton y) from rfl] at hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [mem_singleton.mp hz]
        exact hy
    have hY : G.IsIndepSet ({y} : Finset (Fin 67)) := by simp
    have hT : G.IsIndepSet T := by
      rw [show T = insert x (singleton y) from rfl]
      apply indep_insert_of_misses hY
      intro z hz
      rw [mem_singleton.mp hz]
      exact hMiss
    have hBound := nine_extra_low_extension_cap hG hNo14 hAlpha hLow hGradeAll
      (fun v hv => hE v (hTE hv)) (hTE.trans hEL) hT (by omega)
    omega
  have huE : u ∉ E := fun h => (mem_sdiff.mp (hEL h)).2 hu
  have hK4 : G.IsNClique (E.card + 1) (insert u E) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · exact (hE y hy).1
      · rcases mem_insert.mp hy with rfl | hy
        · exact (hE x hx).1.symm
        · exact hClique hx hy hxy
    · rw [card_insert_of_notMem huE]
  by_contra hBig
  have h4 : 4 ≤ (insert u E).card := by
    rw [card_insert_of_notMem huE]
    omega
  obtain ⟨S, hSsub, hS4⟩ := exists_subset_card_eq h4
  exact hG S ⟨hK4.1.subset (coe_subset.mpr hSsub), hS4⟩

open Classical in
/-- Ordinary low contacts split into low bare contacts and low non-bare neighbours. -/
theorem ordinary_low_eq_spokes_add_low_extras (u : Fin 67) :
    ordinaryContacts G (lows H) u = spokes G H u +
      ((lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)).card := by
  classical
  let E := (lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)
  let A := (lows H).filter (G.Adj u)
  have hBare : A.filter (Bare G u) = (lows H).filter (Bare G u) := by
    ext v
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  have hExtra : A.filter (fun v => ¬ Bare G u v) = E := by
    ext v; simp [A, E, and_assoc]
  have h := card_filter_add_card_filter_not (s := A) (Bare G u)
  rw [hBare, hExtra] at h
  exact h.symm

#print axioms grade_seven_low_extras_le_five
#print axioms grade_seven_low_extras_le_two
#print axioms ordinary_low_eq_spokes_add_low_extras

end Erdos151.Order67.ElevenHighThirteen
