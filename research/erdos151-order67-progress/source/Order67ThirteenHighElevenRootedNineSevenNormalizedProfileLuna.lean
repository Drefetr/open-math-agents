import Order67ThirteenHighElevenRootedNineSevenNormalizeLuna

/-! An actual (9,7) endpoint with its root row normalized to bit mask 3. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open RankTwelveSupport
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}

theorem rooted_nine_seven_normalized_profile
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hSpokes : ∀ y ∈ H, ElevenHighThirteen.spokes G H y ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9)
    (hp7 : ElevenHighThirteen.spokes G H p = 7) :
    ∃ (e : LocalEndpoint.Endpoint G H (ManyHigh.bareRow G p))
      (o : Fin 7 ↪ Fin 67) (q : Fin 6 ↪ Fin 67) (i₀ : Fin 7)
      (rows : Fin 7 → Finset (Fin 6)),
      e.J.card = 11 ∧ G.IsIndepSet e.J ∧ OrdinaryLocal G e.J ∧ e.width = 6 ∧
      (e.J ∩ H).card = 6 ∧ (∀ y ∈ e.J ∩ H, bareDegree G y = 9) ∧
      (ManyHigh.bareRow G p ∩ H) ⊆ e.J ∧ p ∉ e.J ∧
      bareContacts G e.J p = 7 ∧
      univ.map o = H \ e.J ∧ univ.map q = e.J ∩ H ∧ o i₀ = p ∧
      rows i₀ = ({0, 1} : Finset (Fin 6)) ∧
      (∀ i, rows i = univ.filter (fun j => Bare G (o i) (q j))) ∧
      (∀ i, i ≠ i₀ → (rows i).card ≤ 2) ∧
      (∀ j, 2 ≤ bareContacts G (H \ e.J) (q j) ∧
        bareContacts G (H \ e.J) (q j) ≤ 4) ∧
      (∀ i, encodeRow (fun j => decide (j ∈ rows i)) < 2^6) ∧
      (∀ (i : Fin 7) (j : Fin 6),
        (encodeRow (fun k => decide (k ∈ rows i))).testBit j = decide (j ∈ rows i)) := by
  classical
  obtain ⟨e,o,q₀,i₀,rows₀,hSize,hInd,hLocal,hWidth,hScard,hGrades,hOld,hpNot,
    hRootContact,hOm,hq₀,hi₀,hRootS,hRowsEq,hRootRows,hRootCard,hOtherRows,
    hCols,hMaskBound,hMaskBit,hPair⟩ :=
      rooted_nine_seven_array_profile ctx hH hAlpha hGrade hSpokes hpH hp9 hp7
  rcases hPair with ⟨a,b,hab,hpair⟩
  obtain ⟨σ,hσa,hσb⟩ := exists_perm_send_pair_to_root a b hab
  let rows : Fin 7 → Finset (Fin 6) := fun i => (rows₀ i).map σ.toEmbedding
  have hroot : rows i₀ = ({0, 1} : Finset (Fin 6)) := by
    simp [rows, hpair, hσa, hσb]
  have hrowsCard (i : Fin 7) : (rows i).card = (rows₀ i).card := by
    simp [rows]
  let q : Fin 6 ↪ Fin 67 := ⟨fun j => q₀ (σ.symm j), by
    intro i j hij
    apply σ.symm.injective
    exact q₀.injective hij⟩
  have hq : univ.map q = e.J ∩ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hxj⟩ := Finset.mem_map.mp hx
      rw [←hxj]
      have hmem : q₀ (σ.symm j) ∈ univ.map q₀ :=
        Finset.mem_map.mpr ⟨σ.symm j, Finset.mem_univ _, rfl⟩
      change q₀ (σ.symm j) ∈ e.J ∩ H
      simpa [hq₀] using hmem
    · intro hx
      have hx₀ : x ∈ univ.map q₀ := by simpa [hq₀] using hx
      obtain ⟨j,hj,hxj⟩ := Finset.mem_map.mp hx₀
      refine Finset.mem_map.mpr ⟨σ j, Finset.mem_univ _, ?_⟩
      change q₀ (σ.symm (σ j)) = x
      simpa using hxj
  have hRows : ∀ i, rows i = univ.filter (fun j => Bare G (o i) (q j)) := by
    intro i
    ext j
    -- The membership equivalence is the row action used by the normalization.
    have hmap : j ∈ rows i ↔ σ.symm j ∈ rows₀ i := by
      simp [rows]
    rw [hmap, hRowsEq i]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Bare G (o i) (q₀ (σ.symm j)) ↔ Bare G (o i) (q₀ (σ.symm j))
    rfl
  have hOther : ∀ i, i ≠ i₀ → (rows i).card ≤ 2 := by
    intro i hi
    rw [hrowsCard i]
    exact hOtherRows i hi
  have hCols' : ∀ j, 2 ≤ bareContacts G (H \ e.J) (q j) ∧
      bareContacts G (H \ e.J) (q j) ≤ 4 := by
    intro j
    change 2 ≤ bareContacts G (H \ e.J) (q₀ (σ.symm j)) ∧
      bareContacts G (H \ e.J) (q₀ (σ.symm j)) ≤ 4
    exact hCols (σ.symm j)
  have hMaskBound' : ∀ i, encodeRow (fun j => decide (j ∈ rows i)) < 2^6 := by
    intro i
    exact encodeRow_lt _
  have hMaskBit' : ∀ (i : Fin 7) (j : Fin 6),
      (encodeRow (fun k => decide (k ∈ rows i))).testBit j = decide (j ∈ rows i) :=
    fun i j => encodeRow_test _ _
  refine ⟨e,o,q,i₀,rows,hSize,hInd,hLocal,hWidth,hScard,hGrades,hOld,hpNot,
    hRootContact,hOm,hq,hi₀,hroot,hRows,hOther,hCols',hMaskBound',hMaskBit'⟩

#print axioms rooted_nine_seven_normalized_profile

end Erdos151.Order67
