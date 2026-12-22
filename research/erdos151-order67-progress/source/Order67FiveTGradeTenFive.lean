import Order67FiveLeafRowPairs
import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Graph-level exclusion for a grade-ten five-spoke residual high. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

/-- An independent five-leaf row choosing `E` and a companion forces at
least three T-neighbors from E's high degree. Among their retaining rows,
the attached leaf of a chosen pair forces its unique omission, so distinct
centers need distinct companions. Only two companions are available. -/
theorem five_t_grade_ten_five_impossible {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T U : Finset (Fin n)) (E : Fin n)
    (ell comp attached : Fin n → Fin n)
    (hVW : Disjoint V W) (hW : W = T ∪ U) (hTU : Disjoint T U)
    (hUCard : U.card = 3)
    (hE : E ∈ U) (hEDegree : bareContacts G (V ∪ W) E = 5)
    (hComp : ∀ t ∈ T, comp t ∈ U ∧ comp t ≠ E)
    (hAttachedV : ∀ t ∈ T, Bare G E t → attached (comp t) ∈ V)
    (hAttachedEdge : ∀ t ∈ T, Bare G E t →
      (Bare G (attached (comp t)) E ∨ Bare G (attached (comp t)) (comp t)))
    (hRowInd : ∀ t ∈ T, Bare G E t →
      G.IsIndepSet (V.erase (ell t) ∪ {E, comp t}))
    (hOwnThree : ∀ t ∈ T, Bare G E t →
      3 ≤ bareContacts G (V.erase (ell t) ∪ {E, comp t}) t)
    (hCrossCap : ∀ t ∈ T, Bare G E t → ∀ s ∈ T, Bare G E s → t ≠ s →
      bareContacts G (V.erase (ell s) ∪ {E, comp s}) t ≤ 2)
    (hWitness : ∃ l d : Fin n, d ∈ U ∧ d ≠ E ∧ G.IsIndepSet (V.erase l ∪ {E, d})) : False := by
  let row (t : Fin n) := V.erase (ell t) ∪ {E, comp t}
  let N := T.filter (Bare G E)
  have hOmitAttached (t : Fin n) (ht : t ∈ T) (hEt : Bare G E t) :
      ell t = attached (comp t) := by
    have hd := hComp t ht
    have haV := hAttachedV t ht hEt
    have haEdge := hAttachedEdge t ht hEt
    have hInd := hRowInd t ht hEt
    have hErow : E ∈ ((↑(V.erase (ell t)) : Set (Fin n)) ∪
        ({E, comp t} : Set (Fin n))) := by simp
    have hdrow : comp t ∈ ((↑(V.erase (ell t)) : Set (Fin n)) ∪
        ({E, comp t} : Set (Fin n))) := by simp
    by_contra hne
    have haErase : attached (comp t) ∈ V.erase (ell t) :=
      mem_erase.mpr ⟨Ne.symm hne, haV⟩
    have haRow : attached (comp t) ∈ ((↑(V.erase (ell t)) : Set (Fin n)) ∪
        ({E, comp t} : Set (Fin n))) := by exact Or.inl haErase
    rcases haEdge with hAE | hAD
    · exact hInd haRow hErow hAE.1.ne hAE.1
    · exact hInd haRow hdrow hAD.1.ne hAD.1
  have hCompInjective : ∀ t ∈ N, ∀ s ∈ N, comp t = comp s → t = s := by
    intro t ht s hs hEq
    have htT := (mem_filter.mp ht).1
    have hEt := (mem_filter.mp ht).2
    have hsT := (mem_filter.mp hs).1
    have hEs := (mem_filter.mp hs).2
    have htOmit := hOmitAttached t htT hEt
    have hsOmit := hOmitAttached s hsT hEs
    have hEll : ell t = ell s := by rw [htOmit, hsOmit, hEq]
    have hRows : row t = row s := by simp [row, hEll, hEq]
    have hThree := hOwnThree t htT hEt
    by_cases hts : t = s
    · exact hts
    have hCap := hCrossCap t htT hEt s hsT hEs hts
    change 3 ≤ bareContacts G (row t) t at hThree
    change bareContacts G (row s) t ≤ 2 at hCap
    rw [← hRows] at hCap
    omega
  have hNcard : N.card ≤ (U.erase E).card := by
    apply card_le_card_of_injOn comp
    · intro t ht
      have htT := (mem_filter.mp ht).1
      have hd := hComp t htT
      exact mem_erase.mpr ⟨hd.2, hd.1⟩
    · intro t ht s hs hEq
      exact hCompInjective t ht s hs hEq
  have hErase : (U.erase E).card = 2 := by
    rw [card_erase_of_mem hE, hUCard]
  have hNle : N.card ≤ 2 := by omega
  obtain ⟨l, d, hdU, hdNe, hWitnessInd⟩ := hWitness
  let R := V.erase l ∪ {E, d}
  have hInd : G.IsIndepSet (↑R) := by simpa [R] using hWitnessInd
  have hERow : E ∈ (↑R : Set (Fin n)) := by simp [R]
  have hdRow : d ∈ (↑R : Set (Fin n)) := by simp [R]
  have hENotD : ¬ Bare G E d := by
    intro h
    exact hInd hERow hdRow h.1.ne h.1
  have hVneighbors : V.filter (Bare G E) ⊆ {l} := by
    intro x hx
    have hxV := (mem_filter.mp hx).1
    by_contra hxSingle
    have hneq : x ≠ l := by simpa using hxSingle
    have hxRow : x ∈ (↑R : Set (Fin n)) := by
      simp [R, hneq, hxV]
    have hAdj := (mem_filter.mp hx).2.1.symm
    exact hInd hxRow hERow hAdj.ne hAdj
  have hVdegree : bareContacts G V E ≤ 1 := by
    calc
      _ = (V.filter (Bare G E)).card := rfl
      _ ≤ ({l} : Finset (Fin n)).card := card_le_card hVneighbors
      _ = 1 := card_singleton _
  have hDmem : d ∈ U.erase E := mem_erase.mpr ⟨hdNe, hdU⟩
  have hUneighbors : U.filter (Bare G E) ⊆ (U.erase E).erase d := by
    intro x hx
    have hxU := (mem_filter.mp hx).1
    have hxNeE : x ≠ E := by
      intro h
      subst x
      exact G.irrefl (mem_filter.mp hx).2.1
    have hxNeD : x ≠ d := by
      intro h
      subst x
      exact hENotD (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨hxNeD, mem_erase.mpr ⟨hxNeE, hxU⟩⟩
  have hUerase : ((U.erase E).erase d).card = 1 := by
    rw [card_erase_of_mem hDmem, card_erase_of_mem hE, hUCard]
  have hUdegree : bareContacts G U E ≤ 1 := by
    calc
      _ = (U.filter (Bare G E)).card := rfl
      _ ≤ ((U.erase E).erase d).card := card_le_card hUneighbors
      _ = 1 := hUerase
  have hSplitVU : bareContacts G (V ∪ W) E =
      bareContacts G V E + bareContacts G W E := by
    unfold bareContacts
    rw [filter_union, card_union_of_disjoint
      (hVW.mono (filter_subset _ _) (filter_subset _ _))]
  have hSplitTU : bareContacts G W E = bareContacts G T E + bareContacts G U E := by
    unfold bareContacts
    rw [hW, filter_union, card_union_of_disjoint
      (hTU.mono (filter_subset _ _) (filter_subset _ _))]
  have hTdegree : bareContacts G T E = N.card := rfl
  rw [hSplitVU, hSplitTU, hTdegree] at hEDegree
  have hNge : 3 ≤ N.card := by omega
  omega

end Erdos151.Order67
