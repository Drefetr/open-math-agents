import Order67Reduction

/-! Safe-set equivalence and restriction from GeneralColourability and
GeneralCap15Shortcut. The order bound uses only the literal cap. -/
namespace Erdos151.Cap18
open Finset SimpleGraph GeneralContactEstimates
open scoped Classical

theorem graphSafe_iff_order67Safe {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    Erdos151.GeneralContactEstimates.graphSafe G (fun x => x ∈ S) ↔
      Erdos151.Order67.Safe G S := by
  constructor
  · intro h
    constructor
    · intro a ha b hb e he htri
      rcases htri with ⟨hab, hae, hbe⟩
      apply h.1 a ha b hb e he
      exact ⟨hab, hbe, hae.symm⟩
    · intro a ha b hb hbare
      exact h.2 a ha b hb hbare
  · intro h
    constructor
    · intro a ha b hb e he htri
      rcases htri with ⟨hab, hbe, hea⟩
      apply h.1 a ha b hb e he
      exact ⟨hab, hea.symm, hbe⟩
    · intro a ha b hb hbare
      exact h.2 a ha b hb hbare

/-- The `gcount` of a finset-membership predicate is the finset cardinality. -/
theorem gcount_mem_eq_card {n : ℕ} (S : Finset (Fin n)) :
    Erdos151.GeneralContactEstimates.gcount (fun x : Fin n => x ∈ S) = S.card := by
  unfold Erdos151.GeneralContactEstimates.gcount
    Erdos151.GeneralContactEstimates.graphSupport
  congr 1
  ext x
  simp

/-- The predicate-indexed cap is equivalent to the finset-cardinality cap on
`Erdos151.Order67.Safe`. -/
theorem graphCap_iff_order67Cap {n : ℕ} (G : SimpleGraph (Fin n)) (C : ℕ) :
    Erdos151.GeneralContactEstimates.graphCap G C ↔
      ∀ S : Finset (Fin n), Erdos151.Order67.Safe G S → S.card ≤ C := by
  constructor
  · intro cap S hs
    have h := cap (fun x => x ∈ S) ((graphSafe_iff_order67Safe G S).mpr hs)
    simpa [gcount_mem_eq_card] using h
  · intro cap A hA
    let S : Finset (Fin n) := Finset.univ.filter A
    have hS : Erdos151.Order67.Safe G S := by
      apply (graphSafe_iff_order67Safe G S).mp
      have hcongr : (fun x : Fin n => x ∈ S) = A := by
        funext x
        simp [S]
      simpa [hcongr] using hA
    have hle := cap S hS
    simpa [S, Erdos151.GeneralContactEstimates.gcount,
      Erdos151.GeneralContactEstimates.graphSupport] using hle

variable {m n C : ℕ} {G : SimpleGraph (Fin n)}

def CapOn (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (C : ℕ) : Prop :=
  ∀ S ⊆ P, Order67.Safe G S → S.card ≤ C

variable {P : Finset (Fin n)}

theorem cap_comap (e : Fin m ↪ Fin n) (cap : CapOn G P C) (inP : ∀ i, e i ∈ P) :
    graphCap (G.comap e) C := by
  apply (graphCap_iff_order67Cap _ _).mpr
  intro S safe
  rw [← card_map (f := e)]
  have sub : S.map e ⊆ P := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact inP i
  refine cap _ sub ⟨?_,?_⟩
  · intro a ha b hb c hc t
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
    exact safe.1 _ hi _ hj _ hk t
  · intro a ha b hb edge
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    apply safe.2 _ hi _ hj
    refine ⟨edge.1,?_⟩
    rintro ⟨k,p,q⟩
    exact edge.2 ⟨e k,p,q⟩

theorem free_comap (e : Fin m ↪ Fin n) (h4 : G.CliqueFree 4) :
    (G.comap e).CliqueFree 4 :=
  h4.comap (SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨e,le_rfl⟩)

theorem lift_exclusion (lo : m ≤ n)
    (base : ∀ {F : SimpleGraph (Fin m)}, F.CliqueFree 4 → graphCap F C → False)
    (h4 : G.CliqueFree 4) : ¬ graphCap G C := by
  intro cap
  let e := Fin.castLEEmb lo
  have small : CapOn G univ C := fun S _ => (graphCap_iff_order67Cap G C).mp cap S
  exact base (free_comap e h4) (cap_comap e small (fun _ => mem_univ _))

end Erdos151.Cap18
