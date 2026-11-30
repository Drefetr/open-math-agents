import ResidualCertifiedDegreeEight
import ResidualCoreExclusion

open scoped Classical

namespace Erdos151.Residual

open Erdos151.RootedColoring (GoodEdgeColoring)

/-- Adapt the upstream coloring on unordered pairs to our symmetric ordered-pair predicate. -/
theorem goodEdgeColoring_of_degree_eight {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 8) :
    ∃ color : Fin n → Fin n → Bool, GoodEdgeColoring G color := by
  classical
  obtain ⟨c, hc⟩ := DegreeEight.triangleEdgeColorable_of_max_degree_eight G hG (by
    simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using hdeg)
  let color (a b : Fin n) := c s(a,b)
  have hsymm (a b : Fin n) : color a b = color b a := congrArg c Sym2.eq_swap
  refine ⟨color, hsymm, ?_⟩
  rintro a b d hab hbd hda ⟨hfirst, hsecond⟩
  have htriangle : G.IsNClique 3 {a,b,d} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hda.symm, hbd⟩
  have same {x y : Fin n} (hx : x ∈ ({a,b,d} : Finset (Fin n)))
      (hy : y ∈ ({a,b,d} : Finset (Fin n))) (hne : x ≠ y) : color x y = color a b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact (hsymm _ _).trans (hfirst.trans hsecond).symm
    · exact hsymm _ _
    · exact (hne rfl).elim
    · exact hfirst.symm
    · exact (hfirst.trans hsecond).symm
    · exact (hsymm _ _).trans hfirst.symm
    · exact (hne rfl).elim
  obtain ⟨⟨x, hx, y, hy, hxy, ht⟩, ⟨u, hu, v, hv, huv, hf⟩⟩ := hc {a,b,d} htriangle
  change color x y = true at ht
  change color u v = false at hf
  have hbad : true = false := ht.symm.trans ((same hx hy hxy).trans ((same hu hv huv).symm.trans hf))
  cases hbad

theorem degreeEightColoringOn_certified (n : ℕ) : DegreeEightColoringOn n :=
  fun G _ hG hdeg => goodEdgeColoring_of_degree_eight G hG hdeg

/-- Kernel-checked residual order bound with the unrooted coloring input discharged. -/
theorem residual_order_le_certified {W : Type*} {n r : ℕ}
    (G : SimpleGraph W) (emb : Fin n ↪ W) (hG : G.CliqueFree 4)
    (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hRamsey : RamseyEightOn r) : n ≤ r + 8 :=
  residual_order_le G emb hG hNoNine (degreeEightColoringOn_certified n) hRamsey

/-- Kernel-checked core exclusion with `RamseyEightOn r` as the only Ramsey input. -/
theorem core_degree_lt_eight_of_no_safe_nine_certified {W : Type*} {n r : ℕ} [Fintype W]
    (G core : SimpleGraph W) (emb : Fin n ↪ W) (root : Fin n) (hSize : r + 5 ≤ n)
    (hG : G.CliqueFree 4) (hMax : G.degree (emb root) ≤ 12) (hSub : core ≤ G)
    (hCore : ∀ x, core.Adj (emb root) x → ∃ w, G.Adj (emb root) w ∧ G.Adj x w)
    (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hRamsey : RamseyEightOn r) : core.degree (emb root) < 8 :=
  core_degree_lt_eight_of_no_safe_nine G core emb root hSize hG hMax hSub hCore hNoNine
    (degreeEightColoringOn_certified n) hRamsey

end Erdos151.Residual
