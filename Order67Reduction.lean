import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3

/-!
# Fixed-order reduction for Erdős Problem 151

In a `K₄`-free host a safe set contains neither a triangle nor an edge that is in no ambient
triangle. The merged reduction supplies the equivalence with avoiding big maximal cliques.
This file connects the order-67 safe-set problem to the official clique-transversal definition.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- All common-neighbor witnesses are taken in the ambient graph `G`. -/
def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

/-- The number of ambient bare edges incident to a vertex. -/
noncomputable def bareDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (univ.filter (Bare G v)).card

/-- The number of vertices incident to at least six ambient bare edges. -/
noncomputable def highCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (univ.filter fun v => 6 ≤ bareDegree G v).card

/-- A safe set contains neither a triangle nor an ambient bare edge. -/
def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

theorem safe_iff_transversal_compl {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (S : Finset (Fin n)) : Safe G S ↔ G.IsCliqueTransversal Sᶜ := by
  have hfree : Safe G S ↔ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S :=
    Erdos151.Pack_Clique151Pivot_good_iff_free hG S
  rw [hfree]
  constructor
  · intro h K hK
    by_contra! hmiss
    exact h K hK (fun x hx => by simpa using hmiss x hx)
  · intro h K hK hsub
    obtain ⟨x, hx, hxc⟩ := h K hK
    exact mem_compl.mp hxc (hsub hx)

theorem exists_safe_iff_transversal_le {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hkn : k ≤ n) :
    (∃ S, k ≤ S.card ∧ Safe G S) ↔ G.cliqueTransversalNumber ≤ n - k := by
  constructor
  · rintro ⟨S, hS, hsafe⟩
    have hT := (safe_iff_transversal_compl hG S).mp hsafe
    have hle : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, hT, rfl⟩
    rw [card_compl, Fintype.card_fin] at hle
    exact hle.trans (Nat.sub_le_sub_left hS n)
  · intro hle
    have hA : ({j | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = j} : Set ℕ).Nonempty := by
      refine ⟨univ.card, univ, ?_, rfl⟩
      intro K hK
      obtain ⟨x, hx⟩ : K.Nonempty := card_pos.mp (by have := hK.2; omega)
      exact ⟨x, hx, mem_univ x⟩
    obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hA
    change T.card = G.cliqueTransversalNumber at hcard
    refine ⟨Tᶜ, ?_, (safe_iff_transversal_compl hG Tᶜ).mpr (by simpa using hT)⟩
    rw [card_compl, Fintype.card_fin]
    omega

/-- An ordinary independent set meets both safety conditions. -/
theorem safe_of_isIndepSet {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : G.IsIndepSet S) : Safe G S := by
  have noAdj {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) : False :=
    hS hu hv h.ne h
  exact ⟨fun _ ha _ hb _ _ h => noAdj ha hb h.1, fun _ ha _ hb h => noAdj ha hb h.1⟩

/-- A graph with no safe fourteen-set has ordinary independence at most thirteen. -/
theorem indepNum_le_thirteen_of_no_safe_fourteen {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) : G.indepNum ≤ 13 := by
  by_contra! hLarge
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  exact hNoSafe ⟨S, hS.card_eq.symm ▸ hLarge, safe_of_isIndepSet hS.isIndepSet⟩

open Classical in
/-- With the low- and high-count safe-set obligations explicit, the neighbourhood shortcut
restricts the second obligation to hosts with every ambient degree at most thirteen. -/
theorem transversal_le_53_of_high_count_cases
    (cutoff : ℕ)
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ cutoff →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (high : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → cutoff + 1 ≤ highCount G →
      (∀ v, G.degree v ≤ 13) → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ 53 := by
  classical
  apply (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
  by_cases hlow : highCount G ≤ cutoff
  · exact low G hG hlow
  by_cases hdeg : ∀ v, G.degree v ≤ 13
  · exact high G hG (by omega) hdeg
  push Not at hdeg
  obtain ⟨v, hv⟩ := hdeg
  refine ⟨G.neighborFinset v, ?_, Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v⟩
  simpa using Nat.succ_le_of_lt hv

open Classical in
/-- The order-67 proof obligations at the thirteen-high boundary.
The arguments for each high-count and independence range are supplied as hypotheses. -/
theorem transversal_le_53_of_thirteen_high_cases
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (many : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → 14 ≤ highCount G →
      (∀ v, G.degree v ≤ 13) → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (smallIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → G.indepNum ≤ 9 → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (middleIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → 10 ≤ G.indepNum → G.indepNum ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (topIndep : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G = 13 →
      (∀ v, G.degree v ≤ 13) → G.indepNum = 13 → ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ 53 := by
  refine transversal_le_53_of_high_count_cases 12 low ?_ G hG
  intro F hF hCount hDegree
  by_cases hMany : 14 ≤ highCount F
  · exact many F hF hMany hDegree
  have hExact : highCount F = 13 := by omega
  by_contra hNoSafe
  have hUpper := indepNum_le_thirteen_of_no_safe_fourteen hNoSafe
  apply hNoSafe
  by_cases hSmall : F.indepNum ≤ 9
  · exact smallIndep F hF hExact hDegree hSmall
  by_cases hTop : F.indepNum = 13
  · exact topIndep F hF hExact hDegree hTop
  exact middleIndep F hF hExact hDegree (by omega) (by omega)

end Erdos151.Order67
