import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A finite connected graph of maximum degree two has a spanning path with at most its closing edge. -/
namespace Erdos151.Order67.RankTwelveCrossing

open SimpleGraph

theorem connected_degree_two_path
    {V : Type*} [Finite V] {G : SimpleGraph V} (hConnected : G.Connected)
    (hNeighbors : ∀ {x a b c : V}, G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      (∀ x, x ∈ p.support) ∧
      (∀ i j, i < j → j ≤ p.length →
        (G.Adj (p.getVert i) (p.getVert j) ↔
          j = i + 1 ∨ (i = 0 ∧ j = p.length ∧ G.Adj u v))) := by
  classical
  let : Nonempty V := hConnected.nonempty
  obtain ⟨u, v, p, hp, hMax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hEnds (x : V) (hx : x ∉ p.support) : ¬ G.Adj u x ∧ ¬ G.Adj v x := by
    constructor
    · intro h
      have hx' : x ∉ p.reverse.support := by simpa using hx
      have hh := hMax v x (p.reverse.concat h) (hp.reverse.concat hx' h)
      rw [Walk.length_concat, Walk.length_reverse] at hh
      omega
    · intro h
      have hh := hMax u x (p.concat h) (hp.concat hx h)
      rw [Walk.length_concat] at hh
      omega
  have hInside (i : ℕ) (hi : 0 < i) (hip : i < p.length) (x : V)
      (hx : G.Adj (p.getVert i) x) : x = p.getVert (i - 1) ∨ x = p.getVert (i + 1) := by
    have hPrev := p.adj_getVert_succ (show i-1 < p.length by omega)
    rw [show i - 1 + 1 = i by omega] at hPrev
    have hNext := p.adj_getVert_succ hip
    have hNe : p.getVert (i-1) ≠ p.getVert (i+1) := by
      intro h
      have hEq := hp.getVert_injOn (show i-1 ≤ p.length by omega) (show i+1 ≤ p.length by omega) h
      omega
    rcases hNeighbors hPrev.symm hNext hx with h | h | h
    · exact (hNe h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hClosed (x : V) (hx : x ∈ p.support) (y : V) (hxy : G.Adj x y) : y ∈ p.support := by
    by_contra hy
    have h := hEnds y hy
    obtain ⟨i, hix, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hi0 : i = 0
    · subst i
      rw [Walk.getVert_zero] at hix
      exact h.1 (hix.symm ▸ hxy)
    by_cases hil : i = p.length
    · rw [hil, Walk.getVert_length] at hix
      exact h.2 (hix.symm ▸ hxy)
    have he := hInside i (by omega) (by omega) y (hix.symm ▸ hxy)
    apply hy
    rcases he with he | he
    · exact Walk.mem_support_iff_exists_getVert.mpr ⟨i-1, he.symm, by omega⟩
    · exact Walk.mem_support_iff_exists_getVert.mpr ⟨i+1, he.symm, by omega⟩
  have hWalk {a b : V} (q : G.Walk a b) (ha : a ∈ p.support) : b ∈ p.support := by
    induction q with
    | nil => exact ha
    | cons h q ih => exact ih (hClosed _ ha _ h)
  have hCover (x : V) : x ∈ p.support := by
    obtain ⟨q⟩ := hConnected.preconnected u x
    exact hWalk q p.start_mem_support
  refine ⟨u,v,p,hp,hCover,?_⟩
  intro i j hij hj
  constructor
  · intro ha
    by_cases hi0 : i = 0
    · by_cases hjEnd : j = p.length
      · refine Or.inr ⟨hi0, hjEnd, ?_⟩
        simpa [hi0, hjEnd] using ha
      · have hn := hInside j (by omega) (by omega) _ ha.symm
        rcases hn with h | h
        · have he := hp.getVert_injOn (show i ≤ p.length by omega) (show j-1 ≤ p.length by omega) h
          exact Or.inl (by omega)
        · have he := hp.getVert_injOn (show i ≤ p.length by omega) (show j+1 ≤ p.length by omega) h
          omega
    · have hn := hInside i (by omega) (by omega) _ ha
      rcases hn with h | h
      · have he := hp.getVert_injOn (show j ≤ p.length from hj) (show i-1 ≤ p.length by omega) h
        omega
      · exact Or.inl (hp.getVert_injOn hj (show i+1 ≤ p.length by omega) h)
  · rintro (rfl | ⟨hi, hj, huv⟩)
    · exact p.adj_getVert_succ (by omega)
    · simpa [hi, hj] using huv

#print axioms connected_degree_two_path
end Erdos151.Order67.RankTwelveCrossing
