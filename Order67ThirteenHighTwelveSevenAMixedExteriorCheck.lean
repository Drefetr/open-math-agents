import Order67ThirteenHighTwelveNoEightAllNineSevenATypes

/-! Checked enumeration of the mixed six-vertex exteriors. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

def sevenAMixedEdgeIndex (u v : Fin 6) : Fin 15 :=
  ⟨if u = v then 0 else if u < v then u.val * (11 - u.val) / 2 + (v.val - u.val - 1)
    else v.val * (11 - v.val) / 2 + (u.val - v.val - 1), by
    fin_cases u <;> fin_cases v <;> decide⟩

def sevenAMixedEdge (g : Fin 32768) (u v : Fin 6) : Bool :=
  u != v && g.val.testBit (sevenAMixedEdgeIndex u v).val

def sevenAMixedWeight (t : ℕ) (v : Fin 6) : ℕ :=
  if v.val < t then 1 else 2

def sevenAMixedDegree (g : Fin 32768) (s : Finset (Fin 6)) (v : Fin 6) : ℕ :=
  (s.filter fun u => sevenAMixedEdge g v u = true).card

def sevenAMixedSupport (t : ℕ) (g : Fin 32768) (s : Finset (Fin 6)) : Prop :=
  (∀ u ∈ s, ∀ v ∈ s, sevenAMixedEdge g u v = false) ∧
  (∑ v ∈ s, sevenAMixedWeight t v) +
    (∑ v ∈ univ \ s,
      ((sevenAMixedDegree g (univ \ s) v - sevenAMixedWeight t v) +
       (sevenAMixedWeight t v - sevenAMixedDegree g (univ \ s) v))) ≤ 2

instance (t : ℕ) (g : Fin 32768) (s : Finset (Fin 6)) : Decidable (sevenAMixedSupport t g s) := by
  unfold sevenAMixedSupport
  infer_instance

def sevenAMixedMask (m : Fin 64) : Finset (Fin 6) :=
  univ.filter (fun i => m.val.testBit i.val = true)

def sevenAMixedCandidate (t : ℕ) (g : Fin 32768) : Prop :=
  (∀ u v w, sevenAMixedEdge g u v = false ∨ sevenAMixedEdge g u w = false ∨ sevenAMixedEdge g v w = false) ∧
  (∀ v, sevenAMixedDegree g univ v ≤ 2 + sevenAMixedWeight t v) ∧
  (∃ m : Fin 64, sevenAMixedSupport t g (sevenAMixedMask m)) ∧
  (∀ v, sevenAMixedDegree g univ v < 2 + sevenAMixedWeight t v →
    ∃ m : Fin 64, v ∈ sevenAMixedMask m ∧ sevenAMixedSupport t g (sevenAMixedMask m))

instance (t : ℕ) (g : Fin 32768) : Decidable (sevenAMixedCandidate t g) := by
  unfold sevenAMixedCandidate
  infer_instance

def sevenAMixedBlock (b : Fin 16) (g : Fin 2048) : Fin 32768 :=
  ⟨b.val * 2048 + g.val, by omega⟩

theorem seven_a_mixed_block_split (g : Fin 32768) :
    ∃ b : Fin 16, ∃ u : Fin 2048, sevenAMixedBlock b u = g :=
  ⟨⟨g.val / 2048, by omega⟩, ⟨g.val % 2048, by omega⟩, Fin.ext (by
    change g.val / 2048 * 2048 + g.val % 2048 = g.val
    omega)⟩
end Erdos151.Order67.RankTwelveCrossing
