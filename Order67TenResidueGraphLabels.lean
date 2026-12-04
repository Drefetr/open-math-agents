import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fintype
import Order67TenResidueBareShapes

/-! Relabel the six selected vertices of the tight ten-anchor residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def residueAnchorIndex : Fin 6 ↪ Fin 12 := Fin.castLEEmb (by decide)

/-- The bare pairs for either of the two six-vertex patterns. -/
def residuePinPairs (paths : Bool) : List (Fin 6 × Fin 6) :=
  if paths then [(0, 1), (0, 4), (2, 3), (2, 5)] else [(0, 1), (2, 3), (4, 5)]

def residueInducedBase (G : SimpleGraph (Fin 12)) : SimpleGraph (Fin 6) :=
  G.comap residueAnchorIndex

instance (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    DecidableRel (residueInducedBase G).Adj := fun i j =>
  inferInstanceAs (Decidable (G.Adj (residueAnchorIndex i) (residueAnchorIndex j)))

theorem bare_comap {m n : Nat} {G : SimpleGraph (Fin n)} {f : Fin m → Fin n} {v w : Fin m}
    (h : Bare G (f v) (f w)) : Bare (G.comap f) v w :=
  ⟨h.1, fun ⟨z, hzv, hzw⟩ => h.2 ⟨f z, hzv, hzw⟩⟩

/-- Place the selected vertices at labels zero through five. All the
specified bare pairs remain bare in the full relabeled graph. -/
theorem residue_pin_relabeling {G : SimpleGraph (Fin 12)}
    (h : ResidueHasBareMatching G ∨ ResidueHasTwoBarePaths G) :
    ∃ (paths : Bool) (e : Equiv.Perm (Fin 12)), ∀ p ∈ residuePinPairs paths,
      Bare (G.comap e) (residueAnchorIndex p.1) (residueAnchorIndex p.2) := by
  classical
  have hEmbedding : ∃ (paths : Bool) (f : Fin 6 ↪ Fin 12), ∀ p ∈ residuePinPairs paths,
      Bare G (f p.1) (f p.2) := by
    rcases h with ⟨f, h01, h23, h45⟩ | ⟨f, h01, h04, h23, h25⟩
    · refine ⟨false, f, ?_⟩
      intro p hp
      simp only [residuePinPairs, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h01
      · exact h23
      · exact h45
    · refine ⟨true, f, ?_⟩
      intro p hp
      simp only [residuePinPairs, if_true, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h01
      · exact h04
      · exact h23
      · exact h25
  obtain ⟨paths, f, hf⟩ := hEmbedding
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair residueAnchorIndex f
    residueAnchorIndex.injective f.injective
  refine ⟨paths, e, fun p hp => bare_comap ?_⟩
  simpa only [he] using hf p hp

theorem residue_base_pins {G : SimpleGraph (Fin 12)} {paths : Bool}
    (h : ∀ p ∈ residuePinPairs paths, Bare G (residueAnchorIndex p.1) (residueAnchorIndex p.2)) :
    ∀ p ∈ residuePinPairs paths, Bare (residueInducedBase G) p.1 p.2 :=
  fun p hp => bare_comap (h p hp)

theorem indep_bound_comap {m n : Nat} {G : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)
    {bound : Nat} (h : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ bound)
    (T : Finset (Fin m)) (hT : (G.comap f).IsIndepSet T) : T.card ≤ bound := by
  have hImage : G.IsIndepSet (T.map f) := by
    intro a ha b hb hne hab
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    exact hT hi hj (fun he => hne (congrArg f he)) hab
  simpa only [card_map] using h (T.map f) hImage

end Erdos151.Order67
