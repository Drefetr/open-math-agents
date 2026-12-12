import Order67ThirteenHighTwelveFourLeafGraph
import Mathlib.Data.Fin.Tuple.Sort

/-! Sort the parents of the four designated leaves without changing the original high graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def fourLeafFinGraph (B : SimpleGraph (Fin 9)) (parent : Fin 4 → Fin 9) : SimpleGraph (Fin 13) :=
  (fourLeafGraph B parent).comap (finSumFinEquiv : (Fin 9 ⊕ Fin 4) ≃ Fin 13).symm

theorem rank_twelve_no_mark_four_leaf_sorted {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, spokes G H x ≤ 7) →
    ∃ (k : Fin 1897) (parent : Fin 4 → Fin 9) (e : Fin 13 ↪ Fin 67),
      Monotone parent ∧ univ.map e = H ∧
      (∀ i j, (fourLeafFinGraph (atlasGraphAtNine k) parent).Adj i j ↔ Bare G (e i) (e j)) ∧
      ∀ a : Fin 4, e (finSumFinEquiv (.inr a : Fin 9 ⊕ Fin 4)) ∈ I ∧
        bareDegree G (e (finSumFinEquiv (.inr a : Fin 9 ⊕ Fin 4))) = 8 := by
  intro H hSeven
  obtain ⟨k,p,g,hImage,hAdj,hLeaf⟩ := rank_twelve_no_mark_four_leaf_graph hG hHigh hNo14 hAlpha hI hI12 hSeven
  let ρ := Tuple.sort p
  let coreSum : (Fin 9 ⊕ Fin 4) ≃ Fin 13 := finSumFinEquiv
  let σ := Equiv.sumCongr (Equiv.refl (Fin 9)) ρ
  let f : Fin 13 ≃ (Fin 9 ⊕ Fin 4) := finSumFinEquiv.symm.trans σ
  let e := f.toEmbedding.trans g
  refine ⟨k,p ∘ ρ,e,Tuple.monotone_sort p,?_,?_,?_⟩
  · change univ.map (f.toEmbedding.trans g) = H
    rw [← Finset.map_map,Finset.map_univ_equiv,hImage]
  · intro i j
    change _ ↔ Bare G (g (f i)) (g (f j))
    rw [← hAdj (f i) (f j)]
    change (fourLeafGraph (atlasGraphAtNine k) (p ∘ ρ)).Adj (coreSum.symm i) (coreSum.symm j) ↔
      (fourLeafGraph (atlasGraphAtNine k) p).Adj (σ (coreSum.symm i)) (σ (coreSum.symm j))
    cases coreSum.symm i <;> cases coreSum.symm j <;> rfl
  · intro a
    have he : e (finSumFinEquiv (.inr a : Fin 9 ⊕ Fin 4)) = g (.inr (ρ a)) := by
      change g (σ (finSumFinEquiv.symm (finSumFinEquiv (.inr a)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [he]
    exact ⟨(hLeaf (ρ a)).1,(hLeaf (ρ a)).2.1⟩

#print axioms rank_twelve_no_mark_four_leaf_sorted
end Erdos151.Order67
