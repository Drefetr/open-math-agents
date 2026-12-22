import Order67ThirteenHighTwelveSuppliedProfileOriginal

/-! Transport a rooted grade interval to a supplied profile along an explicit high-label permutation. -/
namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

theorem realizes_of_grade_interval_permutation {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {e : Fin 13 ↪ Fin 67} {w lo hi : Array Nat} {p : Profile}
    (hM : (H.filter (fun z => spokes G H z=8)).card=p.marks)
    (hImg : univ.map e=H)
    (hRow : ∀ i j : Fin 13, (row w i).testBit j=true ↔ Bare G (e i) (e j))
    (hBounds : ∀ i : Fin 13, row lo i ≤ bareDegree G (e i) ∧ bareDegree G (e i) ≤ row hi i)
    (f : Fin 13 → Fin 13) (hBij : Function.Bijective f)
    (hIso : ∀ i j : Fin 13, (row p.rows i).testBit j=(row w (f i)).testBit (f j))
    (hCaps : ∀ i : Fin 13, row hi (f i) ≤ p.b i ∧ (8≤p.b i → p.b i ≤ row lo (f i))) :
    Realizes G H p := by
  let e' : Fin 13 ↪ Fin 67 := (⟨f,hBij.1⟩ : Fin 13 ↪ Fin 13).trans e
  refine ⟨hM,e',?_,?_,?_,?_⟩
  · rw [← hImg]
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨f i,mem_univ _,rfl⟩
    · intro hy
      obtain ⟨j,_,rfl⟩ := mem_map.mp hy
      obtain ⟨i,rfl⟩ := hBij.2 j
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  · intro i j
    rw [hIso]
    exact hRow (f i) (f j)
  · intro i
    exact (hBounds (f i)).2.trans (hCaps i).1
  · intro i h8
    exact le_antisymm ((hBounds (f i)).2.trans (hCaps i).1)
      (((hCaps i).2 h8).trans (hBounds (f i)).1)

#print axioms realizes_of_grade_interval_permutation
end Erdos151.Order67.RankTwelveProfile
