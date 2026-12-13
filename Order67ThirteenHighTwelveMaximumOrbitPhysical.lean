import Order67ThirteenHighTwelveHighMaximumOriginal
import Order67ThirteenHighTwelveMaximumOrbitBlocks

/-! Transfer a representative's grade trace through a permutation of the actual thirteen highs. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

private theorem orbit_label_preserves_mark (c : Nat) (i : Fin 13) :
    (3584 : Nat).testBit (orbitLabel c i).val=(3584 : Nat).testBit i.val := by
  have hz : ∀ j : Fin 9, (3584 : Nat).testBit j.val=false := by decide
  by_cases h : i.val<9
  · rw [orbitLabel,if_pos h]
    exact (hz ⟨_,Nat.mod_lt _ (by decide)⟩).trans (hz ⟨_,h⟩).symm
  · simp [orbitLabel,h]

theorem max_mark_trace_survives_relabelling {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {e : Fin 13 ↪ Fin 67} {A : Array Nat} {m target code : Nat}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=12)
    (hHi : ∀ z ∈ H, 6≤bareDegree G z) (hI : AfterIsolation.Conclusion G H)
    (hImg : univ.map e=H)
    (hMarks : 3584=setWord (selectedLabels e (H.filter fun z => spokes G H z=8)))
    (hBits : ∀ i j : Fin 13, (row (nineDirectRows A m) i).testBit j=true ↔ Bare G (e i) (e j))
    (trans : OrbitCompatible A m target code) :
    ∀ p, maxRootMarkReplay A target p=false := by
  obtain ⟨inj,hPerm⟩ := trans
  let f := orbitLabel code
  have hf : Function.Injective f := fun _ _ h => inj _ _ h
  let e' : Fin 13 ↪ Fin 67 := (⟨f,hf⟩ : Fin 13 ↪ Fin 13).trans e
  have image' : univ.map e'=H := by
    rw [← hImg]
    ext z
    constructor
    · intro hz
      obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨f j,mem_univ _,rfl⟩
    · intro hz
      obtain ⟨u,_,rfl⟩ := mem_map.mp hz
      obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hf u
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
  let M := H.filter fun z => spokes G H z=8
  have hTest (j : Fin 13) : (3584 : Nat).testBit j=true ↔ e j ∈ M := by
    rw [hMarks,setWord_test]
    simp [M,selectedLabels]
  have eql : selectedLabels e' M=selectedLabels e M := by
    ext j
    simp only [selectedLabels,mem_filter,mem_univ,true_and]
    change e (f j) ∈ M ↔ e j ∈ M
    rw [← hTest,← hTest,orbit_label_preserves_mark]
  have mark' : 3584=setWord (selectedLabels e' M) := by rw [eql]; exact hMarks
  let F : SimpleGraph (Fin 13) := {
    Adj := fun i j => Bare G (e' i) (e' j)
    symm := ⟨fun _ _ h => RankTwelveCrossing.flipBare h⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have rows : RowsFor (fun i => row (nineDirectRows A target) i) F := by
    intro i j
    rw [hPerm i j]
    exact hBits (f i) (f j)
  have mark9 : e' 9 ∈ M := (hTest (f 9)).mp (by rw [show f 9=9 by rfl]; decide)
  have hgrade := AfterIsolation.marked_grade hI (e' 9) (mem_filter.mp mark9).1 (mem_filter.mp mark9).2
  intro p
  have hw := (positive_eleven_caps_enclose_original ctx h13 ha hHi hI image' (F:=F)
    (fun _ _ => Iff.rfl) rows mark' (packedSteps 10 p) 9).2
  rw [hgrade] at hw
  exact decide_eq_false (Nat.not_lt.mpr hw)

#print axioms max_mark_trace_survives_relabelling
end Erdos151.Order67.RankTwelveSupport
