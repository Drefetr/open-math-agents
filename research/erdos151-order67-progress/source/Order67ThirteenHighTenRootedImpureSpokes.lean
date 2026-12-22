import Order67BarePacking
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! A ten-spoke root cannot have two lightly crossed outside highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem ten_rooted_impure_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)} {x : Fin 67}
    (hH : H.card = 13) (hP : P.card = 10) (hPH : P ⊆ H)
    (hxH : x ∈ H) (hxP : x ∉ P) (hInd : G.IsIndepSet P)
    (hCenter : ∀ y ∈ P, Bare G y x)
    (hDegree : ∀ v ∈ H, G.degree v ≤ 13)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hTwo : ∀ q ∈ H \ insert x P, bareContacts G P q ≤ 2)
    (hShape : ∀ y ∈ P,
      ((∀ z, z ∉ H → G.Adj y z → Bare G y z) ∧
        ∃ z, G.Adj y z ∧ ¬ Bare G y z) ∨
      (∀ q ∈ H \ insert x P, Bare G y q)) : False := by
  let Q := H \ insert x P
  have hSub : insert x P ⊆ H := insert_subset hxH hPH
  have hInsert : (insert x P).card = 11 := by rw [card_insert_of_notMem hxP,hP]
  have hQ : Q.card = 2 := by
    change (H \ insert x P).card = 2
    rw [card_sdiff_of_subset hSub,hH,hInsert]
  have hQH : Q ⊆ H := fun _ hq => (mem_sdiff.mp hq).1
  have hAll : ∀ q ∈ Q, ∀ y ∈ P, G.Adj q y := by
    intro q hq y hy
    rcases hShape y hy with ⟨hPure,z,hyz,hzNot⟩ | hFull
    · have hzH : z ∈ H := by
        by_contra hz
        exact hzNot (hPure z hz hyz)
      have hzP : z ∉ P := fun hz => hInd hy hz hyz.ne hyz
      have hzx : z ≠ x := fun he => hzNot (he.symm ▸ hCenter y hy)
      have hzQ : z ∈ Q := mem_sdiff.mpr ⟨hzH,fun hz => by
        rcases mem_insert.mp hz with he | hzP'
        · exact hzx he
        · exact hzP hzP'⟩
      have hw : ∃ w, G.Adj w y ∧ G.Adj w z := by
        by_contra hw
        exact hzNot ⟨hyz,hw⟩
      obtain ⟨w,hwy,hwz⟩ := hw
      have hwNot : ¬ Bare G y w := fun hb => hb.2 ⟨z,hyz.symm,hwz.symm⟩
      have hwH : w ∈ H := by
        by_contra hw'
        exact hwNot (hPure w hw' hwy.symm)
      have hwP : w ∉ P := fun hw' => hInd hy hw' hwy.symm.ne hwy.symm
      have hwx : w ≠ x := fun he => hwNot (he.symm ▸ hCenter y hy)
      have hwQ : w ∈ Q := mem_sdiff.mpr ⟨hwH,fun hw' => by
        rcases mem_insert.mp hw' with he | hwP'
        · exact hwx he
        · exact hwP hwP'⟩
      have hPairSub : ({z,w} : Finset (Fin 67)) ⊆ Q := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      have hPair : ({z,w} : Finset (Fin 67)).card = 2 := by simp [hwz.ne.symm]
      have hEq : ({z,w} : Finset (Fin 67)) = Q :=
        eq_of_subset_of_card_le hPairSub (by rw [hPair,hQ])
      rw [← hEq] at hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hyz.symm
      · exact hwy
    · exact (hFull q hq).1.symm
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < Q.card by omega)
  let N := P.filter fun y => ¬ Bare G q y
  have hPartition := card_filter_add_card_filter_not (s := P) (p := Bare G q)
  change bareContacts G P q + N.card = P.card at hPartition
  have hEight : 8 ≤ N.card := by
    have hh := hTwo q hq
    omega
  let B := univ.filter (Bare G q)
  have hDis : Disjoint B N := Finset.disjoint_left.mpr (by
    intro v hvB hvN
    exact (mem_filter.mp hvN).2 (mem_filter.mp hvB).2)
  have hUnion : B ∪ N ⊆ G.neighborFinset q := by
    intro v hv
    rcases mem_union.mp hv with hvB | hvN
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hvB).2.1
    · exact (G.mem_neighborFinset _ _).mpr (hAll q hq v (mem_filter.mp hvN).1)
  have hBound := card_le_card hUnion
  rw [card_union_of_disjoint hDis] at hBound
  change bareDegree G q + N.card ≤ (G.neighborFinset q).card at hBound
  rw [G.card_neighborFinset_eq_degree] at hBound
  have hh := hHigh q (hQH hq)
  have hd := hDegree q (hQH hq)
  omega

#print axioms ten_rooted_impure_spokes_impossible
end Erdos151.Order67
