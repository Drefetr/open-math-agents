import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1

/-! A nine-anchor counterexample first forces an eighteen-vertex residue with
49 edges. Its contact pattern would then cover forced pairs of one of three
labelled eight-vertex graphs. The rows encode adjacency by their set bits. -/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- The residue of a nine-set with effective sum at most 51. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
    (¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S) →
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
    let privateAt (a x : Fin 67) := x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y
    ((∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
      ∀ a ∈ I, ∀ x y, privateAt a x → privateAt a y → x ≠ y → G.Adj x y) →
    let support (x : Fin 67) := I.filter fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let R := (univ \ I).filter fun x => support x = ∅
    (∑ x ∈ univ \ I, min (support x).card 2) ≤ 51 →
    R.card = 18 ∧ (G.induce (R : Set (Fin 67))).edgeFinset.card = 49

/-- An eighteen-vertex, 49-edge boundary counterexample supplies a support cover
with either a pre-used vertex or at most two supports of size at least three. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
    (¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S) →
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
    let privateAt (a x : Fin 67) := x ∉ I ∧ G.Adj x a ∧ ∀ y ∈ I, y ≠ a → ¬ G.Adj x y
    ((∀ x ∉ I, ∃ a ∈ I, G.Adj x a) ∧
      ∀ a ∈ I, ∀ x y, privateAt a x → privateAt a y → x ≠ y → G.Adj x y) →
    let support (x : Fin 67) := I.filter fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let R := (univ \ I).filter fun x => support x = ∅
    (∑ x ∈ univ \ I, min (support x).card 2) ≤ 51 →
    R.card = 18 → (G.induce (R : Set (Fin 67))).edgeFinset.card = 49 →
    let graph : Fin 3 → Array Nat := ![#[242,205,170,86,105,149,27,39],
      #[240,204,170,86,105,149,27,39], #[236,220,179,115,46,29,139,71]]
    let cover (i : Fin 3) (cap : Fin 8 → Nat) (b : Nat) :=
      let adj (u v : Nat) := ((graph i)[u]?.getD 0).testBit v
      let V := List.range 8
      let pairs := (V.product V).filter fun (u,v) => decide (u < v) && adj u v
      let tri := pairs.flatMap fun (u,v) => V.filterMap fun w =>
        if v < w ∧ adj u w ∧ adj v w then some (u,v,w) else none
      let forced := pairs.filter fun (u,v) =>
        V.any (fun w => adj u w && adj v w) && V.any (fun w => !adj u w && !adj v w)
      ∃ ms : List Nat,
        (∀ m ∈ ms, m ∈ (List.range 256).filter fun m =>
          tri.all fun (u,v,w) => !(m.testBit u && m.testBit v && m.testBit w)) ∧
        (∀ p ∈ forced, ∃ m ∈ ms, (m.testBit p.1 && m.testBit p.2) = true) ∧
        (∀ v : Fin 8, ms.countP (fun m => m.testBit v.val) ≤ cap v) ∧
        ms.countP (fun m => decide (3 ≤ (V.filter m.testBit).length)) ≤ b
    ∃ i : Fin 3, (∃ x : Fin 8, cover i (fun y => if y = x then 1 else 2) 8) ∨ cover i (fun _ => 2) 2

/-- Neither type of support cover exists on any of the three labelled graphs. -/
def H3 : Prop :=
  let graph : Fin 3 → Array Nat := ![#[242,205,170,86,105,149,27,39],
      #[240,204,170,86,105,149,27,39], #[236,220,179,115,46,29,139,71]]
    let cover (i : Fin 3) (cap : Fin 8 → Nat) (b : Nat) :=
      let adj (u v : Nat) := ((graph i)[u]?.getD 0).testBit v
      let V := List.range 8
      let pairs := (V.product V).filter fun (u,v) => decide (u < v) && adj u v
      let tri := pairs.flatMap fun (u,v) => V.filterMap fun w =>
        if v < w ∧ adj u w ∧ adj v w then some (u,v,w) else none
      let forced := pairs.filter fun (u,v) =>
        V.any (fun w => adj u w && adj v w) && V.any (fun w => !adj u w && !adj v w)
      ∃ ms : List Nat,
        (∀ m ∈ ms, m ∈ (List.range 256).filter fun m =>
          tri.all fun (u,v,w) => !(m.testBit u && m.testBit v && m.testBit w)) ∧
        (∀ p ∈ forced, ∃ m ∈ ms, (m.testBit p.1 && m.testBit p.2) = true) ∧
        (∀ v : Fin 8, ms.countP (fun m => m.testBit v.val) ≤ cap v) ∧
        ms.countP (fun m => decide (3 ≤ (V.filter m.testBit).length)) ≤ b
    ∀ i : Fin 3, (∀ x : Fin 8, ¬ cover i (fun y => if y = x then 1 else 2) 8) ∧ ¬ cover i (fun _ => 2) 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro boundary extract excluded G hK4 _ _ hNo14
  dsimp only
  intro I hI hLocal hSize
  by_contra hLow
  have h51 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hLow)
  obtain ⟨hOrder, hEdges⟩ := boundary G hK4 hNo14 I hI hSize hLocal h51
  obtain ⟨i, ⟨x, hCover⟩ | hCover⟩ := extract G hK4 hNo14 I hI hSize hLocal h51 hOrder hEdges
  · exact (excluded i).1 x hCover
  · exact (excluded i).2 hCover

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1
