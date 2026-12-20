import order67_lean.hall27.Base

/-! An ambient independent selection at a single anchor.
A pair is enough for three, four or five marked singles. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

theorem independent_pair {G : Host} {T : Set67}
    (tri : ∀ i, T i → ∀ j, T j → ∀ k, T k → ¬ Tri G i j k)
    (lo : 3 ≤ count T) :
    ∃ U : Set67, (∀ y, U y → T y) ∧ Independent G U ∧ 2 ≤ count U := by
  have pair : ∃ i j, T i ∧ T j ∧ i ≠ j ∧ ¬ G.adj i j := by
    apply Classical.byContradiction
    intro no
    have edge (i j) (a : T i) (b : T j) (ne : i ≠ j) : G.adj i j :=
      Classical.byContradiction fun n => no ⟨i,j,a,b,ne,n⟩
    have two : ∃ i j, T i ∧ T j ∧ i ≠ j := by
      apply Classical.byContradiction
      intro single
      have someT : ∃ i, T i := by
        apply Classical.byContradiction
        intro empty
        have := count_empty (S := T) (fun i hi => empty ⟨i,hi⟩)
        omega
      obtain ⟨i,a⟩ := someT
      have small := count_mono (S := T) (T := fun j => j = i) (fun j b =>
        Classical.byContradiction fun ne => single ⟨j,i,b,a,ne⟩)
      rw [count_singleton] at small
      omega
    obtain ⟨i,j,a,b,ne⟩ := two
    have cover := count_cover_le (U := T) (S := fun k => k = i) (T := fun k => k = j)
      (by
        intro k c
        by_cases ki : k = i
        · exact .inl ki
        by_cases kj : k = j
        · exact .inr kj
        exact (tri i a j b k c ⟨edge i j a b ne,edge j k b c (Ne.symm kj),edge k i c a ki⟩).elim)
    rw [count_singleton,count_singleton] at cover
    omega
  obtain ⟨i,j,a,b,ne,miss⟩ := pair
  let U := fun y => y = i ∨ y = j
  refine ⟨U,fun _ h => h.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b),?_,?_⟩
  · rintro y z (rfl|rfl) (rfl|rfl)
    · exact G.loopless _
    · exact miss
    · exact fun e => miss (G.symm e)
    · exact G.loopless _
  · have low := count_disjoint_le (S := fun y => y = i) (T := fun y => y = j) (U := U)
      (fun _ e => .inl e) (fun _ e => .inr e) (fun _ e f => ne (e.symm.trans f))
    rw [count_singleton,count_singleton] at low
    exact low

theorem choose_singles {G : Host} {T : Set67} {x : V}
    (h4 : K4Free G) (sub : ∀ y, T y → G.adj x y) (hi : count T ≤ 5) :
    ∃ U : Set67, (∀ y, U y → T y) ∧ Independent G U ∧
      2 * count T ≤ 5 * count U ∧ count T ≤ 2 * count U + (if count T = 5 then 1 else 0) := by
  by_cases lo : 3 ≤ count T
  · obtain ⟨U,le,ind,n⟩ := independent_pair (G := G) (fun i a j b k c =>
      h4 x i j k (sub i a) (sub j b) (sub k c)) lo
    exact ⟨U,le,ind,by omega,by split <;> omega⟩
  · obtain ⟨U,le,n⟩ := select (Nat.min_le_right 1 (count T))
    have ind : Independent G U := fun i j a b e => G.loopless j
      ((one (by omega : count U ≤ 1) a b) ▸ e)
    exact ⟨U,le,ind,by omega,by split <;> omega⟩

end Erdos151.Order67.LocalHall
