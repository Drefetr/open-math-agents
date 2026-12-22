import order67_lean.r13survival.Certificate

/-! Only the nine end is needed to certify the four forbidden mixed
labels. The degree-five test on a nine-nine edge is separate. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

variable {Q : Host} {x : V} {n : Nat} {L : Link n}

def forbidden (p j : Nat) : Prop := (p = 3 ∧ j = 0) ∨ (p = 4 ∧ j ≤ 2)

noncomputable def commonHeavy (Q : Host) (x y : V) :=
  count (fun z => shared Q x y z ∧ 9 ≤ degree Q z)

def NineTests (Q : Host) : Prop :=
  ∀ x y, Q.adj x y → degree Q x = 9 →
    (degree Q y = 8 → ¬ forbidden (count (shared Q x y)) (commonHeavy Q x y)) ∧
    (degree Q y = 9 → count (shared Q x y) ≠ 5)

noncomputable def Link.heavyDegree (L : Link n) (i : Fin n) :=
  count (fun j => L.adj i j ∧ L.heavy j)

def Link.must (L : Link n) (i : Fin n) : Prop :=
  (n = 8 ∧ L.heavy i ∧ forbidden (L.deg i) (L.heavyDegree i)) ∨
    (n = 9 ∧ L.deg i = 5)

structure LightFilters (L : Link n) : Prop where
  four : ∀ i, L.w i = 0 → L.deg i ≤ 4
  eight : n = 8 → ∀ i, L.w i = 0 → L.deg i ≤ 3 ∧
    count (fun j => L.adj i j ∧ L.w j = 0) ≤ 1
  nine : n = 9 → ∀ i, L.w i = 0 → ¬ forbidden (L.deg i) (L.heavyDegree i)

theorem Numbering.degree_eq (a : Numbering Q x L) (i : Fin n) :
    count (shared Q x (a.f i)) = L.deg i := (a.neighbours i).card

theorem Numbering.commonHeavy_eq (a : Numbering Q x L) (i : Fin n) :
    commonHeavy Q x (a.f i) = L.heavyDegree i := by
  have h : Image a (fun z => shared Q x (a.f i) z ∧ 9 ≤ degree Q z)
      (fun j => L.adj i j ∧ L.heavy j) := by
    refine ⟨fun _ hz => hz.1.1,fun j => and_congr ((a.neighbours i).2 j) ?_⟩
    rw [a.label,Link.heavy]
    omega
  exact h.card

theorem reverse_common (Q : Host) (x y : V) : commonHeavy Q x y = commonHeavy Q y x := by
  unfold commonHeavy
  rw [shared_comm Q x y]

theorem Numbering.light_filters (a : Numbering Q x L)
    (tests : RootTests Q) (diamond : DiamondFree Q) (nine : NineTests Q) : LightFilters L := by
  constructor
  · intro i zero
    have xy := a.adj i
    have dy : degree Q (a.f i) = 8 := by rw [a.label,zero]
    obtain ⟨R,⟨b⟩⟩ := number_neighbours tests.caps (a.f i)
    have st := (tests.shape _ ⟨x,Q.symm xy⟩ b).strong
    have bound : count (shared Q (a.f i) x) + 4 ≤ degree Q (a.f i) :=
      (b.all.strong_eq.mpr st).codegree tests.four (Q.symm xy)
    rw [shared_comm,a.degree_eq,dy] at bound
    omega
  · intro eight i zero
    have dx := a.size.trans eight
    have dy : degree Q (a.f i) = 8 := by rw [a.label,zero]
    have two : Image a (fun z => Q.adj x z ∧ Q.adj (a.f i) z ∧ degree Q z = 8)
        (fun j => L.adj i j ∧ L.w j = 0) := by
      refine ⟨fun _ h => h.1,?_⟩
      intro j
      simp [a.adj j,a.edge i j,a.label]
    rw [← a.degree_eq,← two.card]
    exact ⟨tests.light _ _ (a.adj i) dx dy,diamond _ _ (a.adj i) dx dy⟩
  · intro eq i zero
    rw [← a.degree_eq,← a.commonHeavy_eq]
    exact (nine _ _ (a.adj i) (a.size.trans eq)).1 (by rw [a.label,zero])

theorem Numbering.must_large (a : Numbering Q x L) (nine : NineTests Q)
    (filters : LightFilters L) (i : Fin n) (required : L.must i) : 2 ≤ L.w i := by
  rcases required with ⟨eight,heavy,forbid⟩|⟨eq,five⟩
  · have hi : 1 ≤ L.w i := heavy
    have ne : L.w i ≠ 1 := by
      intro one
      have dy : degree Q (a.f i) = 9 := by rw [a.label,one]
      have ok := (nine _ _ (Q.symm (a.adj i)) dy).1 (a.size.trans eight)
      rw [shared_comm,reverse_common,a.degree_eq,a.commonHeavy_eq] at ok
      exact ok forbid
    omega
  · have ne : L.w i ≠ 0 := fun z => by have := filters.four i z; omega
    have other : L.w i ≠ 1 := by
      intro one
      have ok := (nine _ _ (a.adj i) (a.size.trans eq)).2 (by rw [a.label,one])
      rw [a.degree_eq] at ok
      exact ok five
    omega

/-- The small ledger may certify the precise heavy mask and a subset
of the stated forced bits. Weight-two conclusions are then automatic. -/
def SmallLedger (matrices : Matrices) (inputs : InputsList) : Prop :=
  ∀ Q, RootTests Q → DiamondFree Q →
    ∀ n, 8 ≤ n → n ≤ 9 → ∀ b ∈ matrices n, ∀ w : Fin n → Nat,
    let L : Link n := ⟨matrixEdge b,w⟩
    ∀ x, Numbering Q x L → LightFilters L →
    ∃ h f, (⟨b,h,f⟩ : Seed n) ∈ inputs n ∧ ∀ i : Fin n,
      (h.testBit i.val = true ↔ L.heavy i) ∧ (f.testBit i.val = true → L.must i)

theorem masks_of_nine {matrices : Matrices} {inputs : InputsList}
    (ledger : SmallLedger matrices inputs)
    (testNine : ∀ Q, RootTests Q → DiamondFree Q → NineTests Q)
    (tests : RootTests Q) (diamond : DiamondFree Q) : SmallMasks matrices inputs Q := by
  intro n lo hi b hb w x a
  have nine := testNine _ tests diamond
  have filters := a.light_filters tests diamond nine
  obtain ⟨h,f,mem,bits⟩ := ledger _ tests diamond _ lo hi _ hb w x a filters
  exact ⟨h,f,mem,fun i => ⟨(bits i).1,fun bit =>
    a.must_large nine filters i ((bits i).2 bit)⟩⟩

/-- The large branch of Gen.cpp reads only the adjacency matrix.
The two dummy masks are never consulted at these orders. -/
def seedInputs (matrices : Matrices) (small : InputsList) : InputsList :=
  fun n => if n ≤ 9 then small n else (matrices n).map fun b => ⟨b,0,0⟩

def Certificate.of_tables {matrices : Matrices} {small : InputsList} {raw rows : List Row}
    (census : Census matrices) (masks : MaskCoverage matrices small)
    (emits : Emits (seedInputs matrices small) raw) (steps : Prunes raw rows) :
    Certificate rows where
  matrices := matrices
  inputs := seedInputs matrices small
  raw := raw
  census := census
  small := by
    intro Q tests m n lo hi b hb w x a
    rw [seedInputs,if_pos hi]
    exact masks Q tests m n lo hi b hb w x a
  large := by
    intro n lo _ b hb
    rw [seedInputs,if_neg (by omega : ¬ n ≤ 9)]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩
  emits := emits
  trace := steps

end Erdos151.Order67.R13
