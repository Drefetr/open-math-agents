import Order67ThirteenHighElevenGradeTenTerminalPropagation
import Order67ThirteenHighElevenZeroSixSpokeNinePure

/-! The concrete high graph from catalogue index 20,793,605, with labels A–M
represented by `Fin 13`. The bit pattern is the star M--(G,...,L) together
with the three complete pair blocks GH--EF, IJ--CD and KL--AB. -/
namespace Erdos151.Order67.RankElevenLastShape

open Finset SimpleGraph
open ManyHigh (bareRow)

def codeIs01 (i : Fin 13) : Prop := i.val = 0 ∨ i.val = 1
def codeIs23 (i : Fin 13) : Prop := i.val = 2 ∨ i.val = 3
def codeIs45 (i : Fin 13) : Prop := i.val = 4 ∨ i.val = 5
def codeIs67 (i : Fin 13) : Prop := i.val = 6 ∨ i.val = 7
def codeIs89 (i : Fin 13) : Prop := i.val = 8 ∨ i.val = 9
def codeIsAB (i : Fin 13) : Prop := i.val = 10 ∨ i.val = 11

def gradeTen20793605Edge (i j : Fin 13) : Prop :=
  ((i.val = 12 ∧ 6 ≤ j.val ∧ j.val ≤ 11) ∨
    (j.val = 12 ∧ 6 ≤ i.val ∧ i.val ≤ 11)) ∨
  ((codeIs67 i ∧ codeIs45 j) ∨ (codeIs45 i ∧ codeIs67 j)) ∨
  ((codeIs89 i ∧ codeIs23 j) ∨ (codeIs23 i ∧ codeIs89 j)) ∨
  ((codeIsAB i ∧ codeIs01 j) ∨ (codeIs01 i ∧ codeIsAB j))

local instance gradeTen20793605EdgeDecidable (i j : Fin 13) :
    Decidable (gradeTen20793605Edge i j) := by
  unfold gradeTen20793605Edge codeIs01 codeIs23 codeIs45 codeIs67 codeIs89 codeIsAB
  infer_instance

def gradeTen20793605BitIndex (i j : Fin 13) : Nat :=
  if i.val < j.val then j.val*(j.val-1)/2+i.val
  else i.val*(i.val-1)/2+j.val

def gradeTen20793605Bit (i j : Fin 13) : Bool :=
  if i = j then false else Nat.testBit 0x3f00018060c0c6180000 (gradeTen20793605BitIndex i j)

theorem gradeTen20793605Edge_bits (i j : Fin 13) :
    gradeTen20793605Edge i j ↔ gradeTen20793605Bit i j = true := by
  fin_cases i <;> fin_cases j <;> decide

def gradeTen20793605X (i : Fin 6) : Fin 13 := ⟨i.val, by omega⟩

def gradeTen20793605D₀ (i : Fin 6) : Fin 13 :=
  ⟨if i.val < 2 then 10 else if i.val < 4 then 8 else 6, by split_ifs <;> omega⟩

def gradeTen20793605Dvertex (i : Fin 6) : Fin 13 := ⟨6 + i.val, by omega⟩

def gradeTen20793605D₁ (i : Fin 6) : Fin 13 :=
  ⟨(if i.val < 2 then 10 else if i.val < 4 then 8 else 6) + 1,
    by split_ifs <;> omega⟩

def gradeTen20793605XMate₀ (i : Fin 6) : Fin 13 :=
  ⟨if i.val < 2 then 4 else if i.val < 4 then 2 else 0,
    by split_ifs <;> omega⟩

def gradeTen20793605XMate₁ (i : Fin 6) : Fin 13 :=
  ⟨(if i.val < 2 then 4 else if i.val < 4 then 2 else 0) + 1,
    by split_ifs <;> omega⟩

def gradeTen20793605DLabels : Finset (Fin 13) := {6,7,8,9,10,11}
def gradeTen20793605XLabels : Finset (Fin 13) := {0,1,2,3,4,5}

theorem gradeTen20793605_x_pair_row (i : Fin 6) (j : Fin 13) :
    gradeTen20793605Edge (gradeTen20793605X i) j ↔
      j = gradeTen20793605D₀ i ∨ j = gradeTen20793605D₁ i := by
  fin_cases i <;> fin_cases j <;>
    decide

theorem gradeTen20793605_d_vertex_pair_row (i : Fin 6) (j : Fin 13) :
    gradeTen20793605Edge (gradeTen20793605Dvertex i) j ↔
      j = ⟨12, by omega⟩ ∨ j = gradeTen20793605XMate₀ i ∨
        j = gradeTen20793605XMate₁ i := by
  fin_cases i <;> fin_cases j <;>
    decide

theorem gradeTen20793605_center_row (j : Fin 13) :
    gradeTen20793605Edge (⟨12, by omega⟩ : Fin 13) j ↔
      j ∈ gradeTen20793605DLabels := by
  fin_cases j <;> decide

theorem gradeTen20793605_center_D_edge (j : Fin 13)
    (h : 6 ≤ j.val) (h' : j.val ≤ 11) :
    gradeTen20793605Edge (⟨12, by omega⟩ : Fin 13) j := by
  simp [gradeTen20793605Edge]
  exact Or.inl ⟨h,h'⟩

theorem gradeTen20793605_D_bounds (i : Fin 6) :
    6 ≤ (gradeTen20793605D₀ i).val ∧ (gradeTen20793605D₁ i).val ≤ 11 := by
  by_cases h2 : i.val < 2
  · simp [gradeTen20793605D₀,gradeTen20793605D₁,h2]
  · by_cases h4 : i.val < 4
    · simp [gradeTen20793605D₀,gradeTen20793605D₁,h2,h4]
    · simp [gradeTen20793605D₀,gradeTen20793605D₁,h2,h4]

theorem gradeTen20793605_D_index (i : Fin 13) (h : 6 ≤ i.val) (h' : i.val ≤ 11) :
    gradeTen20793605Edge (⟨12, by omega⟩ : Fin 13) i :=
  gradeTen20793605_center_D_edge i h h'

structure LabelledGradeTen20793605 (G : SimpleGraph (Fin 67))
    (H : Finset (Fin 67)) where
  label : Fin 13 ↪ Fin 67
  image : univ.map label = H
  actualBits : ∀ i j, Bare G (label i) (label j) ↔ gradeTen20793605Bit i j = true

namespace LabelledGradeTen20793605

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
variable (L : LabelledGradeTen20793605 G H)

theorem actualBare (i j : Fin 13) :
    Bare G (L.label i) (L.label j) ↔ gradeTen20793605Edge i j :=
  (L.actualBits i j).trans (gradeTen20793605Edge_bits i j).symm

theorem label_mem (i : Fin 13) : L.label i ∈ H := by
  have hmem : L.label i ∈ univ.map L.label :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  simpa only [L.image] using hmem

theorem member_label {x : Fin 67} (hx : x ∈ H) : ∃ i : Fin 13, L.label i = x := by
  rw [← L.image] at hx
  simpa using hx

noncomputable def Dvertices : Finset (Fin 67) :=
  gradeTen20793605DLabels.map L.label

noncomputable def Xvertices : Finset (Fin 67) :=
  gradeTen20793605XLabels.map L.label

theorem exact_X_row (i : Fin 6) :
    bareRow G (L.label (gradeTen20793605X i)) ∩ H =
      {L.label (gradeTen20793605D₀ i),L.label (gradeTen20793605D₁ i)} := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨j,rfl⟩ := L.member_label (mem_inter.mp hy).2
    have hEdge : gradeTen20793605Edge (gradeTen20793605X i) j :=
      (L.actualBare _ _).mp (mem_filter.mp (mem_inter.mp hy).1).2
    rcases (gradeTen20793605_x_pair_row i j).mp hEdge with h | h
    · simp [h]
    · simp [h]
  · intro hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with hy | hy
    · subst y
      have hCode : gradeTen20793605Edge (gradeTen20793605X i)
          (gradeTen20793605D₀ i) := by
        have h := (gradeTen20793605_x_pair_row i (gradeTen20793605D₀ i)).mpr (Or.inl rfl)
        exact h
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.actualBare _ _).mpr hCode⟩,
          L.label_mem _⟩
    · subst y
      have hCode : gradeTen20793605Edge (gradeTen20793605X i)
          (gradeTen20793605D₁ i) := by
        exact (gradeTen20793605_x_pair_row i (gradeTen20793605D₁ i)).mpr (Or.inr rfl)
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.actualBare _ _).mpr hCode⟩,
          L.label_mem _⟩

theorem exact_center_row :
    bareRow G (L.label ⟨12, by omega⟩) ∩ H = L.Dvertices := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨j,rfl⟩ := L.member_label (mem_inter.mp hy).2
    have hEdge : gradeTen20793605Edge ⟨12, by omega⟩ j :=
      (L.actualBare _ _).mp (mem_filter.mp (mem_inter.mp hy).1).2
    exact Finset.mem_map.mpr ⟨j,(gradeTen20793605_center_row j).mp hEdge,rfl⟩
  · intro hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have hEdge : gradeTen20793605Edge ⟨12, by omega⟩ j :=
      (gradeTen20793605_center_row j).mpr hj
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.actualBare _ _).mpr hEdge⟩,
       L.label_mem _⟩

theorem exact_D_row_subset (i : Fin 6) :
    bareRow G (L.label (gradeTen20793605Dvertex i)) ∩ H ⊆
      {L.label ⟨12, by omega⟩,
       L.label (gradeTen20793605XMate₀ i),
       L.label (gradeTen20793605XMate₁ i)} := by
  classical
  intro y hy
  obtain ⟨j,rfl⟩ := L.member_label (mem_inter.mp hy).2
  have hEdge : gradeTen20793605Edge (gradeTen20793605Dvertex i) j :=
    (L.actualBare _ _).mp (mem_filter.mp (mem_inter.mp hy).1).2
  rcases (gradeTen20793605_d_vertex_pair_row i j).mp hEdge with h | h | h
  · subst j
    simp
  · subst j
    simp
  · subst j
    simp

theorem exact_D_row (i : Fin 6) :
    bareRow G (L.label (gradeTen20793605Dvertex i)) ∩ H =
      {L.label ⟨12, by omega⟩,
       L.label (gradeTen20793605XMate₀ i),
       L.label (gradeTen20793605XMate₁ i)} := by
  classical
  ext y
  constructor
  · intro hy
    exact L.exact_D_row_subset i hy
  · intro hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with hy | hy | hy
    · subst y
      have hCode := (gradeTen20793605_d_vertex_pair_row i ⟨12,by omega⟩).mpr (Or.inl rfl)
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.actualBare _ _).mpr hCode⟩,
          L.label_mem _⟩
    · subst y
      have hCode := (gradeTen20793605_d_vertex_pair_row i (gradeTen20793605XMate₀ i)).mpr
        (Or.inr (Or.inl rfl))
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.actualBare _ _).mpr hCode⟩,
          L.label_mem _⟩
    · subst y
      have hCode := (gradeTen20793605_d_vertex_pair_row i (gradeTen20793605XMate₁ i)).mpr
        (Or.inr (Or.inr rfl))
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.actualBare _ _).mpr hCode⟩,
          L.label_mem _⟩

theorem d_spokes_eq_six
    (hSpokeCap : ∀ z ∈ H, ElevenHighThirteen.spokes G H z ≤ 6)
    (hHighLower : ∀ z ∈ H, 9 ≤ bareDegree G z)
    {i : Fin 6} :
    bareDegree G (L.label (gradeTen20793605Dvertex i)) = 9 ∧
      ElevenHighThirteen.spokes G H (L.label (gradeTen20793605Dvertex i)) = 6 := by
  let d := L.label (gradeTen20793605Dvertex i)
  let C : Finset (Fin 67) :=
    {L.label ⟨12, by omega⟩,
     L.label (gradeTen20793605XMate₀ i),
     L.label (gradeTen20793605XMate₁ i)}
  have hCardC : C.card = 3 := by
    have h0 : (L.label ⟨12, by omega⟩ : Fin 67) ≠ L.label (gradeTen20793605XMate₀ i) := by
      intro h
      have hv := congrArg Fin.val (L.label.injective h)
      fin_cases i <;> norm_num [gradeTen20793605XMate₀] at hv
    have h1 : (L.label ⟨12, by omega⟩ : Fin 67) ≠ L.label (gradeTen20793605XMate₁ i) := by
      intro h
      have hv := congrArg Fin.val (L.label.injective h)
      fin_cases i <;> norm_num [gradeTen20793605XMate₁] at hv
    have h2 : (L.label (gradeTen20793605XMate₀ i) : Fin 67) ≠
        L.label (gradeTen20793605XMate₁ i) := by
      intro h
      have hv := congrArg Fin.val (L.label.injective h)
      fin_cases i <;> norm_num [gradeTen20793605XMate₀,gradeTen20793605XMate₁] at hv
    have hM0not : L.label (gradeTen20793605XMate₀ i) ∉
        ({L.label (gradeTen20793605XMate₁ i)} : Finset (Fin 67)) := by
      simp [h2]
    have hCenterNot : L.label ⟨12, by omega⟩ ∉
        insert (L.label (gradeTen20793605XMate₀ i))
          ({L.label (gradeTen20793605XMate₁ i)} : Finset (Fin 67)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      intro h
      rcases h with h | h
      · exact h0 h
      · exact h1 h
    unfold C
    rw [card_insert_of_notMem hCenterNot,card_insert_of_notMem hM0not]
    simp
  have hRow := L.exact_D_row i
  have hCardRow : (bareRow G d ∩ H).card = 3 := by
    rw [hRow]
    simpa [C] using hCardC
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
  change (bareRow G d ∩ H).card + ElevenHighThirteen.spokes G H d = bareDegree G d at hCut
  have hdH := L.label_mem (gradeTen20793605Dvertex i)
  have hSp := hSpokeCap d hdH
  have hLow := hHighLower d hdH
  rw [hCardRow] at hCut
  have hEq : 3 + ElevenHighThirteen.spokes G H d = bareDegree G d := hCut
  have hSpokeLower : 6 ≤ ElevenHighThirteen.spokes G H d := by omega
  have hSpokeEq : ElevenHighThirteen.spokes G H d = 6 := by omega
  have hDegreeEq : bareDegree G d = 9 := by omega
  exact ⟨hDegreeEq,hSpokeEq⟩

theorem x_pair_bounds (i : Fin 6) :
    gradeTen20793605D₀ i ∈ gradeTen20793605DLabels ∧
    gradeTen20793605D₁ i ∈ gradeTen20793605DLabels := by
  fin_cases i <;> decide

noncomputable def labelled_shape : TriplePair20793605Shape G H where
  p := L.label ⟨12,by omega⟩
  D := L.Dvertices
  X := L.Xvertices
  p_mem := L.label_mem _
  partition := by
    apply Finset.ext
    intro y
    constructor
    · intro hy
      obtain ⟨i,rfl⟩ := L.member_label hy
      by_cases hi12 : i.val = 12
      · have hi : i = (12 : Fin 13) := Fin.ext hi12
        subst i
        simp [Dvertices,Xvertices]
      · by_cases hiD : 6 ≤ i.val
        · have hiD' : i.val ≤ 11 := by omega
          have hiMem : i ∈ gradeTen20793605DLabels := by
            simp [gradeTen20793605DLabels]
            omega
          have hiVert : L.label i ∈ L.Dvertices := by
            exact Finset.mem_map.mpr ⟨i,hiMem,rfl⟩
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hiVert)))
        · have hiX : i.val < 6 := by omega
          have hiMem : i ∈ gradeTen20793605XLabels := by
            simp [gradeTen20793605XLabels]
            omega
          have hiVert : L.label i ∈ L.Xvertices := by
            exact Finset.mem_map.mpr ⟨i,hiMem,rfl⟩
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hiVert)))
    · intro hy
      rcases Finset.mem_insert.mp hy with h | hy
      · subst y
        exact L.label_mem _
      · rcases Finset.mem_union.mp hy with hd | hx
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
          exact L.label_mem i
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
          exact L.label_mem i
  d_card := by
    simp [Dvertices,gradeTen20793605DLabels,Finset.card_map]
  x_card := by
    simp [Xvertices,gradeTen20793605XLabels,Finset.card_map]
  p_not_D := by
    intro hp
    obtain ⟨i,hi,heq⟩ := Finset.mem_map.mp hp
    have hEq := L.label.injective heq
    have hval := congrArg Fin.val hEq
    simp [gradeTen20793605DLabels] at hi
    simp at hval
    omega
  p_not_X := by
    intro hp
    obtain ⟨i,hi,heq⟩ := Finset.mem_map.mp hp
    have hEq := L.label.injective heq
    have hval := congrArg Fin.val hEq
    simp [gradeTen20793605XLabels] at hi
    simp at hval
    omega
  disjoint_DX := by
    apply Finset.disjoint_left.mpr
    intro y hyD hyX
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hyD
    obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp hyX
    have hEq : j = i := L.label.injective hij
    have hI := congrArg Fin.val hEq
    simp [gradeTen20793605DLabels] at hi
    simp [gradeTen20793605XLabels] at hj
    omega
  p_bare_D := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
    have hiLow : 6 ≤ i.val := by
      simp [gradeTen20793605DLabels] at hi
      omega
    have hiHigh : i.val ≤ 11 := by
      simp [gradeTen20793605DLabels] at hi
      omega
    exact (L.actualBare _ _).mpr (gradeTen20793605_center_D_edge i hiLow hiHigh)
  X_pair_rows := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    have hiSmall : i.val < 6 := by
      simp [gradeTen20793605XLabels] at hi
      omega
    let i6 : Fin 6 := ⟨i.val,hiSmall⟩
    have hIx : gradeTen20793605X i6 = i := by ext; rfl
    refine ⟨L.label (gradeTen20793605D₀ i6),L.label (gradeTen20793605D₁ i6),?_,?_,?_,?_,?_,?_⟩
    · intro hEq
      have hVal := congrArg Fin.val (L.label.injective hEq)
      have hStep : (gradeTen20793605D₀ i6).val + 1 = (gradeTen20793605D₁ i6).val := by
        simp [gradeTen20793605D₀,gradeTen20793605D₁]
      omega
    · exact Finset.mem_map.mpr ⟨_,(x_pair_bounds i6).1,rfl⟩
    · exact Finset.mem_map.mpr ⟨_,(x_pair_bounds i6).2,rfl⟩
    · exact (L.actualBare _ _).mpr (gradeTen20793605_center_D_edge _
        (gradeTen20793605_D_bounds i6).1
        (by
          have hb := gradeTen20793605_D_bounds i6
          have hs : (gradeTen20793605D₀ i6).val + 1 = (gradeTen20793605D₁ i6).val := by
            simp [gradeTen20793605D₀,gradeTen20793605D₁]
          omega))
    · exact (L.actualBare _ _).mpr (gradeTen20793605_center_D_edge _
        (by
          have hb := gradeTen20793605_D_bounds i6
          have hs : (gradeTen20793605D₀ i6).val + 1 = (gradeTen20793605D₁ i6).val := by
            simp [gradeTen20793605D₀,gradeTen20793605D₁]
          omega)
        (gradeTen20793605_D_bounds i6).2)
    · simpa [hIx] using (L.exact_X_row i6)

theorem hTwoShape_of_labelled_20793605
    {x : Fin 67} (hx : x ∈ H) (hxp : x ≠ L.label ⟨12,by omega⟩)
    (hpx : ¬ G.Adj (L.label ⟨12,by omega⟩) x) :
    (bareRow G x ∩ H).card = 2 ∧
      ∀ y ∈ bareRow G x ∩ H, Bare G (L.label ⟨12,by omega⟩) y := by
  exact hTwoShape_of_triple_pair_20793605 L.labelled_shape hx hxp hpx

theorem labelled_20793605_grade_ten_six_spoke_close
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 11)
    (hSpokeCap : ∀ z ∈ H, ElevenHighThirteen.spokes G H z ≤ 6)
    (hHighLower : ∀ z ∈ H, 9 ≤ bareDegree G z)
    (hUnique : ∀ z ∈ H, z ≠ L.label ⟨12,by omega⟩ → bareDegree G z ≤ 9)
    (hp10 : bareDegree G (L.label ⟨12,by omega⟩) = 10)
    (hLocal : OrdinaryLocal G (bareRow G (L.label ⟨12,by omega⟩))) : False := by
  classical
  let s := L.labelled_shape
  let p := L.label ⟨12,by omega⟩
  have hPCut := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  have hPRow : (bareRow G p ∩ H).card = 6 := by
    rw [L.exact_center_row]
    exact s.d_card
  change (bareRow G p ∩ H).card + ElevenHighThirteen.spokes G H p = bareDegree G p at hPCut
  rw [hPRow,hp10] at hPCut
  have hpSpoke : ElevenHighThirteen.spokes G H p = 4 := by omega
  have hGradeWeight : ∀ y ∈ H,
      bareDegree G y ≤ 9 + (6 - ElevenHighThirteen.spokes G H y) := by
    intro y hy
    by_cases hyP : y = p
    · subst y
      rw [hp10,hpSpoke]
      omega
    · have h := hUnique y hy hyP
      have hs := hSpokeCap y hy
      omega
  have hDpure : ∀ z ∈ s.D, PureAt G z ∧ bareDegree G z = 9 := by
    intro z hz
    obtain ⟨j,hj,hzEq⟩ := Finset.mem_map.mp hz
    have hjBounds : 6 ≤ j.val ∧ j.val ≤ 11 := by
      simp [gradeTen20793605DLabels] at hj
      omega
    let i : Fin 6 := ⟨j.val - 6, by omega⟩
    have hji : gradeTen20793605Dvertex i = j := by
      apply Fin.ext
      simp [i,gradeTen20793605Dvertex]
      omega
    have hzEq' : L.label (gradeTen20793605Dvertex i) = z := by
      rw [hji]
      exact hzEq
    obtain ⟨hz9,hz6Label⟩ := L.d_spokes_eq_six hSpokeCap hHighLower (i := i)
    have hPure := rank_eleven_six_spoke_nine_six_pure ctx hH ha hSpokeCap hGradeWeight
      (L.label_mem (gradeTen20793605Dvertex i)) hz9 hz6Label
    have hPureZ : PureAt G z := by simpa [hzEq'] using hPure
    have hz9Z : bareDegree G z = 9 := by rw [← hzEq']; exact hz9
    exact ⟨hPureZ,hz9Z⟩
  apply grade_ten_six_pure_nines_impossible ctx hp10 hLocal s.D s.d_card
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(s.p_bare_D z hz)⟩
  · exact hDpure

/-- Original graph closure for the literal 20,793,605 shape. The centre's local
ten is derived from the bit-labelled rows: every other high is in D or X, and
each X vertex has two actual bare (hence ordinary) contacts into D. -/
theorem labelled_20793605_actual_grade_ten_exclusion
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 11)
    (hSpokeCap : ∀ z ∈ H, ElevenHighThirteen.spokes G H z ≤ 6)
    (hHighLower : ∀ z ∈ H, 9 ≤ bareDegree G z)
    (hUnique : ∀ z ∈ H, z ≠ L.label ⟨12,by omega⟩ → bareDegree G z ≤ 9)
    (hp10 : bareDegree G (L.label ⟨12,by omega⟩) = 10) : False := by
  classical
  let s := L.labelled_shape
  let p := L.label ⟨12,by omega⟩
  have hDrow : bareRow G p ∩ H = s.D := L.exact_center_row
  have hDsize : (bareRow G p ∩ H).card = 6 := by
    rw [hDrow]
    exact s.d_card
  have hDcap : ∀ z ∈ s.D, bareDegree G z ≤ 9 := by
    intro z hz
    have hzH : z ∈ H := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
      exact L.label_mem i
    have hzp : z ≠ p := by
      intro h
      have h' : z = s.p := h.trans (show p = s.p from rfl)
      exact s.p_not_D (h' ▸ hz)
    exact hUnique z hzH hzp
  have hDcapActual : ∀ z ∈ bareRow G p ∩ H, bareDegree G z ≤ 9 := by
    intro z hz
    rw [hDrow] at hz
    exact hDcap z hz
  have hBlock : ∀ y ∈ H, y ≠ p → y ∉ s.D →
      2 ≤ (s.D.filter (G.Adj y)).card := by
    intro y hyH hyp hyNotD
    have hyShape : y ∈ insert s.p (s.D ∪ s.X) := by
      simpa only [s.partition] using hyH
    rcases Finset.mem_insert.mp hyShape with hy | hy
    · exact False.elim (hyp hy)
    · rcases Finset.mem_union.mp hy with hyD | hyX
      · exact False.elim (hyNotD hyD)
      · obtain ⟨d₀,d₁,h01,hd₀,hd₁,hp₀,hp₁,hRow⟩ := s.X_pair_rows y hyX
        have hRow₀ : d₀ ∈ bareRow G y ∩ H := by
          rw [hRow]
          simp [h01]
        have hRow₁ : d₁ ∈ bareRow G y ∩ H := by
          rw [hRow]
          simp [h01]
        have hAdj₀ : G.Adj y d₀ := (mem_filter.mp (mem_inter.mp hRow₀).1).2.1
        have hAdj₁ : G.Adj y d₁ := (mem_filter.mp (mem_inter.mp hRow₁).1).2.1
        have hPair : ({d₀,d₁} : Finset (Fin 67)).card = 2 := by simp [h01]
        have hSub : ({d₀,d₁} : Finset (Fin 67)) ⊆ s.D.filter (G.Adj y) := by
          intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · subst z
            exact Finset.mem_filter.mpr ⟨hd₀,hAdj₀⟩
          · subst z
            exact Finset.mem_filter.mpr ⟨hd₁,hAdj₁⟩
        have hCard := Finset.card_le_card hSub
        omega
  have hBlockActual : ∀ y ∈ H, y ≠ p → y ∉ bareRow G p ∩ H →
      2 ≤ ((bareRow G p ∩ H).filter (G.Adj y)).card := by
    intro y hy hne hnot
    have hnotShape : y ∉ s.D := by
      intro hyD
      have hyRow : y ∈ bareRow G p ∩ H := by
        rw [hDrow]
        exact hyD
      apply hnot
      exact hyRow
    have h := hBlock y hy hne hnotShape
    simpa only [← hDrow] using h
  obtain ⟨hLocal,_,_⟩ := centre_local_and_three_nines ctx ha
    (L.label_mem ⟨12,by omega⟩) hp10 hDsize hDcapActual hBlockActual
  exact L.labelled_20793605_grade_ten_six_spoke_close
    ctx hH ha hSpokeCap hHighLower hUnique hp10 hLocal

theorem labelled_20793605_spoke_terminal
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11)
    {z : Fin 67} (hzH : z ∈ H)
    (hp10 : bareDegree G (L.label ⟨12,by omega⟩) = 10)
    (hz9 : bareDegree G z = 9)
    (hpz : L.label ⟨12,by omega⟩ ∈ bareRow G z ∩ H)
    (hZrow : (bareRow G z ∩ H).card = 3)
    (hCap : ∀ y ∈ H, y ≠ L.label ⟨12,by omega⟩ → bareDegree G y ≤ 9) :
    ∃ x ∈ H, ∃ e : LocalEndpoint.Endpoint G H (bareRow G x),
      x ≠ L.label ⟨12,by omega⟩ ∧
      ¬ G.Adj (L.label ⟨12,by omega⟩) x ∧ bareDegree G x = 9 ∧
      e.J.card = 11 ∧ (e.J ∩ H).card = 6 ∧
      (bareRow G x ∩ H) ⊆ e.J ∧ L.label ⟨12,by omega⟩ ∉ e.J ∧
      (∀ y ∈ e.J ∩ H, bareDegree G y = 9) := by
  exact grade_ten_spoke_has_grade_nine_width_six_terminal ctx ha
    (L.label_mem ⟨12,by omega⟩) hzH hp10 hz9 hpz hZrow hCap
    (fun x hx hxp hpx => L.hTwoShape_of_labelled_20793605 hx hxp hpx)

end LabelledGradeTen20793605

#print axioms gradeTen20793605_x_pair_row
#print axioms gradeTen20793605Edge_bits
#print axioms LabelledGradeTen20793605.exact_X_row
#print axioms LabelledGradeTen20793605.labelled_shape
#print axioms LabelledGradeTen20793605.hTwoShape_of_labelled_20793605
#print axioms LabelledGradeTen20793605.labelled_20793605_grade_ten_six_spoke_close
#print axioms LabelledGradeTen20793605.labelled_20793605_actual_grade_ten_exclusion
#print axioms LabelledGradeTen20793605.labelled_20793605_spoke_terminal
end Erdos151.Order67.RankElevenLastShape
