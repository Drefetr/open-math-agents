import Order67PEmptySevenMixedIsolateAllSinglesEncoding

/-! Boolean enumeration for the six-center terminal obstruction. -/

namespace Erdos151.Order67.ThirteenHighThirteen

private def centerVertices : List Nat := List.range 6

private def centerDegree (mask i : Nat) : Nat :=
  (centerVertices.filter (centerEdge mask i)).length

private def centerPair (mask i j : Nat) : Bool :=
  i != j && !centerEdge mask i j &&
    ((centerDegree mask i == 3 && centerDegree mask j == 1) ||
     (centerDegree mask i == 1 && centerDegree mask j == 3)) &&
    centerVertices.all (fun k => k == i || k == j || centerEdge mask k i != centerEdge mask k j)

private def centerCandidate (mask : Nat) : Bool :=
  (centerVertices.all (fun i => centerVertices.any (centerPair mask i)) ||
   centerVertices.all (fun i =>
     ((i == 0 || i == 1) && decide (3 ≤ centerDegree mask i)) ||
     centerVertices.any (fun j =>
       (i == 0 || i == 1 || j == 0 || j == 1) && centerPair mask i j))) &&
  centerVertices.all (fun i => centerVertices.all (fun j => centerVertices.all (fun k =>
    !(centerEdge mask i j && centerEdge mask j k && centerEdge mask k i))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem check_center_blocks (hi : Fin 32) :
    ((List.range 1024).all fun lo => !centerCandidate (1024 * hi.val + lo)) = true := by
  fin_cases hi <;> decide +kernel

#print axioms check_center_blocks



private theorem centerCandidate_eq_false {mask : Nat} (hm : mask < 32768) :
    centerCandidate mask = false := by
  let hi : Fin 32 := ⟨mask / 1024, by omega⟩
  have hlo : mask % 1024 ∈ List.range 1024 := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp (check_center_blocks hi)) _ hlo
  have he : 1024 * hi.val + mask % 1024 = mask := by dsimp [hi]; omega
  rw [he] at h
  simpa using h

def sixCenterDegree (edge : Fin 6 → Fin 6 → Bool) (i : Fin 6) : Nat :=
  ((List.finRange 6).filter (edge i)).length

def sixCenterPair (edge : Fin 6 → Fin 6 → Bool) (i j : Fin 6) : Prop :=
  i ≠ j ∧ edge i j = false ∧
    ((sixCenterDegree edge i = 3 ∧ sixCenterDegree edge j = 1) ∨
     (sixCenterDegree edge i = 1 ∧ sixCenterDegree edge j = 3)) ∧
    ∀ k, k = i ∨ k = j ∨ edge k i ≠ edge k j

theorem six_center_terminal_obstruction (edge : Fin 6 → Fin 6 → Bool)
    (hs : ∀ i j, edge i j = edge j i) (hd : ∀ i, edge i i = false)
    (ht : ∀ i j k, edge i j = false ∨ edge j k = false ∨ edge k i = false)
    (h : (∀ i, ∃ j, sixCenterPair edge i j) ∨
      (∀ i, ((i = 0 ∨ i = 1) ∧ 3 ≤ sixCenterDegree edge i) ∨
        ∃ j, sixCenterPair edge i j ∧ (i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1))) : False := by
  obtain ⟨mask,hm,hEdge⟩ := encode_six_center_edges edge hs hd
  have hRel (i j : Fin 6) : centerEdge mask i.val j.val = edge i j := hEdge i j
  have hDeg (i : Fin 6) : centerDegree mask i.val = sixCenterDegree edge i := by
    change ([0,1,2,3,4,5].filter (centerEdge mask i.val)).length =
      ([0,1,2,3,4,5].filter (edge i)).length
    have e0 : centerEdge mask i.val 0 = edge i 0 := hRel i 0
    have e1 : centerEdge mask i.val 1 = edge i 1 := hRel i 1
    have e2 : centerEdge mask i.val 2 = edge i 2 := hRel i 2
    have e3 : centerEdge mask i.val 3 = edge i 3 := hRel i 3
    have e4 : centerEdge mask i.val 4 = edge i 4 := hRel i 4
    have e5 : centerEdge mask i.val 5 = edge i 5 := hRel i 5
    simp only [List.filter_cons, List.filter_nil, e0,e1,e2,e3,e4,e5]
    cases edge i 0 <;> cases edge i 1 <;> cases edge i 2 <;>
      cases edge i 3 <;> cases edge i 4 <;> cases edge i 5 <;> rfl
  have hPair (i j : Fin 6) (hp : sixCenterPair edge i j) : centerPair mask i.val j.val = true := by
    obtain ⟨hne,hn,hD,hCover⟩ := hp
    simp only [centerPair, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
      Bool.or_eq_true, hRel, hDeg, List.all_eq_true]
    refine ⟨⟨⟨fun he => hne (Fin.ext he),hn⟩,hD⟩,?_⟩
    intro k hk
    have hk6 : k < 6 := List.mem_range.mp hk
    simpa [or_assoc, Fin.ext_iff, hRel ⟨k,hk6⟩ i, hRel ⟨k,hk6⟩ j] using hCover ⟨k,hk6⟩
  have hMember (i : Fin 6) : i.val ∈ centerVertices := List.mem_range.mpr i.isLt
  have hTrue : centerCandidate mask = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.or_eq_true_iff.mpr
      rcases h with hAll | hMixed
      · left
        apply List.all_eq_true.mpr
        intro i hi
        obtain ⟨j,hj⟩ := hAll ⟨i,List.mem_range.mp hi⟩
        exact List.any_eq_true.mpr ⟨j.val,hMember j,hPair _ j hj⟩
      · right
        apply List.all_eq_true.mpr
        intro i hi
        let a : Fin 6 := ⟨i,List.mem_range.mp hi⟩
        apply Bool.or_eq_true_iff.mpr
        rcases hMixed a with ⟨ha,hdeg⟩ | ⟨b,hp,hab⟩
        · left
          change ((a.val == 0 || a.val == 1) && decide (3 ≤ centerDegree mask a.val)) = true
          rw [Bool.and_eq_true_iff,hDeg]
          refine ⟨?_,decide_eq_true hdeg⟩
          rcases ha with he | he
          · exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr (congrArg Fin.val he)))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr (congrArg Fin.val he)))
        · right
          refine List.any_eq_true.mpr ⟨b.val,hMember b,Bool.and_eq_true_iff.mpr ⟨?_,hPair a b hp⟩⟩
          simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]
          rcases hab with he | he | he | he
          · exact Or.inl (congrArg Fin.val he)
          · exact Or.inr (Or.inl (congrArg Fin.val he))
          · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val he)))
          · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val he)))
    · apply List.all_eq_true.mpr
      intro i hi
      apply List.all_eq_true.mpr
      intro j hj
      apply List.all_eq_true.mpr
      intro k hk
      let a : Fin 6 := ⟨i,List.mem_range.mp hi⟩
      let b : Fin 6 := ⟨j,List.mem_range.mp hj⟩
      let c : Fin 6 := ⟨k,List.mem_range.mp hk⟩
      change (!(centerEdge mask a.val b.val && centerEdge mask b.val c.val &&
        centerEdge mask c.val a.val)) = true
      rw [hRel,hRel,hRel]
      rcases ht a b c with he | he | he <;> simp [he]
  rw [centerCandidate_eq_false hm] at hTrue
  contradiction

#print axioms six_center_terminal_obstruction
end Erdos151.Order67.ThirteenHighThirteen
