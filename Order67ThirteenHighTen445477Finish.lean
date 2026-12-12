import Order67ThirteenHighTen445477Callers

/-! Reverse five-high supports for the two exceptional grade-nine row families. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

def reversePair445K : Finset (Fin 13) := {9,11}
def reverseSupport445K : Finset (Fin 13) := {2,3,5,9,11}
def reversePair445L : Finset (Fin 13) := {8,10}
def reverseSupport445L : Finset (Fin 13) := {0,1,4,8,10}
def reversePair477I : Finset (Fin 13) := {7,9}
def reverseSupport477I : Finset (Fin 13) := {2,3,5,7,9}
def reversePair477J : Finset (Fin 13) := {6,8}
def reverseSupport477J : Finset (Fin 13) := {0,1,4,6,8}

private theorem reverse_profile445K (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 10) (hb : b ∈ pairPool Shape445363 10)
    (hab : a ≠ b) (hne : ¬ Shape445363.Adj a b)
    (hEx : excess Shape445363 10
      (highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2)
    (hCap : 44 + excess Shape445363 10
      (highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j)) :
    insert a ({b} : Finset (Fin 13)) = reversePair445K := by
  revert a b
  decide

private theorem reverse_profile445L (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 11) (hb : b ∈ pairPool Shape445363 11)
    (hab : a ≠ b) (hne : ¬ Shape445363.Adj a b)
    (hEx : excess Shape445363 11
      (highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2)
    (hCap : 44 + excess Shape445363 11
      (highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j)) :
    insert a ({b} : Finset (Fin 13)) = reversePair445L := by
  revert a b
  decide

private theorem reverse_profile477I (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 8) (hb : b ∈ pairPool Shape477713 8)
    (hab : a ≠ b) (hne : ¬ Shape477713.Adj a b)
    (hEx : excess Shape477713 8
      (highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2)
    (hCap : 44 + excess Shape477713 8
      (highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j)) :
    insert a ({b} : Finset (Fin 13)) = reversePair477I := by
  revert a b
  decide

private theorem reverse_profile477J (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 9) (hb : b ∈ pairPool Shape477713 9)
    (hab : a ≠ b) (hne : ¬ Shape477713.Adj a b)
    (hEx : excess Shape477713 9
      (highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2)
    (hCap : 44 + excess Shape477713 9
      (highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j)) :
    insert a ({b} : Finset (Fin 13)) = reversePair477J := by
  revert a b
  decide

private theorem support445K_capRelation :
    (∑ j ∈ reverseSupport445K, atlasCap445477 j) =
      44 + excess Shape445363 10 reverseSupport445K := by decide
private theorem support445L_capRelation :
    (∑ j ∈ reverseSupport445L, atlasCap445477 j) =
      44 + excess Shape445363 11 reverseSupport445L := by decide
private theorem support477I_capRelation :
    (∑ j ∈ reverseSupport477I, atlasCap445477 j) =
      44 + excess Shape477713 8 reverseSupport477I := by decide
private theorem support477J_capRelation :
    (∑ j ∈ reverseSupport477J, atlasCap445477 j) =
      44 + excess Shape477713 9 reverseSupport477J := by decide

private theorem reverse_profile445K_actual {G : SimpleGraph (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j)) (J : Finset (Fin 67)) :
    ∀ a b : Fin 13, a ∈ pairPool Shape445363 10 → b ∈ pairPool Shape445363 10 →
      a ≠ b → ¬ Shape445363.Adj a b → excess Shape445363 10 (selectedLabels e J) ≤ 2 →
      44 + excess Shape445363 10 (selectedLabels e J) ≤ (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = reversePair445K := by
  intro a b ha hb hab hne hEx hCap hRep
  have hc : excess Shape445363 10
      (highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 := by
    rw [← hRep]
    exact hEx
  have hcCap : 44 + excess Shape445363 10
      (highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape445363 10 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j) := by
    simpa [hRep] using hCap
  exact reverse_profile445K a b ha hb hab hne hc hcCap

private theorem reverse_profile445L_actual {G : SimpleGraph (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j)) (J : Finset (Fin 67)) :
    ∀ a b : Fin 13, a ∈ pairPool Shape445363 11 → b ∈ pairPool Shape445363 11 →
      a ≠ b → ¬ Shape445363.Adj a b → excess Shape445363 11 (selectedLabels e J) ≤ 2 →
      44 + excess Shape445363 11 (selectedLabels e J) ≤ (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = reversePair445L := by
  intro a b ha hb hab hne hEx hCap hRep
  have hc : excess Shape445363 11
      (highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 := by
    rw [← hRep]
    exact hEx
  have hcCap : 44 + excess Shape445363 11
      (highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape445363 11 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j) := by
    simpa [hRep] using hCap
  exact reverse_profile445L a b ha hb hab hne hc hcCap

private theorem reverse_profile477I_actual {G : SimpleGraph (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j)) (J : Finset (Fin 67)) :
    ∀ a b : Fin 13, a ∈ pairPool Shape477713 8 → b ∈ pairPool Shape477713 8 →
      a ≠ b → ¬ Shape477713.Adj a b → excess Shape477713 8 (selectedLabels e J) ≤ 2 →
      44 + excess Shape477713 8 (selectedLabels e J) ≤ (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = reversePair477I := by
  intro a b ha hb hab hne hEx hCap hRep
  have hc : excess Shape477713 8
      (highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 := by
    rw [← hRep]
    exact hEx
  have hcCap : 44 + excess Shape477713 8
      (highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape477713 8 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j) := by
    simpa [hRep] using hCap
  exact reverse_profile477I a b ha hb hab hne hc hcCap

private theorem reverse_profile477J_actual {G : SimpleGraph (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j)) (J : Finset (Fin 67)) :
    ∀ a b : Fin 13, a ∈ pairPool Shape477713 9 → b ∈ pairPool Shape477713 9 →
      a ≠ b → ¬ Shape477713.Adj a b → excess Shape477713 9 (selectedLabels e J) ≤ 2 →
      44 + excess Shape477713 9 (selectedLabels e J) ≤ (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = reversePair477J := by
  intro a b ha hb hab hne hEx hCap hRep
  have hc : excess Shape477713 9
      (highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 := by
    rw [← hRep]
    exact hEx
  have hcCap : 44 + excess Shape477713 9
      (highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13))) ≤
      (∑ j ∈ highNeighbors Shape477713 9 ∪ insert a ({b} : Finset (Fin 13)), atlasCap445477 j) := by
    simpa [hRep] using hCap
  exact reverse_profile477J a b ha hb hab hne hc hcCap

private theorem reverse_row_445K :
    (highNeighbors Shape445363 10).card = 3 ∧
    (∑ j ∈ highNeighbors Shape445363 10, atlasCap445477 j) ≤ 28 ∧
    highNeighbors Shape445363 10 ∪ reversePair445K = reverseSupport445K := by decide
private theorem reverse_row_445L :
    (highNeighbors Shape445363 11).card = 3 ∧
    (∑ j ∈ highNeighbors Shape445363 11, atlasCap445477 j) ≤ 28 ∧
    highNeighbors Shape445363 11 ∪ reversePair445L = reverseSupport445L := by decide
private theorem reverse_row_477I :
    (highNeighbors Shape477713 8).card = 3 ∧
    (∑ j ∈ highNeighbors Shape477713 8, atlasCap445477 j) ≤ 28 ∧
    highNeighbors Shape477713 8 ∪ reversePair477I = reverseSupport477I := by decide
private theorem reverse_row_477J :
    (highNeighbors Shape477713 9).card = 3 ∧
    (∑ j ∈ highNeighbors Shape477713 9, atlasCap445477 j) ≤ 28 ∧
    highNeighbors Shape477713 9 ∪ reversePair477J = reverseSupport477J := by decide

private theorem reverse_capRel445K :
    (∑ j ∈ reverseSupport445K, atlasCap445477 j) = 44 + excess Shape445363 10 reverseSupport445K := support445K_capRelation
private theorem reverse_capRel445L :
    (∑ j ∈ reverseSupport445L, atlasCap445477 j) = 44 + excess Shape445363 11 reverseSupport445L := support445L_capRelation
private theorem reverse_capRel477I :
    (∑ j ∈ reverseSupport477I, atlasCap445477 j) = 44 + excess Shape477713 8 reverseSupport477I := support477I_capRelation
private theorem reverse_capRel477J :
    (∑ j ∈ reverseSupport477J, atlasCap445477 j) = 44 + excess Shape477713 9 reverseSupport477J := support477J_capRelation

theorem grade_nine_shape445_K_reverse_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (hiH : e 10 ∈ H) (hiGrade : bareDegree G (e 10) = 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e 10 ∉ J ∧ selectedLabels e J = reverseSupport445K ∧
      ∀ j ∈ reverseSupport445K, bareDegree G (e j) = atlasCap445477 j := by
  have hRow := reverse_row_445K
  exact grade_nine_graph_selected_support ctx hH hAlpha hHigh hImage hAdj 10 hiH hiGrade
    reversePair445K reverseSupport445K hRow.1 hRow.2.1 (cap445 ctx hAlpha hImage hAdj)
    cap_budget (reverse_profile445K_actual hAdj) hRow.2.2 reverse_capRel445K

theorem grade_nine_shape445_L_reverse_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (hiH : e 11 ∈ H) (hiGrade : bareDegree G (e 11) = 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e 11 ∉ J ∧ selectedLabels e J = reverseSupport445L ∧
      ∀ j ∈ reverseSupport445L, bareDegree G (e j) = atlasCap445477 j := by
  have hRow := reverse_row_445L
  exact grade_nine_graph_selected_support ctx hH hAlpha hHigh hImage hAdj 11 hiH hiGrade
    reversePair445L reverseSupport445L hRow.1 hRow.2.1 (cap445 ctx hAlpha hImage hAdj)
    cap_budget (reverse_profile445L_actual hAdj) hRow.2.2 reverse_capRel445L

theorem grade_nine_shape477_I_reverse_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (hiH : e 8 ∈ H) (hiGrade : bareDegree G (e 8) = 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e 8 ∉ J ∧ selectedLabels e J = reverseSupport477I ∧
      ∀ j ∈ reverseSupport477I, bareDegree G (e j) = atlasCap445477 j := by
  have hRow := reverse_row_477I
  exact grade_nine_graph_selected_support ctx hH hAlpha hHigh hImage hAdj 8 hiH hiGrade
    reversePair477I reverseSupport477I hRow.1 hRow.2.1 (cap477 ctx hAlpha hImage hAdj)
    cap_budget (reverse_profile477I_actual hAdj) hRow.2.2 reverse_capRel477I

theorem grade_nine_shape477_J_reverse_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (hiH : e 9 ∈ H) (hiGrade : bareDegree G (e 9) = 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e 9 ∉ J ∧ selectedLabels e J = reverseSupport477J ∧
      ∀ j ∈ reverseSupport477J, bareDegree G (e j) = atlasCap445477 j := by
  have hRow := reverse_row_477J
  exact grade_nine_graph_selected_support ctx hH hAlpha hHigh hImage hAdj 9 hiH hiGrade
    reversePair477J reverseSupport477J hRow.1 hRow.2.1 (cap477 ctx hAlpha hImage hAdj)
    cap_budget (reverse_profile477J_actual hAdj) hRow.2.2 reverse_capRel477J
end Erdos151.Order67.RankTenJoint
