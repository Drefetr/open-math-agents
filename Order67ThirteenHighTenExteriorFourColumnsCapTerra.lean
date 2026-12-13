import Order67ThirteenHighTenExteriorIncidenceTerra
import Order67ThirteenHighTenExteriorExcessColumnsTerra

/-! Coordinate the four actual exterior columns of an eight-high pivot. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

theorem eight_exterior_four_columns_cap {G : SimpleGraph (Fin 67)}
    {H P K : Finset (Fin 67)} {x w a b c : Fin 67}
    (hP : P=H.filter (Bare G x)) (hPc : P.card=8)
    (hPind : G.IsIndepSet (↑P : Set (Fin 67)))
    (hxK : x∈K) (hwK : w∉K) (hA : H \ P=insert w K)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hS : K.erase x={a,b,c})
    (hE : bareHighExcess G H (bareRow G x)≤10) :
    let ca := bareContacts G P a
    let cb := bareContacts G P b
    let cc := bareContacts G P c
    let cw := bareContacts G P w
    let da := if Bare G a w then 1 else 0
    let db := if Bare G b w then 1 else 0
    let dc := if Bare G c w then 1 else 0
    ca≤8 ∧ cb≤8 ∧ cc≤8 ∧ cw≤8 ∧ da≤1 ∧ db≤1 ∧ dc≤1 ∧
    (∑ q∈P,bareContacts G H q)=8+cw+ca+cb+cc ∧
    (ca-2)+(cb-2)+(cc-2)+(cw-2)≤4 ∧
    bareContacts G K w=da+db+dc := by
  intro ca cb cc cw da db dc
  have hCol (z : Fin 67) : bareContacts G P z≤8 := by
    change (P.filter (Bare G z)).card≤8
    exact (card_le_card (filter_subset _ _)).trans_eq hPc
  have hSsum (f : Fin 67 → Nat) : (∑ z∈K.erase x,f z)=f a+f b+f c := by
    rw [hS]
    simp [hab,hac,hbc,add_assoc]
  have hCross := eight_exterior_selected_incidence hP hPc hPind hxK hwK hA
  rw [hSsum] at hCross
  have hEx := eight_exterior_excess_columns hP hPc hA hxK hwK
  rw [hSsum] at hEx
  have hxNot : x∉K.erase x := by simp
  rw [hS] at hxNot
  have hxa : x≠a := by intro h; apply hxNot; simp [h]
  have hxb : x≠b := by intro h; apply hxNot; simp [h]
  have hxc : x≠c := by intro h; apply hxNot; simp [h]
  have hKset : K=insert x {a,b,c} := by
    have he := insert_erase hxK
    rw [hS] at he
    exact he.symm
  have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
  have hwP : w∉P := (mem_sdiff.mp hwA).2
  have hNo : ¬ Bare G w x := by
    intro h
    exact hwP (hP.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp hwA).1,RankTwelveCrossing.flipBare h⟩)
  have hNo' : ¬ Bare G x w := fun h => hNo (RankTwelveCrossing.flipBare h)
  have hSym (z : Fin 67) : Bare G w z ↔ Bare G z w := ⟨RankTwelveCrossing.flipBare,RankTwelveCrossing.flipBare⟩
  have hT : bareContacts G K w=da+db+dc := by
    change (K.filter (Bare G w)).card=da+db+dc
    rw [hKset]
    dsimp [da,db,dc]
    by_cases h1 : Bare G a w <;> by_cases h2 : Bare G b w <;> by_cases h3 : Bare G c w <;>
      simp [filter_insert,filter_singleton,hxa,hxb,hxc,hab,hac,hbc,hNo,hNo',hSym,h1,h2,h3]
  have ha := hCol a; have hb := hCol b; have hc := hCol c; have hd := hCol w
  have hda : da≤1 := by dsimp [da]; split <;> omega
  have hdb : db≤1 := by dsimp [db]; split <;> omega
  have hdc : dc≤1 := by dsimp [dc]; split <;> omega
  refine ⟨ha,hb,hc,hd,hda,hdb,hdc,?_,?_,hT⟩ <;> omega

#print axioms eight_exterior_four_columns_cap
end Erdos151.Order67.RankTenJoint
