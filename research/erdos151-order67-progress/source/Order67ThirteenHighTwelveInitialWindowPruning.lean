import Order67ThirteenHighTwelveFourLeafObligations

/-! Initial-cap and grade-ten conditions for maximum-cut pruning. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

def initialSelectedCap (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (S : Finset (Fin 13)) (i : Fin 13) : Nat :=
  if i ∈ S then min 9 (initialCap (contacts F univ i))
  else initialCap (contacts F univ i)

theorem initial_window_pruning (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (S : Finset (Fin 13)) (grade : Fin 13 → Nat)
    (hgrade : ∀ i, 6 ≤ grade i ∧ contacts F univ i ≤ grade i ∧
      grade i ≤ initialCap (contacts F univ i))
    (hten : ∃ i, grade i = 10)
    (hselected : ∀ i ∈ S, grade i ≤ 9 ∧ contacts F univ i ≤ 4)
    (htwo : (S.filter (fun i => 2 ≤ contacts F univ i)).card ≤ 2)
    (hwindow : ∀ cap : Fin 13 → Nat, (∀ i, grade i ≤ cap i) →
      MaxWindowOn F cap S ∧ 4 ≤ (S.filter (fun i => contacts F univ i = 1 ∧ 8 ≤ cap i)).card) :
    MaxWindowOn F (initialSelectedCap F S) S ∧
    4 ≤ (S.filter (fun i => contacts F univ i = 1 ∧ 8 ≤ initialSelectedCap F S i)).card ∧
    (∀ i ∈ S, contacts F univ i ≤ 4) ∧
    (S.filter (fun i => 2 ≤ contacts F univ i)).card ≤ 2 ∧
    ∃ i, i ∉ S ∧ 5 ≤ contacts F univ i := by
  have hdom : ∀ i, grade i ≤ initialSelectedCap F S i := by
    intro i
    unfold initialSelectedCap
    split_ifs with hi
    · exact le_min (hselected i hi).1 (hgrade i).2.2
    · exact (hgrade i).2.2
  obtain ⟨hmax,hleaf⟩ := hwindow (initialSelectedCap F S) hdom
  obtain ⟨i,hi⟩ := hten
  have hinot : i ∉ S := by
    intro his
    have hh := (hselected i his).1
    omega
  have hifive : 5 ≤ contacts F univ i := by
    by_contra hn
    have hn4 : contacts F univ i ≤ 4 := by omega
    have hgradecap := (hgrade i).2.2
    have hcap9 : initialCap (contacts F univ i) ≤ 9 := by
      unfold initialCap
      calc
        _ ≤ (if contacts F univ i ≤ 2 then 8 else if contacts F univ i ≤ 4 then 9 else 10) := Nat.min_le_right _ _
        _ ≤ 9 := by split_ifs <;> omega
    omega
  exact ⟨hmax,hleaf,fun i hi => (hselected i hi).2,htwo,⟨i,hinot,hifive⟩⟩

#print axioms initial_window_pruning
end Erdos151.Order67.RankTwelveSupport
