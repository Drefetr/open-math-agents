import order67_lean.selection32.StableBudget
import order67_lean.selection32.Parity

/-! One assignment for all six comparisons, with a separate re-extension
property for each of the three pairs. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Conflict

variable {G : Host} {x : V} {mode : Mode} {c : Triple} {a : Paint} {row : PriceCase}
  {d : Labels (Cross G)} {w : Fin 3 → V → Nat}

theorem stable_pairs (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (ha : Good (inherited G (inner G x)) a) (ad : Admissible G (outside G) c)
    (np : mode ≠ .parity) (budget : Budget d w) (st : Stable d c w) :
    ∃ s : Six G x mode c a, s.spent ≤ crossingLimit G mode ∧
      ∀ i, RestorePair G (c i) (s.first i).bits (s.second i).bits := by
  obtain ⟨p,q,hp,hq,h⟩ := st a ha.1
  have first (i) := paid_join k cap hx d ha (ad i) (p i) (hp i)
  have second (i) := paid_join k cap hx d (second_good ha mode) (ad i) (q i)
    (by simpa only [secondColour,if_neg np] using hq i)
  let s : Six G x mode c a :=
    ⟨fun i => Classical.choose (first i),fun i => Classical.choose (second i)⟩
  have pair (i) : (s.first i).spent + (s.second i).spent =
      total (fun j => keep (d.L j) (w i j : Int)) := by
    change (Classical.choose (first i)).spent + (Classical.choose (second i)).spent = _
    rw [(Classical.choose_spec (first i)).1,(Classical.choose_spec (second i)).1]
    exact fixed_size _ _ _ (h i)
  refine ⟨s,?_,?_⟩
  · have acc : (s.first 0).spent + (s.second 0).spent +
        ((s.first 1).spent + (s.second 1).spent) +
        ((s.first 2).spent + (s.second 2).spent) ≤ 3 * crossings G := by
      rw [pair,pair,pair,← total_add,← total_add,← card_cross d]
      refine Int.le_trans ?_ budget
      apply total_le
      intro i
      by_cases t : d.L i <;> simp [keep,t]
    simp only [Six.spent,crossingLimit,np,false_and,if_false]
    omega
  · intro i
    apply restore (l := i) st ad
    intro j l jl
    change ((if (Classical.choose (first i)).bits j l then 1 else 0 : Nat) +
      if (Classical.choose (second i)).bits j l then 1 else 0) = _
    rw [(Classical.choose_spec (first i)).2 j l jl,(Classical.choose_spec (second i)).2 j l jl]
    exact h i _ (d.hit _ _ jl).1

theorem plain_pairs (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (seven : crossings G ≤ 7) (ha : Good (inherited G (inner G x)) a)
    (ad : Admissible G (outside G) c) (need : Needed G (outside G) c)
    (np : mode ≠ .parity) :
    ∃ s : Six G x mode c a, s.spent ≤ crossingLimit G mode ∧
      ∀ i, RestorePair G (c i) (s.first i).bits (s.second i).bits := by
  obtain ⟨d⟩ := labels_cross seven
  have small : count d.L ≤ 7 := by have := card_cross d; omega
  obtain ⟨_,budget,st⟩ := stable_budget k cap small ad need
  exact stable_pairs k cap hx ha ad np budget st

theorem plain (h : row.mode = .plain) : CrossingExtension G row c := by
  intro k cap _ ad need seven x hx a ha
  obtain ⟨s,budget,_⟩ := plain_pairs (mode := row.mode) k cap hx seven ha ad need (by simp [h])
  exact ⟨s,budget,by simp [h]⟩

end Erdos151.Order67.Selection32
