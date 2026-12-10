import Order67PEmptySevenMixedIsolateAllSinglesKernel
import Order67PEmptySevenMixedIsolateAllSinglesPair

/-! Transfer of the checked six-center obstruction to the bare graph. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem six_center_bare_graph_obstruction {G : SimpleGraph (Fin 67)} {X : Finset (Fin 67)}
    (e : Fin 6 ≃ {x // x ∈ X})
    (h : let x := fun i => (e i).val
      let Pair := fun i j => i ≠ j ∧ ¬ G.Adj (x i) (x j) ∧
        ((bareContacts G X (x i) = 3 ∧ bareContacts G X (x j) = 1) ∨
         (bareContacts G X (x i) = 1 ∧ bareContacts G X (x j) = 3)) ∧
        ∀ k, k ≠ i → k ≠ j → bareContacts G ({x i,x j} : Finset (Fin 67)) (x k) = 1
      (∀ i, ∃ j, Pair i j) ∨
        (∀ i, ((i = 0 ∨ i = 1) ∧ 3 ≤ bareContacts G X (x i)) ∨
          ∃ j, Pair i j ∧ (i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1))) : False := by
  let x := fun i => (e i).val
  let E : Fin 6 ↪ Fin 67 := ⟨x,fun _ _ h => e.injective (Subtype.ext h)⟩
  let edge := fun i j => decide (Bare G (x i) (x j))
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hDeg (i : Fin 6) : sixCenterDegree edge i = bareContacts G X (x i) := by
    unfold sixCenterDegree bareContacts
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter (edge i))]
    have he : ((List.finRange 6).filter (edge i)).toFinset.map E =
        X.filter (Bare G (x i)) := by
      ext v
      simp only [mem_map, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        mem_filter]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨(e j).property, of_decide_eq_true hj⟩
      · rintro ⟨hv,hb⟩
        obtain ⟨j,hj⟩ := e.surjective ⟨v,hv⟩
        have hJ : x j = v := congrArg Subtype.val hj
        exact ⟨j,decide_eq_true (hJ.symm ▸ hb),hJ⟩
    rw [← he,card_map]
  apply six_center_terminal_obstruction edge
  · intro i j
    by_cases hb : Bare G (x i) (x j)
    · simp [edge,hb,hRev hb]
    · have hn : ¬ Bare G (x j) (x i) := fun h => hb (hRev h)
      simp [edge,hb,hn]
  · intro i
    exact decide_eq_false (fun hb => hb.1.ne rfl)
  · intro i j k
    by_contra! hAll
    obtain ⟨hij,hjk,hki⟩ := hAll
    have hb (a b : Fin 6) (hn : edge a b ≠ false) : Bare G (x a) (x b) := by
      apply of_decide_eq_true
      exact Bool.eq_true_of_not_eq_false hn
    exact (hb i j hij).2 ⟨x k,(hb k i hki).1,(hb j k hjk).1.symm⟩
  have hPair (i j : Fin 6)
      (hj : i ≠ j ∧ ¬ G.Adj (x i) (x j) ∧
        ((bareContacts G X (x i) = 3 ∧ bareContacts G X (x j) = 1) ∨
         (bareContacts G X (x i) = 1 ∧ bareContacts G X (x j) = 3)) ∧
        ∀ k, k ≠ i → k ≠ j → bareContacts G ({x i,x j} : Finset (Fin 67)) (x k) = 1) :
      sixCenterPair edge i j := by
    obtain ⟨hne,hn,hd,hcross⟩ := hj
    refine ⟨hne,decide_eq_false (fun hb => hn hb.1),(by simpa only [hDeg] using hd),?_⟩
    intro k
    by_cases hki : k = i
    · exact Or.inl hki
    by_cases hkj : k = j
    · exact Or.inr (Or.inl hkj)
    have hc := hcross k hki hkj
    change (({x i,x j} : Finset (Fin 67)).filter (Bare G (x k))).card = 1 at hc
    have hne' : x i ≠ x j := fun he => hne (E.injective he)
    right; right
    by_cases hi : Bare G (x k) (x i) <;> by_cases hj : Bare G (x k) (x j) <;>
      simp_all [edge,filter_insert,filter_singleton]
  rcases h with h | h
  · left
    intro i
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,hPair i j hj⟩
  · right
    intro i
    rcases h i with hi | ⟨j,hj,hh⟩
    · exact Or.inl (by simpa only [hDeg] using hi)
    · exact Or.inr ⟨j,hPair i j hj,hh⟩

#print axioms six_center_bare_graph_obstruction
end Erdos151.Order67.ThirteenHighThirteen
