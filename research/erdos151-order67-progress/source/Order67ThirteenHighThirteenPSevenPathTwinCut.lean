import Order67ThirteenHighThirteenPSevenPathTerminal

/-!
# The two crossings at an unused high in a twin terminal
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

open Classical in
/-- At either unused high, the endpoints and the hub's exterior pair
contribute exactly two crossings to a twin terminal. -/
theorem path_twin_terminal_unused_contacts
    {G : SimpleGraph (Fin 67)} {H Iu : Finset (Fin 67)}
    {a b v u j k l r s x : Fin 67}
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    (hS : pathIsolates G H a b v = {u, j, k, l})
    (hj : H.filter (Bare G j) = H.filter (Bare G u))
    (hkl : k ≠ l)
    (huRow : H.filter (Bare G u) = {r, s})
    (hx : x ∈ (H \ eightTenHighs G H) \ ({r, s} : Finset (Fin 67)))
    (hkx : ¬ Bare G k x) (hlx : ¬ Bare G l x)
    (T : EightTenThirteenTerminal G H u Iu) :
    bareContacts G ({a, b} : Finset (Fin 67)) x +
      bareContacts G ({r, s} : Finset (Fin 67)) x = 2 := by
  classical
  let P := eightTenHighs G H
  have huS : u ∈ pathIsolates G H a b v := by rw [hS]; simp
  have huP : u ∈ P := pathIsolates_subset a b v huS
  have hPsub : P ⊆ H := fun y hy => (mem_filter.mp hy).1
  have hIso := pathIsolates_iso C huS
  have hInside : Iu ∩ P = {a, b, k, l} :=
    (path_twin_terminal_P_set C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hS hj hkl T).2
  have hOutside : (Iu ∩ H) \ P = {r, s} :=
    (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T).1.trans huRow
  obtain ⟨hxHP, hxPair⟩ := mem_sdiff.mp hx
  obtain ⟨hxH, hxP⟩ := mem_sdiff.mp hxHP
  have hxI : x ∉ Iu := by
    intro hxI
    apply hxPair
    rw [← hOutside]
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxI, hxH⟩, hxP⟩
  have hTwo := isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ
    huP hIso T x (mem_erase.mpr ⟨fun h => hxP (h.symm ▸ huP), mem_sdiff.mpr ⟨hxH, hxI⟩⟩)
  have hSplit : (Iu ∩ P) ∪ ((Iu ∩ H) \ P) = Iu ∩ H := by
    ext y
    simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (⟨hyI, hyP⟩ | ⟨⟨hyI, hyH⟩, -⟩)
      · exact ⟨hyI, hPsub hyP⟩
      · exact ⟨hyI, hyH⟩
    · intro ⟨hyI, hyH⟩
      by_cases hyP : y ∈ P
      · exact Or.inl ⟨hyI, hyP⟩
      · exact Or.inr ⟨⟨hyI, hyH⟩, hyP⟩
  have hDisj : Disjoint (Iu ∩ P) ((Iu ∩ H) \ P) :=
    disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 (mem_inter.mp hy).2
  have hAdd := bareContacts_union_disjoint (G := G) hDisj x
  rw [hSplit, hInside, hOutside, hTwo] at hAdd
  have hFilter : ({a, b, k, l} : Finset (Fin 67)).filter (Bare G x) =
      ({a, b} : Finset (Fin 67)).filter (Bare G x) := by
    have hXk : ¬ Bare G x k := fun h => hkx (bare_symm_twin h)
    have hXl : ¬ Bare G x l := fun h => hlx (bare_symm_twin h)
    ext y
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), hy⟩
      · exact ⟨Or.inl rfl, hy⟩
      · exact ⟨Or.inr rfl, hy⟩
      · exact (hXk hy).elim
      · exact (hXl hy).elim
    · rintro ⟨(rfl | rfl), hy⟩
      · exact ⟨Or.inl rfl, hy⟩
      · exact ⟨Or.inr (Or.inl rfl), hy⟩
  have hContacts : bareContacts G ({a, b, k, l} : Finset (Fin 67)) x =
      bareContacts G ({a, b} : Finset (Fin 67)) x := congrArg Finset.card hFilter
  rw [hContacts] at hAdd
  exact hAdd.symm

#print axioms path_twin_terminal_unused_contacts

end Erdos151.Order67.ThirteenHighThirteen
