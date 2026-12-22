import Order67ThirteenHighTwelveEightTenP5Frame

/-! Two three-vertex paths with the remaining family highs isolated. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

structure EightTenTwoP3Frame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  path : Fin 2 → Fin 3 ↪ Fin 67
  path_subset : ∀ i, univ.map (path i) ⊆ eightTenHighs G H
  path_edges : ∀ i (a b : Fin 3), a < b → (Bare G (path i a) (path i b) ↔ b.val = a.val + 1)
  distinct_paths : Disjoint (univ.map (path 0)) (univ.map (path 1))
  separated : ∀ i j, i ≠ j → ∀ a b, ¬ Bare G (path i a) (path j b)
  isolates : ∀ x ∈ eightTenHighs G H \ (univ.map (path 0) ∪ univ.map (path 1)),
    bareContacts G (eightTenHighs G H) x = 0

open Classical in
theorem two_p3_isolate_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k n : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 6 + n) (hn : n ≤ 2)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun j => (size j,cycle j))).Perm
      ((3,false) :: (3,false) :: List.replicate n (1,false))) :
    Nonempty (EightTenTwoP3Frame G H) := by
  let P := eightTenHighs G H
  have hk : k = n + 2 := by simpa [Nat.add_assoc] using hShape.length_eq
  have hType (c : Fin k) : (size c = 3 ∧ cycle c = false) ∨ (size c = 1 ∧ cycle c = false) := by
    have h := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩)
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl (Prod.mk.inj h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (Prod.mk.inj h)
      · exact Or.inr (Prod.mk.inj (List.eq_of_mem_replicate h))
  have hHas : (3,false) ∈ List.ofFn (fun j => (size j,cycle j)) := hShape.mem_iff.mpr (by simp)
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hHas
  have hc3 : size c = 3 := congrArg Prod.fst hc
  have hcF : cycle c = false := congrArg Prod.snd hc
  have hSecond : ∃ d ≠ c, size d = 3 := by
    by_contra hn
    have hOne (d : Fin k) (hd : d ∈ (univ : Finset (Fin k)).erase c) : size d = 1 := by
      rcases hType d with h | h
      · exact (hn ⟨d,ne_of_mem_erase hd,h.1⟩).elim
      · exact h.1
    have h := sum_erase_add (univ : Finset (Fin k)) size (mem_univ c)
    rw [sum_congr rfl hOne,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin,
      hc3,hTotal,hk] at h
    omega
  obtain ⟨d,hdc,hd3⟩ := hSecond
  have hdF : cycle d = false := (hType d).elim And.right And.right
  let a : Fin 2 ↪ Fin k :=
    { toFun := fun i => if i = 0 then c else d
      inj' := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all }
  have h3 (i : Fin 2) : size (a i) = 3 := by
    fin_cases i
    · exact hc3
    · exact hd3
  have hFalse (i : Fin 2) : cycle (a i) = false := by
    fin_cases i
    · exact hcF
    · exact hdF
  let path (i : Fin 2) : Fin 3 ↪ Fin 67 :=
    { toFun := fun j => (e ⟨a i,Fin.cast (h3 i).symm j⟩).val
      inj' := fun x y h => by
        have hh := e.injective (Subtype.ext h)
        exact Fin.ext (congrArg (fun p : Σ d : Fin k, Fin (size d) => p.2.val) hh) }
  refine ⟨⟨path,?_,?_,?_,?_,?_⟩⟩
  · intro i x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨a i,Fin.cast (h3 i).symm j⟩).property
  · intro i x y hxy
    exact (hAdj (a i) (Fin.cast (h3 i).symm x) (Fin.cast (h3 i).symm y) hxy).trans (by simp [hFalse])
  · apply Finset.disjoint_left.mpr
    intro x h0 h1
    obtain ⟨i,_,rfl⟩ := mem_map.mp h0
    obtain ⟨j,_,he⟩ := mem_map.mp h1
    have hSigma := e.injective (Subtype.ext he)
    have hEq := a.injective (congrArg Sigma.fst hSigma)
    exact (by decide : (1 : Fin 2) ≠ 0) hEq
  · intro i j hIJ x y
    exact hSep (a i) (a j) (Fin.cast (h3 i).symm x) (Fin.cast (h3 j).symm y) (fun h => hIJ (a.injective h))
  · intro x hx
    obtain ⟨hxP,hxC⟩ := mem_sdiff.mp hx
    obtain ⟨⟨j,i⟩,hj⟩ := e.surjective ⟨x,hxP⟩
    have hxEq := congrArg Subtype.val hj
    change (e ⟨j,i⟩).val = x at hxEq
    have hjNo (n : Fin 2) : j ≠ a n := by
      intro he
      subst j
      have hm : x ∈ univ.map (path n) := by
        refine mem_map.mpr ⟨Fin.cast (h3 n) i,mem_univ _,?_⟩
        change (e ⟨a n,Fin.cast (h3 n).symm (Fin.cast (h3 n) i)⟩).val = x
        simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hxEq
      fin_cases n
      · exact hxC (mem_union_left _ hm)
      · exact hxC (mem_union_right _ hm)
    have hj1 : size j = 1 := by
      rcases hType j with hJ | hJ
      · have hSub : ({j,c,d} : Finset (Fin k)) ⊆ univ := subset_univ _
        have h := sum_le_sum_of_subset_of_nonneg (f := size) hSub (fun _ _ _ => Nat.zero_le _)
        have hJcd : j ∉ ({c,d} : Finset (Fin k)) := by
          rw [mem_insert,mem_singleton]
          exact fun hh => hh.elim (hjNo 0) (hjNo 1)
        have hCd : c ∉ ({d} : Finset (Fin k)) := fun h => hdc (mem_singleton.mp h).symm
        rw [sum_insert hJcd,sum_insert hCd,sum_singleton,hTotal,hJ.1,hc3,hd3] at h
        omega
      · exact hJ.1
    exact hxEq ▸ eight_ten_singleton_component_isolated e hSep hj1 i

open Classical in
theorem eight_ten_two_p3_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 8)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun j => (size j,cycle j))).Perm eightTenTwoP3TwoIsolates) :
    Nonempty (EightTenTwoP3Frame G H) :=
  two_p3_isolate_frame_of_profile (n := 2) size cycle e hTotal (by decide) hAdj hSep hShape

#print axioms eight_ten_two_p3_frame_of_profile
end Erdos151.Order67.RankTwelveCrossing
