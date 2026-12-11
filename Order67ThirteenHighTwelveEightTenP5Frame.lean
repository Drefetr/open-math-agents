import Order67ThirteenHighTwelveEightTenComponentDegree

/-! The five-vertex path survivor has its five labelled vertices and three isolated family highs. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

structure EightTenP5Frame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  vertex : Fin 5 ↪ Fin 67
  path_subset : univ.map vertex ⊆ eightTenHighs G H
  path_edges : ∀ i j : Fin 5, i < j → (Bare G (vertex i) (vertex j) ↔ j.val = i.val + 1)
  isolates : ∀ x ∈ eightTenHighs G H \ univ.map vertex, bareContacts G (eightTenHighs G H) x = 0

open Classical in
theorem eight_ten_singleton_component_isolated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ} {size : Fin k → ℕ}
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    {c : Fin k} (hc : size c = 1) (i : Fin (size c)) :
    bareContacts G (eightTenHighs G H) (e ⟨c,i⟩).val = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyP,hxy⟩ := mem_filter.mp hy
  obtain ⟨⟨d,j⟩,hd⟩ := e.surjective ⟨y,hyP⟩
  have hyEq := congrArg Subtype.val hd
  change (e ⟨d,j⟩).val = y at hyEq
  have hb : Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val := hyEq.symm ▸ hxy
  by_cases hcd : c = d
  · subst d
    have hi := i.isLt
    have hj := j.isLt
    have he : i = j := Fin.ext (by omega)
    subst j
    exact hb.1.ne rfl
  · exact hSep c d i j hcd hb

open Classical in
theorem five_path_isolate_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k n : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) ≤ 9)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun j => (size j,cycle j))).Perm ((5,false) :: List.replicate n (1,false))) :
    Nonempty (EightTenP5Frame G H) := by
  let P := eightTenHighs G H
  have hType (c : Fin k) : size c = 5 ∨ size c = 1 := by
    have h := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩)
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst (List.eq_of_mem_replicate h))
  have hHas : (5,false) ∈ List.ofFn (fun j => (size j,cycle j)) := hShape.mem_iff.mpr (by simp)
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hHas
  have hc5 : size c = 5 := congrArg Prod.fst hc
  have hcF : cycle c = false := congrArg Prod.snd hc
  have hRest (d : Fin k) (hd : d ≠ c) : size d = 1 := by
    rcases hType d with hd5 | hd1
    · have hSub : ({c,d} : Finset (Fin k)) ⊆ univ := subset_univ _
      have h := sum_le_sum_of_subset_of_nonneg (f := size) hSub (fun _ _ _ => Nat.zero_le _)
      have hcD : c ∉ ({d} : Finset (Fin k)) := fun h => hd (mem_singleton.mp h).symm
      rw [sum_insert hcD,sum_singleton,hc5,hd5] at h
      omega
    · exact hd1
  let vertex : Fin 5 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c,Fin.cast hc5.symm i⟩).val
      inj' := fun i j h => by
        have hh := e.injective (Subtype.ext h)
        have he := congrArg (fun p : Σ d : Fin k, Fin (size d) => p.2.val) hh
        exact Fin.ext he }
  refine ⟨⟨vertex,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c,Fin.cast hc5.symm i⟩).property
  · intro i j hij
    exact (hAdj c (Fin.cast hc5.symm i) (Fin.cast hc5.symm j) hij).trans (by simp [hcF])
  · intro x hx
    obtain ⟨hxP,hxC⟩ := mem_sdiff.mp hx
    obtain ⟨⟨d,i⟩,hd⟩ := e.surjective ⟨x,hxP⟩
    have hxEq := congrArg Subtype.val hd
    change (e ⟨d,i⟩).val = x at hxEq
    have hdc : d ≠ c := by
      intro he
      subst d
      apply hxC
      refine mem_map.mpr ⟨Fin.cast hc5 i,mem_univ _,?_⟩
      change (e ⟨c,Fin.cast hc5.symm (Fin.cast hc5 i)⟩).val = x
      simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hxEq
    exact hxEq ▸ eight_ten_singleton_component_isolated e hSep (hRest d hdc) i

open Classical in
theorem eight_ten_p5_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 8)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun j => (size j,cycle j))).Perm eightTenP5ThreeIsolates) :
    Nonempty (EightTenP5Frame G H) :=
  five_path_isolate_frame_of_profile (n := 3) size cycle e (by omega) hAdj hSep hShape

#print axioms eight_ten_p5_frame_of_profile
end Erdos151.Order67.RankTwelveCrossing
