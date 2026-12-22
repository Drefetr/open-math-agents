import Order67ThirteenHighTwelveEightTenComponentDegree

/-! A numerical four-cycle and four isolates give the corresponding components in the graph. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

structure EightTenC4Frame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  vertex : Fin 4 ↪ Fin 67
  cycle_subset : univ.map vertex ⊆ eightTenHighs G H
  cycle_edges : ∀ i j : Fin 4, i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 3) → Bare G (vertex i) (vertex j)
  isolates : ∀ x ∈ eightTenHighs G H \ univ.map vertex, bareContacts G (eightTenHighs G H) x = 0

open Classical in
theorem eight_ten_c4_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 8) (hPos : ∀ c, 0 < size c)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun j => (size j,cycle j))).Perm eightTenC4FourIsolates) :
    Nonempty (EightTenC4Frame G H) := by
  let P := eightTenHighs G H
  have hk : k = 5 := by simpa [eightTenC4FourIsolates] using hShape.length_eq
  have hType (c : Fin k) : (size c = 4 ∧ cycle c = true) ∨ (size c = 1 ∧ cycle c = false) := by
    have h := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩)
    simpa [eightTenC4FourIsolates,Prod.mk.injEq] using h
  have hHas : (4,true) ∈ List.ofFn (fun j => (size j,cycle j)) := hShape.mem_iff.mpr (by simp [eightTenC4FourIsolates])
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hHas
  have hc4 : size c = 4 := congrArg Prod.fst hc
  have hcT : cycle c = true := congrArg Prod.snd hc
  have hRest (d : Fin k) (hd : d ≠ c) : size d = 1 := by
    rcases hType d with ⟨hd4,_⟩ | ⟨hd1,_⟩
    · have hcU : c ∈ (univ : Finset (Fin k)) := mem_univ _
      have hdU : d ∈ (univ : Finset (Fin k)).erase c := mem_erase.mpr ⟨hd,mem_univ _⟩
      let R := ((univ : Finset (Fin k)).erase c).erase d
      have hR : R.card = 3 := by
        change (((univ : Finset (Fin k)).erase c).erase d).card = _
        rw [card_erase_of_mem hdU,card_erase_of_mem hcU,card_univ,Fintype.card_fin,hk]
      have hLower := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) (fun x _ => hPos x)
      rw [sum_const,smul_eq_mul,mul_one,hR] at hLower
      have h1 := sum_erase_add (univ : Finset (Fin k)) size hcU
      have h2 := sum_erase_add ((univ : Finset (Fin k)).erase c) size hdU
      change (∑ x ∈ R, size x) + size d = _ at h2
      omega
    · exact hd1
  let vertex : Fin 4 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c,Fin.cast hc4.symm i⟩).val
      inj' := fun i j h => by
        have hh := e.injective (Subtype.ext h)
        have he := congrArg (fun p : Σ d : Fin k, Fin (size d) => p.2.val) hh
        exact Fin.ext he }
  refine ⟨⟨vertex,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c,Fin.cast hc4.symm i⟩).property
  · intro i j hij
    have hlt : Fin.cast hc4.symm i < Fin.cast hc4.symm j := by
      change i.val < j.val
      omega
    change Bare G (e ⟨c,Fin.cast hc4.symm i⟩).val (e ⟨c,Fin.cast hc4.symm j⟩).val
    apply (hAdj c _ _ hlt).mpr
    rcases hij with h | ⟨h1,h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hcT,h1,by change j.val + 1 = size c; omega⟩
  · intro x hx
    obtain ⟨hxP,hxC⟩ := mem_sdiff.mp hx
    obtain ⟨⟨d,i⟩,hd⟩ := e.surjective ⟨x,hxP⟩
    have hxEq := congrArg Subtype.val hd
    change (e ⟨d,i⟩).val = x at hxEq
    have hdc : d ≠ c := by
      intro he
      subst d
      apply hxC
      refine mem_map.mpr ⟨Fin.cast hc4 i,mem_univ _,?_⟩
      change (e ⟨c,Fin.cast hc4.symm (Fin.cast hc4 i)⟩).val = x
      simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hxEq
    change (P.filter (Bare G x)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyP,hxy⟩ := mem_filter.mp hy
    obtain ⟨⟨m,j⟩,hm⟩ := e.surjective ⟨y,hyP⟩
    have hyEq := congrArg Subtype.val hm
    change (e ⟨m,j⟩).val = y at hyEq
    have hb : Bare G (e ⟨d,i⟩).val (e ⟨m,j⟩).val := hxEq.symm ▸ hyEq.symm ▸ hxy
    by_cases hdm : d = m
    · subst m
      have h1 := hRest d hdc
      have hi := i.isLt
      have hj := j.isLt
      have h : i = j := Fin.ext (by omega)
      subst j
      exact hb.1.ne rfl
    · exact hSep d m i j hdm hb

#print axioms eight_ten_c4_frame_of_profile
end Erdos151.Order67.RankTwelveCrossing
