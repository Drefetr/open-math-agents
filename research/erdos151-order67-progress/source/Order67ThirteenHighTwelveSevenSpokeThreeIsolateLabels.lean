import Order67ThirteenHighTwelveSevenSpokeThreeIsolatePairs

/-! Relabel the three-isolate component profiles by their two matching edges. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem seven_ten_three_isolate_single_component_frame
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ} {b : Bool}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 7)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun c => (size c,cycle c))).Perm [(4,b),(1,false),(1,false),(1,false)]) :
    Nonempty (SevenTenThreeIsolateFrame G H) := by
  have hHas : (4,b) ∈ List.ofFn (fun c => (size c,cycle c)) := hShape.mem_iff.mpr (by simp)
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hHas
  have hc4 : size c = 4 := congrArg Prod.fst hc
  have hOther (d : Fin k) (hd : d ≠ c) : size d = 1 := by
    have h := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨d,rfl⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,or_self] at h
    rcases h with h | h
    · have hSub : ({c,d} : Finset (Fin k)) ⊆ univ := subset_univ _
      have hSum := sum_le_sum_of_subset_of_nonneg (f := size) hSub (fun _ _ _ => Nat.zero_le _)
      have hcD : c ∉ ({d} : Finset (Fin k)) := fun h => hd (mem_singleton.mp h).symm
      rw [sum_insert hcD,sum_singleton,hTotal,hc4,h.1] at hSum
      omega
    · exact h.1
  let p : Fin 4 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c,Fin.cast hc4.symm i⟩).val
      inj' := fun i j h => by
        have he := e.injective (Subtype.ext h)
        exact Fin.ext (congrArg (fun x : Σ d : Fin k, Fin (size d) => x.2.val) he) }
  have hEdge (i j : Fin 4) (hij : j.val = i.val+1) : Bare G (p i) (p j) := by
    have hlt : Fin.cast hc4.symm i < Fin.cast hc4.symm j := by
      change i.val < j.val
      omega
    exact (hAdj c (Fin.cast hc4.symm i) (Fin.cast hc4.symm j) hlt).mpr (Or.inl hij)
  refine ⟨⟨p,?_,hEdge 0 1 (by decide),hEdge 2 3 (by decide),?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c,Fin.cast hc4.symm i⟩).property
  · intro x hx
    obtain ⟨⟨d,i⟩,he⟩ := e.surjective ⟨x,(mem_sdiff.mp hx).1⟩
    have he' := congrArg Subtype.val he
    change (e ⟨d,i⟩).val = x at he'
    have hd : d ≠ c := by
      rintro rfl
      apply (mem_sdiff.mp hx).2
      refine mem_map.mpr ⟨Fin.cast hc4 i,mem_univ _,?_⟩
      change (e ⟨d,Fin.cast hc4.symm (Fin.cast hc4 i)⟩).val = x
      simpa [Fin.cast_cast] using he'
    rw [← he']
    exact eight_ten_singleton_component_isolated e hSep (hOther d hd) i

open Classical in
theorem seven_ten_two_edge_component_indices {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (hTotal : (∑ c, size c) = 7)
    (hShape : (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP2ThreeIsolates) :
    ∃ a b : Fin k, a ≠ b ∧ size a = 2 ∧ size b = 2 ∧ ∀ d, d ≠ a → d ≠ b → size d = 1 := by
  let C := (univ : Finset (Fin k)).filter (fun c => size c = 2)
  have hK : k = 5 := by simpa [sevenTenTwoP2ThreeIsolates] using hShape.length_eq
  have hType (d : Fin k) : size d = 2 ∨ size d = 1 := by
    have h := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨d,rfl⟩)
    simp only [sevenTenTwoP2ThreeIsolates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,or_self] at h
    tauto
  have hSum : (∑ c, size c) = k + C.card := by
    have hEq (d : Fin k) : size d = 1 + (if size d = 2 then 1 else 0) := by
      rcases hType d with h | h <;> simp [h]
    calc
      _ = ∑ d : Fin k, (1 + if size d = 2 then 1 else 0) := sum_congr rfl (fun d _ => hEq d)
      _ = _ := by simp [Finset.sum_add_distrib,sum_boole,C]
  have hTwo : C.card = 2 := by omega
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp hTwo
  have haC : a ∈ C := by rw [hAB]; exact mem_insert_self _ _
  have hbC : b ∈ C := by rw [hAB]; simp
  refine ⟨a,b,hab,(mem_filter.mp haC).2,(mem_filter.mp hbC).2,?_⟩
  intro d hda hdb
  apply (hType d).resolve_left
  intro hd2
  have hdC : d ∈ C := mem_filter.mpr ⟨mem_univ _,hd2⟩
  rw [hAB,mem_insert,mem_singleton] at hdC
  exact hdC.elim hda hdb

open Classical in
theorem seven_ten_three_isolate_two_edge_frame
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 7)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP2ThreeIsolates) :
    Nonempty (SevenTenThreeIsolateFrame G H) := by
  obtain ⟨a,b,hab,ha,hb,hRest⟩ := seven_ten_two_edge_component_indices size cycle hTotal hShape
  let label : Fin 2 ⊕ Fin 2 → (Σ c : Fin k, Fin (size c))
    | Sum.inl i => ⟨a,Fin.cast ha.symm i⟩
    | Sum.inr i => ⟨b,Fin.cast hb.symm i⟩
  have hLabel : Function.Injective label := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact congrArg Sum.inl (Fin.ext (congrArg (fun x : Σ d : Fin k, Fin (size d) => x.2.val) h))
      | inr j => exact (hab (congrArg Sigma.fst h)).elim
    | inr i =>
      cases y with
      | inl j => exact (hab.symm (congrArg Sigma.fst h)).elim
      | inr j =>
        exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Σ d : Fin k, Fin (size d) => x.2.val) h))
  let q : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let p : Fin 4 ↪ Fin 67 :=
    { toFun := fun i => (e (label (q.symm i))).val
      inj' := fun _ _ h => q.symm.injective (hLabel (e.injective (Subtype.ext h))) }
  have hL (i : Fin 2) : p (q (Sum.inl i)) = (e ⟨a,Fin.cast ha.symm i⟩).val := by
    change (e (label (q.symm (q (Sum.inl i))))).val = _
    rw [q.symm_apply_apply]
  have hR (i : Fin 2) : p (q (Sum.inr i)) = (e ⟨b,Fin.cast hb.symm i⟩).val := by
    change (e (label (q.symm (q (Sum.inr i))))).val = _
    rw [q.symm_apply_apply]
  have hEdge (c : Fin k) (hc : size c = 2) :
      Bare G (e ⟨c,Fin.cast hc.symm (0 : Fin 2)⟩).val (e ⟨c,Fin.cast hc.symm (1 : Fin 2)⟩).val := by
    have hlt : Fin.cast hc.symm (0 : Fin 2) < Fin.cast hc.symm (1 : Fin 2) := by
      change 0 < 1
      decide
    exact (hAdj c (Fin.cast hc.symm 0) (Fin.cast hc.symm 1) hlt).mpr (Or.inl rfl)
  have hAL : Bare G (p 0) (p 1) := by
    change Bare G (p (q (Sum.inl 0))) (p (q (Sum.inl 1)))
    rw [hL,hL]
    exact hEdge a ha
  have hBL : Bare G (p 2) (p 3) := by
    change Bare G (p (q (Sum.inr 0))) (p (q (Sum.inr 1)))
    rw [hR,hR]
    exact hEdge b hb
  refine ⟨⟨p,?_,hAL,hBL,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e (label (q.symm i))).property
  · intro x hx
    obtain ⟨⟨d,i⟩,he⟩ := e.surjective ⟨x,(mem_sdiff.mp hx).1⟩
    have he' := congrArg Subtype.val he
    change (e ⟨d,i⟩).val = x at he'
    have hda : d ≠ a := by
      rintro rfl
      apply (mem_sdiff.mp hx).2
      refine mem_map.mpr ⟨q (Sum.inl (Fin.cast ha i)),mem_univ _,?_⟩
      rw [hL]
      simpa [Fin.cast_cast] using he'
    have hdb : d ≠ b := by
      rintro rfl
      apply (mem_sdiff.mp hx).2
      refine mem_map.mpr ⟨q (Sum.inr (Fin.cast hb i)),mem_univ _,?_⟩
      rw [hR]
      simpa [Fin.cast_cast] using he'
    rw [← he']
    exact eight_ten_singleton_component_isolated e hSep (hRest d hda hdb) i

end Erdos151.Order67.RankTwelveCrossing
