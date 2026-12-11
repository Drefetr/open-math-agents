import Order67ThirteenHighTwelveEightTenSixProfiles
import Order67ThirteenHighTwelveEightTenP5Frame
import Order67ThirteenHighTwelveEightTenSixIsolateProbes

/-! The edge and the three-vertex path in the six-hub classification. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

structure SixHubPathFrame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (m : ℕ) where
  path : Fin m ↪ Fin 67
  inside : univ.map path ⊆ eightTenHighs G H
  adjacent : ∀ (i j : Fin m), i < j → (Bare G (path i) (path j) ↔ j.val = i.val + 1)
  isolates : ∀ x ∈ eightTenHighs G H \ univ.map path, bareContacts G (eightTenHighs G H) x = 0

open Classical in
theorem six_ten_path_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k m : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 6) (hm : 2 ≤ m) (hm6 : m ≤ 6)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hProfile : (List.ofFn (fun c => (size c,cycle c))).Perm ((m,false) :: List.replicate (6-m) (1,false))) :
    Nonempty (SixHubPathFrame G H m) := by
  let profile := List.ofFn (fun c : Fin k => (size c,cycle c))
  have hK : k = 1 + (6-m) := by simpa [profile,Nat.add_comm] using hProfile.length_eq
  have hM : (m,false) ∈ profile := hProfile.mem_iff.mpr (by simp)
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hM
  have hcM : size c = m := congrArg Prod.fst hc
  have hcC : cycle c = false := congrArg Prod.snd hc
  have hOptions (d : Fin k) : size d = m ∨ size d = 1 := by
    have h := hProfile.mem_iff.mp (List.mem_ofFn.mpr ⟨d,rfl⟩)
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst (List.eq_of_mem_replicate h))
  have hSingle (d : Fin k) (hd : d ≠ c) : size d = 1 := by
    rcases hOptions d with hdm | hd1
    · let lb (j : Fin k) := 1 + (if j = c then m-1 else 0) + (if j = d then m-1 else 0)
      have hLB (j : Fin k) : lb j ≤ size j := by
        by_cases hcj : j = c
        · subst j
          simp [lb,hcM,Ne.symm hd]
          omega
        · by_cases hdj : j = d
          · subst j
            simp [lb,hdm,hd]
            omega
          · rcases hOptions j with h | h <;> simp [lb,hcj,hdj,h] <;> omega
      have hSum := sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ => hLB j)
      rw [hTotal] at hSum
      have hLbSum : (∑ j : Fin k, lb j) = k + (m-1) + (m-1) := by
        simp [lb,Finset.sum_add_distrib]
      rw [hLbSum] at hSum
      omega
    · exact hd1
  let p : Fin m ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c,Fin.cast hcM.symm i⟩).val
      inj' := fun i j he => by
        have he' := e.injective (Subtype.ext he)
        exact Fin.ext (congrArg (fun x : Σ d : Fin k, Fin (size d) => x.2.val) he') }
  refine ⟨⟨p,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c,Fin.cast hcM.symm i⟩).property
  · intro i j hij
    have hlt : Fin.cast hcM.symm i < Fin.cast hcM.symm j := by
      change i.val < j.val
      exact hij
    have h := hAdj c (Fin.cast hcM.symm i) (Fin.cast hcM.symm j) hlt
    change (Bare G (e ⟨c,Fin.cast hcM.symm i⟩).val (e ⟨c,Fin.cast hcM.symm j⟩).val ↔ _)
    simpa [hcC] using h
  · intro x hx
    obtain ⟨⟨d,i⟩,he⟩ := e.surjective ⟨x,(mem_sdiff.mp hx).1⟩
    have he' := congrArg Subtype.val he
    change (e ⟨d,i⟩).val = x at he'
    have hd : d ≠ c := by
      rintro rfl
      apply (mem_sdiff.mp hx).2
      refine mem_map.mpr ⟨Fin.cast hcM i,mem_univ _,?_⟩
      change (e ⟨d,Fin.cast hcM.symm (Fin.cast hcM i)⟩).val = x
      simpa [Fin.cast_cast] using he'
    rw [← he']
    exact eight_ten_singleton_component_isolated e hSep (hSingle d hd) i

open Classical in
theorem six_ten_single_edge_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6) (f : SixHubPathFrame G H 2) : False := by
  let P := eightTenHighs G H
  let E := univ.map f.path
  let I := P \ E
  have hE2 : E.card = 2 := by simp [E]
  have hI4 : I.card = 4 := by
    rw [show I = P \ E from rfl,card_sdiff_of_subset f.inside,hP6,hE2]
  apply four_isolates_with_omitted_nonisolates_impossible ctx hH hAlpha hP6 hI4 sdiff_subset f.isolates
  intro u _ J
  have h0E : f.path 0 ∈ E := mem_map.mpr ⟨0,mem_univ _,rfl⟩
  have h1E : f.path 1 ∈ E := mem_map.mpr ⟨1,mem_univ _,rfl⟩
  have hEout (x : Fin 67) (hx : x ∈ E) : x ∈ P \ I :=
    mem_sdiff.mpr ⟨f.inside hx,fun h => (mem_sdiff.mp h).2 hx⟩
  by_cases h0 : f.path 0 ∈ J.anchors
  · refine ⟨f.path 1,hEout _ h1E,?_⟩
    intro h1
    have hb := (f.adjacent 0 1 (by decide)).mpr (by decide)
    exact J.indep h0 h1 hb.1.ne hb.1
  · exact ⟨f.path 0,hEout _ h0E,h0⟩

#print axioms six_ten_single_edge_impossible
end Erdos151.Order67.RankTwelveCrossing
