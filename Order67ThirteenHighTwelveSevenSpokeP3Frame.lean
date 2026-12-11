import Order67ThirteenHighTwelveSevenSpokeComponentEnumeration
import Order67ThirteenHighTwelveEightTenComponentIndex
import Order67ThirteenHighTwelveEightTenComponentDegree
import Order67ThirteenHighTwelveEightTenP5Frame

/-! Extract the P3+4I component structure from the numerical profile. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open Erdos151.Order67

structure SevenTenP3Frame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (k : ℕ) where
  pathComponent : Fin k
  path : Fin 3 ↪ Fin 67
  path_subset : univ.map path ⊆ eightTenHighs G H
  path_adjacency : ∀ i j : Fin 3, i < j →
    (Bare G (path i) (path j) ↔ j.val = i.val + 1)
  path_contacts_cap : ∀ i : Fin 3,
    bareContacts G (eightTenHighs G H) (path i) ≤ if i.val = 1 then 2 else 1
  isolates : {d : Fin k // d ≠ pathComponent} ↪ Fin 67
  isolates_subset : univ.map isolates ⊆ eightTenHighs G H
  isolates_card : (univ.map isolates).card = 4
  isolates_zero : ∀ i, bareContacts G (eightTenHighs G H) (isolates i) = 0
  disjoint : Disjoint (univ.map path) (univ.map isolates)
  exhaustive : eightTenHighs G H = univ.map path ∪ univ.map isolates

open Classical in
theorem seven_ten_p3_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 7)
    (hPos : ∀ c, 0 < size c) (hCycle : ∀ c, cycle c = true → 4 ≤ size c)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3FourIsolates) :
    Nonempty (SevenTenP3Frame G H k) := by
  let profile := List.ofFn (fun c : Fin k => (size c,cycle c))
  have hk : k = 5 := by
    have hlen := hShape.length_eq
    simpa [profile,sevenTenP3FourIsolates] using hlen
  have hType (c : Fin k) : (size c = 3 ∧ cycle c = false) ∨ (size c = 1 ∧ cycle c = false) := by
    have hm := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩)
    simp [sevenTenP3FourIsolates] at hm
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr hm
  have hThreeMem : (3,false) ∈ profile := hShape.mem_iff.mpr (by simp [sevenTenP3FourIsolates])
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hThreeMem
  have hc3 : size c = 3 := congrArg Prod.fst hc
  have hcCycle : cycle c = false := congrArg Prod.snd hc
  have hRest (d : Fin k) (hd : d ≠ c) : size d = 1 := by
    rcases hType d with ⟨hd3,hdcyc⟩ | ⟨hd1,hdcyc⟩
    · let lower : Fin k → ℕ := fun j => 1 + (if j = c then 2 else 0) + (if j = d then 2 else 0)
      have hLower (j : Fin k) : lower j ≤ size j := by
        by_cases hjc : j = c
        · subst j
          simp [lower,hc3,hd,Ne.symm hd]
        · by_cases hjd : j = d
          · subst j
            simp [lower,hd3,hd]
          · rcases hType j with ⟨hj3,_⟩ | ⟨hj1,_⟩
            · simp [lower,hjc,hjd,hj3]
            · simp [lower,hjc,hjd,hj1]
      have hSumLower : (∑ j : Fin k, lower j) = k + 4 := by
        simp [lower,Finset.sum_add_distrib]
      have hBad := sum_le_sum (s := (univ : Finset (Fin k))) (f := lower) (g := size) (fun j _ => hLower j)
      rw [hSumLower,hTotal,hk] at hBad
      omega
    · exact hd1
  have hIcard : Fintype.card {d : Fin k // d ≠ c} = 4 := by
    subst k
    simp
  let path : Fin 3 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c,Fin.cast hc3.symm i⟩).val
      inj' := fun i j hij => by
        have he := e.injective (Subtype.ext hij)
        have hval := congrArg (fun z : Σ d : Fin k, Fin (size d) => z.2.val) he
        exact Fin.ext hval }
  let isolates : {d : Fin k // d ≠ c} ↪ Fin 67 :=
    { toFun := fun d => (e ⟨d.val,Fin.cast (hRest d.val d.property).symm (0 : Fin 1)⟩).val
      inj' := fun d f hdf => by
        have he := e.injective (Subtype.ext hdf)
        have hcomp := congrArg (fun z : Σ d : Fin k, Fin (size d) => z.1) he
        exact Subtype.ext hcomp }
  have hPpath : univ.map path ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c,Fin.cast hc3.symm i⟩).property
  have hPiso : univ.map isolates ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨i.val,Fin.cast (hRest i.val i.property).symm (0 : Fin 1)⟩).property
  have hPathAdj (i j : Fin 3) (hij : i < j) : Bare G (path i) (path j) ↔ j.val = i.val + 1 := by
    have hlt : Fin.cast hc3.symm i < Fin.cast hc3.symm j := by simpa using hij
    have h := hAdj c (Fin.cast hc3.symm i) (Fin.cast hc3.symm j) hlt
    change (Bare G (e ⟨c,Fin.cast hc3.symm i⟩).val (e ⟨c,Fin.cast hc3.symm j⟩).val) ↔
      j.val = i.val + 1
    simpa [hcCycle,Fin.val_cast] using h
  have hPathCap (i : Fin 3) :
      bareContacts G (eightTenHighs G H) (path i) ≤ if i.val = 1 then 2 else 1 := by
    have hCap := eight_ten_component_internal_degree_cap size cycle e hAdj hSep c (Fin.cast hc3.symm i)
    have hLoc := eight_ten_locate_sigma_label size cycle c (Fin.cast hc3.symm i) 0
    have hCap' := hCap
    unfold eightTenDegreeAt eightTenComponentLocate at hCap'
    rw [hLoc] at hCap'
    fin_cases i
    · change bareContacts G (eightTenHighs G H) (e ⟨c,Fin.cast hc3.symm (0 : Fin 3)⟩).val ≤ 1
      simpa [hc3,hcCycle,Fin.val_cast] using hCap'
    · change bareContacts G (eightTenHighs G H) (e ⟨c,Fin.cast hc3.symm (1 : Fin 3)⟩).val ≤ 2
      simpa [hc3,hcCycle,Fin.val_cast] using hCap'
    · change bareContacts G (eightTenHighs G H) (e ⟨c,Fin.cast hc3.symm (2 : Fin 3)⟩).val ≤ 1
      simpa [hc3,hcCycle,Fin.val_cast] using hCap'
  have hIsoZero (i : {d : Fin k // d ≠ c}) : bareContacts G (eightTenHighs G H) (isolates i) = 0 := by
    have hd := hRest i.val i.property
    exact eight_ten_singleton_component_isolated e hSep hd (Fin.cast hd.symm (0 : Fin 1))
  have hDisj : Disjoint (univ.map path) (univ.map isolates) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hij⟩ := mem_map.mp hy
    have he := e.injective (Subtype.ext hij)
    have hcomp := congrArg (fun z : Σ d : Fin k, Fin (size d) => z.1) he
    exact j.property (by simpa using hcomp)
  have hExhaust : eightTenHighs G H = univ.map path ∪ univ.map isolates := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨d,j⟩,hd⟩ := e.surjective ⟨x,hx⟩
      have hj : (e ⟨d,j⟩).val = x := by exact congrArg Subtype.val hd
      by_cases hdc : d = c
      · subst d
        let i : Fin 3 := Fin.cast hc3 j
        refine mem_union.mpr (Or.inl (mem_map.mpr ⟨i,mem_univ _,?_⟩))
        change (e ⟨c,Fin.cast hc3.symm (Fin.cast hc3 j)⟩).val = x
        simpa [Fin.cast_cast] using hj
      · have hd1 := hRest d hdc
        have hj0 : j = Fin.cast hd1.symm (0 : Fin 1) := by
          apply Fin.ext
          have hjlt : j.val < 1 := by simpa [hd1] using j.isLt
          have hjval : j.val = 0 := by omega
          simp [Fin.val_cast,hjval]
        refine mem_union.mpr (Or.inr (mem_map.mpr ⟨⟨d,hdc⟩,mem_univ _,?_⟩))
        change (e ⟨d,Fin.cast (hRest d hdc).symm (0 : Fin 1)⟩).val = x
        simpa [hj0] using hj
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact hPpath (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact hPiso (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have hIsoCard : (univ.map isolates).card = 4 := by simpa using hIcard
  exact ⟨⟨c,path,hPpath,hPathAdj,hPathCap,isolates,hPiso,hIsoCard,hIsoZero,hDisj,hExhaust⟩⟩

end Erdos151.Order67.RankTwelveCrossing
