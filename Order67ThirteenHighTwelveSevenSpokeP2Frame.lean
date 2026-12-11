import Order67ThirteenHighTwelveSevenSpokeComponentEnumeration
import Order67ThirteenHighTwelveEightTenComponentIndex
import Order67ThirteenHighTwelveEightTenP5Frame
import Mathlib.Data.Fin.Tuple.Take

/-! Extract the edge and the five singleton components from the P2+5I profile. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open Erdos151.Order67

structure SevenTenP2Frame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (k : ℕ) where
  edgeComponent : Fin k
  edge : Fin 2 ↪ Fin 67
  edge_subset : univ.map edge ⊆ eightTenHighs G H
  edge_bare : Bare G (edge 0) (edge 1)
  isolates : {d : Fin k // d ≠ edgeComponent} ↪ Fin 67
  isolates_subset : univ.map isolates ⊆ eightTenHighs G H
  isolates_card : (univ.map isolates).card = 5
  isolates_zero : ∀ i, bareContacts G (eightTenHighs G H) (isolates i) = 0
  disjoint : Disjoint (univ.map edge) (univ.map isolates)
  exhaustive : eightTenHighs G H = univ.map edge ∪ univ.map isolates

open Classical in
theorem seven_ten_p2_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 7)
    (hPos : ∀ c, 0 < size c) (hCycle : ∀ c, cycle c = true → 4 ≤ size c)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP2FiveIsolates) :
    Nonempty (SevenTenP2Frame G H k) := by
  let profile := List.ofFn (fun c : Fin k => (size c,cycle c))
  have hk : k = 6 := by
    have hlen := hShape.length_eq
    simpa [profile,sevenTenP2FiveIsolates] using hlen
  have hType (c : Fin k) : (size c = 2 ∧ cycle c = false) ∨ (size c = 1 ∧ cycle c = false) := by
    have hm := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩)
    simp [sevenTenP2FiveIsolates] at hm
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr hm
  have hTwoMem : (2,false) ∈ profile := hShape.mem_iff.mpr (by simp [sevenTenP2FiveIsolates])
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hTwoMem
  have hc2 : size c = 2 := congrArg Prod.fst hc
  have hcCycle : cycle c = false := congrArg Prod.snd hc
  have hRest (d : Fin k) (hd : d ≠ c) : size d = 1 := by
    rcases hType d with ⟨hd2,hdcyc⟩ | ⟨hd1,hdcyc⟩
    · let lower : Fin k → ℕ := fun j => 1 + (if j = c then 1 else 0) + (if j = d then 1 else 0)
      have hLower (j : Fin k) : lower j ≤ size j := by
        by_cases hjc : j = c
        · subst j
          simp [lower,hc2,hd,Ne.symm hd]
        · by_cases hjd : j = d
          · subst j
            simp [lower,hd2,hd,Ne.symm hd]
          · rcases hType j with ⟨hj2,_⟩ | ⟨hj1,_⟩
            · simp [lower,hjc,hjd,hj2]
            · simp [lower,hjc,hjd,hj1]
      have hSumLower : (∑ j : Fin k, lower j) = k + 2 := by
        simp [lower,Finset.sum_add_distrib]
      have hBad := sum_le_sum (s := (univ : Finset (Fin k))) (f := lower) (g := size) (fun j _ => hLower j)
      rw [hSumLower,hTotal,hk] at hBad
      omega
    · exact hd1
  have hIcard : Fintype.card {d : Fin k // d ≠ c} = 5 := by
    subst k
    simp
  let edge : Fin 2 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c,Fin.cast hc2.symm i⟩).val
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
  have hPedge : univ.map edge ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c,Fin.cast hc2.symm i⟩).property
  have hPiso : univ.map isolates ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨i.val,Fin.cast (hRest i.val i.property).symm (0 : Fin 1)⟩).property
  have hEdgeBare : Bare G (edge 0) (edge 1) := by
    have hlt : (Fin.cast hc2.symm (0 : Fin 2)) < Fin.cast hc2.symm (1 : Fin 2) := by simp [Fin.lt_def]
    have h := hAdj c (Fin.cast hc2.symm (0 : Fin 2)) (Fin.cast hc2.symm (1 : Fin 2)) hlt
    have hPath := h.mpr (Or.inl (by simp [Fin.val_cast]))
    change Bare G (e ⟨c,Fin.cast hc2.symm (0 : Fin 2)⟩).val
      (e ⟨c,Fin.cast hc2.symm (1 : Fin 2)⟩).val
    exact hPath
  have hIsoZero (i : {d : Fin k // d ≠ c}) : bareContacts G (eightTenHighs G H) (isolates i) = 0 := by
    have hd := hRest i.val i.property
    exact eight_ten_singleton_component_isolated e hSep hd (Fin.cast hd.symm (0 : Fin 1))
  have hDisj : Disjoint (univ.map edge) (univ.map isolates) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hij⟩ := mem_map.mp hy
    have he := e.injective (Subtype.ext hij)
    have hcEq := congrArg (fun z : Σ d : Fin k, Fin (size d) => z.1) he
    exact j.property (by simpa using hcEq)
  have hExhaust : eightTenHighs G H = univ.map edge ∪ univ.map isolates := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨d,j⟩,hd⟩ := e.surjective ⟨x,hx⟩
      have hj : (e ⟨d,j⟩).val = x := by exact congrArg Subtype.val hd
      by_cases hdc : d = c
      · subst d
        let i : Fin 2 := Fin.cast hc2 j
        refine mem_union.mpr (Or.inl (mem_map.mpr ⟨i,mem_univ _,?_⟩))
        change (e ⟨c,Fin.cast hc2.symm (Fin.cast hc2 j)⟩).val = x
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
        exact hPedge (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact hPiso (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have hIsoCard : (univ.map isolates).card = 5 := by
    simp [hIcard]
  exact ⟨⟨c,edge,hPedge,hEdgeBare,isolates,hPiso,hIsoCard,hIsoZero,hDisj,hExhaust⟩⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
theorem seven_ten_no_fixed_involution_fin5 (f : Fin 5 → Fin 5)
    (hinv : ∀ i, f (f i) = i) (hfixed : ∀ i, f i ≠ i) : False := by
  revert f
  decide

theorem seven_ten_no_unique_symmetric_partner_on_five
    {α : Type*} [DecidableEq α] (A : Finset α) (hA : A.card = 5)
    (R : α → α → Prop) (hSymm : ∀ x y, R x y → R y x)
    (hUnique : ∀ x ∈ A, ∃! y, y ∈ A ∧ y ≠ x ∧ R x y) : False := by
  let S := {x // x ∈ A}
  have hCardS : Fintype.card S = 5 := by simpa [S] using hA
  let existsPartner (x : S) : ∃! y : S, y.val ≠ x.val ∧ R x.val y.val := by
    obtain ⟨y,hy,huniq⟩ := hUnique x.val x.property
    refine ⟨⟨y,hy.1⟩,⟨hy.2.1,hy.2.2⟩,?_⟩
    intro z hz
    apply Subtype.ext
    exact huniq z.val ⟨z.property,hz.1,hz.2⟩
  let f : S → S := fun x => Classical.choose (existsPartner x)
  have hfSpec (x : S) : (f x).val ≠ x.val ∧ R x.val (f x).val :=
    (Classical.choose_spec (existsPartner x)).1
  have hfUnique (x z : S) (hz : z.val ≠ x.val ∧ R x.val z.val) : f x = z :=
    ((Classical.choose_spec (existsPartner x)).2 z hz).symm
  have hinv (x : S) : f (f x) = x := by
    apply hfUnique
    exact ⟨Ne.symm (hfSpec x).1,hSymm _ _ (hfSpec x).2⟩
  let e : Fin 5 ≃ S := (finCongr hCardS).symm.trans (Fintype.equivFin S).symm
  let g : Fin 5 → Fin 5 := fun i => e.symm (f (e i))
  have hginv (i : Fin 5) : g (g i) = i := by
    simp [g,hinv]
  have hgf (i : Fin 5) : g i ≠ i := by
    intro heq
    have he := congrArg e heq
    exact (hfSpec (e i)).1 (by simpa [g] using he)
  exact seven_ten_no_fixed_involution_fin5 g hginv hgf
end Erdos151.Order67.RankTwelveCrossing
