import Order67ThirteenHighTwelveSevenSpokeFourProfiles

/-! Relabel the P3 + P2 + two singleton component profile. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

structure SevenTenP3P2Frame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (k : ℕ) where
  pathComponent : Fin k
  edgeComponent : Fin k
  components_ne : pathComponent ≠ edgeComponent
  path : Fin 3 ↪ Fin 67
  edge : Fin 2 ↪ Fin 67
  isolates : {c : Fin k // c ≠ pathComponent ∧ c ≠ edgeComponent} ↪ Fin 67
  path_subset : univ.map path ⊆ eightTenHighs G H
  edge_subset : univ.map edge ⊆ eightTenHighs G H
  isolates_subset : univ.map isolates ⊆ eightTenHighs G H
  path_adjacency : ∀ i j : Fin 3, i < j →
    (Bare G (path i) (path j) ↔ j.val = i.val + 1)
  edge_adjacency : Bare G (edge 0) (edge 1)
  path_edge_disjoint : Disjoint (univ.map path) (univ.map edge)
  path_isolates_disjoint : Disjoint (univ.map path) (univ.map isolates)
  edge_isolates_disjoint : Disjoint (univ.map edge) (univ.map isolates)
  separated : ∀ x y : Fin 67, x ∈ univ.map path → y ∈ univ.map edge → ¬ Bare G x y
  path_isolates_separated : ∀ x y : Fin 67, x ∈ univ.map path → y ∈ univ.map isolates → ¬ Bare G x y
  edge_isolates_separated : ∀ x y : Fin 67, x ∈ univ.map edge → y ∈ univ.map isolates → ¬ Bare G x y
  isolates_separated : ∀ x y : Fin 67, x ∈ univ.map isolates → y ∈ univ.map isolates →
    x ≠ y → ¬ Bare G x y
  exhaustive : eightTenHighs G H = univ.map path ∪ univ.map edge ∪ univ.map isolates
  isolate_components_card : Fintype.card {c : Fin k // c ≠ pathComponent ∧ c ≠ edgeComponent} = 2

open Classical in
theorem seven_ten_p3_p2_frame_of_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hTotal : (∑ c, size c) = 7)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d →
        ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (hShape : (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3P2TwoIsolates) :
    Nonempty (SevenTenP3P2Frame G H k) := by
  let profile := List.ofFn (fun c : Fin k => (size c, cycle c))
  have hk : k = 4 := by
    have hlen := hShape.length_eq
    simpa [profile, sevenTenP3P2TwoIsolates] using hlen
  have hType (c : Fin k) :
      (size c = 3 ∧ cycle c = false) ∨ (size c = 2 ∧ cycle c = false) ∨
      (size c = 1 ∧ cycle c = false) := by
    have hm := hShape.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩)
    simp only [sevenTenP3P2TwoIsolates, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, or_self] at hm
    rcases hm with hm | hm | hm <;> simp_all
  have hPathMem : (3,false) ∈ profile := hShape.mem_iff.mpr (by simp [sevenTenP3P2TwoIsolates])
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hPathMem
  have hc3 : size c = 3 := congrArg Prod.fst hc
  have hcCycle : cycle c = false := congrArg Prod.snd hc
  have hEdgeMem : (2,false) ∈ profile := hShape.mem_iff.mpr (by simp [sevenTenP3P2TwoIsolates])
  obtain ⟨d,hd⟩ := List.mem_ofFn.mp hEdgeMem
  have hd2 : size d = 2 := congrArg Prod.fst hd
  have hdCycle : cycle d = false := congrArg Prod.snd hd
  have hcd : c ≠ d := by
    intro h
    subst d
    omega
  have hOther (z : Fin k) (hz : z ≠ c) (hz' : z ≠ d) : size z = 1 := by
    let base : Fin k → ℕ := fun j => 1 + (if j = c then 2 else 0) + (if j = d then 1 else 0)
    have hb (j : Fin k) : base j ≤ size j := by
      by_cases hjc : j = c
      · subst j
        simp [base, hc3, hcd]
      · by_cases hjd : j = d
        · subst j
          simp [base, hd2, hcd.symm]
        · rcases hType j with ⟨h3,_⟩ | ⟨h2,_⟩ | ⟨h1,_⟩
          · simp [base,hjc,hjd,h3]
          · simp [base,hjc,hjd,h2]
          · simp [base,hjc,hjd,h1]
    have hBase : (∑ j : Fin k, base j) = 7 := by
      simp [base, sum_add_distrib, sum_ite_eq', hcd, hk]
    rcases hType z with ⟨h3,_⟩ | ⟨h2,_⟩ | ⟨h1,_⟩
    · have hs := sum_le_sum (s := univ) (f := fun j : Fin k => base j + if j = z then 2 else 0)
        (g := size) (by
          intro j hj
          by_cases hjz : j = z
          · subst j
            have hbz : base z = 1 := by simp [base,hz,hz']
            rw [hbz]
            rw [h3]
            norm_num
          · have := hb j
            simpa [hjz] using this)
      have hExtra : (∑ j : Fin k, if j = z then 2 else 0) = 2 := by simp
      rw [sum_add_distrib, hBase, hExtra, hTotal] at hs
      omega
    · have hs := sum_le_sum (s := univ) (f := fun j : Fin k => base j + if j = z then 1 else 0)
        (g := size) (by
          intro j hj
          by_cases hjz : j = z
          · subst j
            have hbz : base z = 1 := by simp [base,hz,hz']
            rw [hbz]
            rw [h2]
            norm_num
          · have := hb j
            simpa [hjz] using this)
      have hExtra : (∑ j : Fin k, if j = z then 1 else 0) = 1 := by simp
      rw [sum_add_distrib, hBase, hExtra, hTotal] at hs
      omega
    · exact h1
  let path : Fin 3 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨c, Fin.cast hc3.symm i⟩).val
      inj' := fun i j hij => by
        have he := e.injective (Subtype.ext hij)
        exact Fin.ext (congrArg (fun z : Σ x : Fin k, Fin (size x) => z.2.val) he) }
  let edge : Fin 2 ↪ Fin 67 :=
    { toFun := fun i => (e ⟨d, Fin.cast hd2.symm i⟩).val
      inj' := fun i j hij => by
        have he := e.injective (Subtype.ext hij)
        exact Fin.ext (congrArg (fun z : Σ x : Fin k, Fin (size x) => z.2.val) he) }
  let O := (univ : Finset (Fin k)).erase c |>.erase d
  have hOcard : O.card = 2 := by
    have hcU : c ∈ (univ : Finset (Fin k)) := mem_univ _
    have hdU : d ∈ (univ.erase c : Finset (Fin k)) := mem_erase.mpr ⟨hcd.symm, mem_univ _⟩
    rw [show O = (univ.erase c).erase d by rfl, card_erase_of_mem hdU,
      card_erase_of_mem hcU]
    simp [hk]
  obtain ⟨a,b,hab,habEq⟩ := card_eq_two.mp hOcard
  have haO : a ∈ O := by rw [habEq]; simp
  have hbO : b ∈ O := by rw [habEq]; simp
  have hRest (z : Fin k) (hz : z ∈ O) : size z = 1 := by
    apply hOther z
    · exact (mem_erase.mp (mem_erase.mp hz).2).1
    · exact (mem_erase.mp hz).1
  let isoIndex : Fin 2 ↪ Fin k :=
    { toFun := fun i => if i.val = 0 then a else b
      inj' := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all }
  have hIso0 : isoIndex 0 = a := by simp [isoIndex]
  have hIso1 : isoIndex 1 = b := by simp [isoIndex]
  have hiO (i : Fin 2) : isoIndex i ∈ O := by
    fin_cases i <;> simp [hIso0,hIso1,haO,hbO]
  let isolates : {z : Fin k // z ≠ c ∧ z ≠ d} ↪ Fin 67 :=
    { toFun := fun z => (e ⟨z.val, Fin.cast (hRest z.val (by
        simp [O, z.property.1, z.property.2])).symm (0 : Fin 1)⟩).val
      inj' := fun z w h => by
        have he := e.injective (Subtype.ext h)
        exact Subtype.ext (congrArg (fun y : Σ x : Fin k, Fin (size x) => y.1) he) }
  let pathComponent := c
  let edgeComponent := d
  have hPathAdj (i j : Fin 3) (hij : i < j) :
      (Bare G (path i) (path j) ↔ j.val = i.val + 1) := by
    have hlt : Fin.cast hc3.symm i < Fin.cast hc3.symm j := by simpa using hij
    have h := hAdj c (Fin.cast hc3.symm i) (Fin.cast hc3.symm j) hlt
    change (Bare G (e ⟨c, Fin.cast hc3.symm i⟩).val (e ⟨c, Fin.cast hc3.symm j⟩).val) ↔ _
    simpa [hcCycle, Fin.val_cast] using h
  have hEdgeAdj : Bare G (edge 0) (edge 1) := by
    have hlt : Fin.cast hd2.symm (0 : Fin 2) < Fin.cast hd2.symm (1 : Fin 2) := by
      change 0 < 1
      decide
    have h := (hAdj d _ _ hlt).mpr (Or.inl (by simp [Fin.val_cast]))
    change Bare G (edge 0) (edge 1)
    exact h
  have hPathSub : univ.map path ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨c, Fin.cast hc3.symm i⟩).property
  have hEdgeSub : univ.map edge ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨d, Fin.cast hd2.symm i⟩).property
  have hIsoSub : univ.map isolates ⊆ eightTenHighs G H := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    exact (e ⟨z.val, Fin.cast (hOther z.val z.property.1 z.property.2).symm 0⟩).property
  have hSepPE : ∀ x y, x ∈ univ.map path → y ∈ univ.map edge → ¬ Bare G x y := by
    intro x y hx hy hxy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact hSep c d _ _ hcd hxy
  have hSepPI : ∀ x y, x ∈ univ.map path → y ∈ univ.map isolates → ¬ Bare G x y := by
    intro x y hx hy hxy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hy
    exact hSep c z.val _ _ z.property.1.symm hxy
  have hSepEI : ∀ x y, x ∈ univ.map edge → y ∈ univ.map isolates → ¬ Bare G x y := by
    intro x y hx hy hxy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hy
    exact hSep d z.val _ _ z.property.2.symm hxy
  have hSepII : ∀ x y, x ∈ univ.map isolates → y ∈ univ.map isolates → x ≠ y → ¬ Bare G x y := by
    intro x y hx hy hxy hBare
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := mem_map.mp hy
    have hzw : z.val ≠ w.val := by
      intro h
      apply hxy
      exact congrArg isolates (Subtype.ext h)
    exact hSep z.val w.val (Fin.cast (hOther z.val z.property.1 z.property.2).symm 0)
      (Fin.cast (hOther w.val w.property.1 w.property.2).symm 0) hzw hBare
  have hDisPE : Disjoint (univ.map path) (univ.map edge) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hij⟩ := mem_map.mp hy
    have he := e.injective (Subtype.ext hij)
    have hcomp := congrArg (fun z : Σ x : Fin k, Fin (size x) => z.1) he
    exact hcd hcomp.symm
  have hDisPI : Disjoint (univ.map path) (univ.map isolates) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨z,_,hiz⟩ := mem_map.mp hy
    have he := e.injective (Subtype.ext hiz)
    have hcomp := congrArg (fun y : Σ x : Fin k, Fin (size x) => y.1) he
    exact z.property.1 hcomp
  have hDisEI : Disjoint (univ.map edge) (univ.map isolates) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨z,_,hiz⟩ := mem_map.mp hy
    have he := e.injective (Subtype.ext hiz)
    have hcomp := congrArg (fun y : Σ x : Fin k, Fin (size x) => y.1) he
    exact z.property.2 hcomp
  have hExhaust : eightTenHighs G H = univ.map path ∪ univ.map edge ∪ univ.map isolates := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨z,i⟩,he⟩ := e.surjective ⟨x,hx⟩
      have hv : (e ⟨z,i⟩).val = x := congrArg Subtype.val he
      by_cases hzc : z = c
      · subst z
        apply mem_union.mpr
        left
        apply mem_union.mpr
        left
        refine mem_map.mpr ⟨Fin.cast hc3 i, mem_univ _, ?_⟩
        change (e ⟨c, Fin.cast hc3.symm (Fin.cast hc3 i)⟩).val = x
        simpa [Fin.cast_cast] using hv
      · by_cases hzd : z = d
        · subst z
          apply mem_union.mpr
          left
          apply mem_union.mpr
          right
          refine mem_map.mpr ⟨Fin.cast hd2 i, mem_univ _, ?_⟩
          change (e ⟨d, Fin.cast hd2.symm (Fin.cast hd2 i)⟩).val = x
          simpa [Fin.cast_cast] using hv
        · apply mem_union.mpr
          right
          have hzO : z ∈ O := by simp [O,hzc,hzd]
          have hzsize := hRest z hzO
          refine mem_map.mpr ⟨⟨z, hzc, hzd⟩, mem_univ _, ?_⟩
          change (e ⟨z, Fin.cast hzsize.symm (0 : Fin 1)⟩).val = x
          have hi : i = Fin.cast hzsize.symm 0 := by
            apply Fin.ext
            simp [Fin.val_cast]
            omega
          simpa [hi] using hv
    · intro hx
      rcases mem_union.mp hx with hpe | hiso
      · rcases mem_union.mp hpe with hpath | hedge
        · obtain ⟨i,_,rfl⟩ := mem_map.mp hpath
          exact hPathSub (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
        · obtain ⟨i,_,rfl⟩ := mem_map.mp hedge
          exact hEdgeSub (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      · obtain ⟨z,_,rfl⟩ := mem_map.mp hiso
        exact hIsoSub (mem_map.mpr ⟨z,mem_univ _,rfl⟩)
  have hIsoCard : Fintype.card {z : Fin k // z ≠ c ∧ z ≠ d} = 2 := by
    have hEquiv : {z : Fin k // z ≠ c ∧ z ≠ d} ≃ {z : Fin k // z ∈ O} := by
      refine Equiv.ofBijective (fun z => ⟨z.val, by simp [O,z.property.1,z.property.2]⟩) ?_
      constructor
      · intro z w h
        exact Subtype.ext (congrArg (fun x : {x : Fin k // x ∈ O} => x.val) h)
      · intro z
        refine ⟨⟨z.val, ?_, ?_⟩, Subtype.ext rfl⟩
        · exact (mem_erase.mp (mem_erase.mp z.property).2).1
        · exact (mem_erase.mp z.property).1
    rw [Fintype.card_congr hEquiv, Fintype.card_coe]
    exact hOcard
  exact ⟨⟨c,d,hcd,path,edge,isolates,hPathSub,hEdgeSub,hIsoSub,hPathAdj,hEdgeAdj,
    hDisPE,hDisPI,hDisEI,hSepPE,hSepPI,hSepEI,hSepII,hExhaust,hIsoCard⟩⟩

end Erdos151.Order67.RankTwelveCrossing
