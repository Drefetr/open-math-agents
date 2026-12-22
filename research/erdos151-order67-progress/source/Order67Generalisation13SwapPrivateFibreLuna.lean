import Order67Generalisation13SwapCensus
import Order67Generalisation13PoolLowerAssembly
import Order67Generalisation13MissedGroup
import Order67Generalisation13SaturatedPrivate
import Mathlib.Tactic

/-! Private fibres in the rooted four-anchor census. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical

variable {G : Graph} {v : Fin 67} {A : Finset (Fin 67)}

private theorem indep_insert_misses {I : Finset (Fin 67)} {x : Fin 67}
    (hI : G.IsIndepSet (I : Set (Fin 67)))
    (hMiss : ∀ y ∈ I, ¬ G.Adj x y) :
    G.IsIndepSet ((insert x I : Finset (Fin 67)) : Set (Fin 67)) := by
  intro a ha b hb hab hAdj
  rcases mem_insert.mp ha with rfl | haI <;>
    rcases mem_insert.mp hb with rfl | hbI
  · exact hab rfl
  · exact hMiss b hbI hAdj
  · exact hMiss a haI hAdj.symm
  · exact hI haI hbI hab hAdj

private theorem safe_union_no_cross {X Y : Finset (Fin 67)}
    (hX : Safe G X) (hY : Safe G Y)
    (hBare : ∀ x ∈ X, ∀ y ∈ Y, ¬ Bare G x y)
    (hXXY : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y,
      ¬ (G.Adj x x' ∧ G.Adj x y ∧ G.Adj x' y))
    (hYYX : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x ∈ X,
      ¬ (G.Adj y y' ∧ G.Adj y x ∧ G.Adj y' x)) : Safe G (X ∪ Y) := by
  constructor
  · intro a ha b hb c hc hTri
    rcases mem_union.mp ha with haX | haY <;>
      rcases mem_union.mp hb with hbX | hbY <;>
      rcases mem_union.mp hc with hcX | hcY
    · exact hX.1 a haX b hbX c hcX hTri
    · exact hXXY a haX b hbX c hcY hTri
    · exact hXXY a haX c hcX b hbY ⟨hTri.2.1,hTri.1,hTri.2.2.symm⟩
    · exact hYYX b hbY c hcY a haX ⟨hTri.2.2,hTri.1.symm,hTri.2.1.symm⟩
    · exact hXXY b hbX c hcX a haY ⟨hTri.2.2,hTri.1.symm,hTri.2.1.symm⟩
    · exact hYYX a haY c hcY b hbX ⟨hTri.2.1,hTri.1,hTri.2.2.symm⟩
    · exact hYYX a haY b hbY c hcX hTri
    · exact hY.1 a haY b hbY c hcY hTri
  · intro a ha b hb hAdj
    rcases mem_union.mp ha with haX | haY <;> rcases mem_union.mp hb with hbX | hbY
    · exact hX.2 a haX b hbX hAdj
    · exact hBare a haX b hbY hAdj
    · exact hBare b hbX a haY (bare_symm hAdj)
    · exact hY.2 a haY b hbY hAdj

private theorem safe_add_vertex_over_independent {S Q : Finset (Fin 67)} {x : Fin 67}
    (hBase : Safe G (S ∪ Q)) (hP : Safe G (insert x S))
    (hQ : G.IsIndepSet (Q : Set (Fin 67)))
    (hMiss : ∀ q ∈ Q, ¬ G.Adj x q) : Safe G (insert x (S ∪ Q)) := by
  have hBare : ∀ z ∈ insert x S, ∀ q ∈ Q, ¬ Bare G z q := by
    intro z hz q hq hB
    rcases mem_insert.mp hz with rfl | hzS
    · exact hMiss q hq hB.1
    · exact hBase.2 z (mem_union_left Q hzS) q (mem_union_right S hq) hB
  have hXXY : ∀ z ∈ insert x S, ∀ z' ∈ insert x S, ∀ q ∈ Q,
      ¬ (G.Adj z z' ∧ G.Adj z q ∧ G.Adj z' q) := by
    intro z hz z' hz' q hq hTri
    rcases mem_insert.mp hz with rfl | hzS
    · exact hMiss q hq hTri.2.1
    · rcases mem_insert.mp hz' with rfl | hz'S
      · exact hMiss q hq hTri.2.2
      · exact hBase.1 z (mem_union_left Q hzS) z' (mem_union_left Q hz'S)
          q (mem_union_right S hq) hTri
  have hYYX : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ z ∈ insert x S,
      ¬ (G.Adj q q' ∧ G.Adj q z ∧ G.Adj q' z) := by
    intro q hq q' hq' z hz hTri
    rcases mem_insert.mp hz with rfl | hzS
    · exact hMiss q hq hTri.2.1.symm
    · exact hBase.1 q (mem_union_right S hq) q' (mem_union_right S hq')
        z (mem_union_left Q hzS) hTri
  have hLeft : Safe G (insert x S) := hP
  have hRight : Safe G Q := by
    constructor
    · intro a ha b hb c hc hTri
      exact hQ ha hb hTri.1.ne hTri.1
    · intro a ha b hb hAdj
      exact hQ ha hb hAdj.1.ne hAdj.1
  have hUnion := safe_union_no_cross hLeft hRight hBare hXXY hYYX
  have hEq : insert x (S ∪ Q) = (insert x S) ∪ Q := by
    ext z
    simp only [mem_insert, mem_union]
    tauto
  rw [hEq]
  exact hUnion

private theorem fibre_mem_addable {x : Fin 67} (hS : Safe G (G.neighborFinset v))
    (hx : x ∈ fibre G v A a) : x ∈ addableOutside G v := by
  rcases mem_filter.mp hx with ⟨hxOut, hxFacts⟩
  exact mem_filter.mpr ⟨hxOut, addable_of_zero_eligible hS hxOut hxFacts.1⟩

private theorem exists_max_independent_subset (R : Finset (Fin 67)) :
    ∃ A : Finset (Fin 67), A ⊆ R ∧ G.IsIndepSet (A : Set (Fin 67)) ∧
      ∀ J ⊆ R, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card := by
  classical
  let Q := R.powerset.filter (fun B : Finset (Fin 67) => G.IsIndepSet (B : Set (Fin 67)))
  have hQ : Q.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset R), ?_⟩⟩
    intro x hx y hy hxy
    exact False.elim (notMem_empty x hx)
  obtain ⟨A, hA, hMax⟩ := Finset.exists_max_image Q Finset.card hQ
  have hAS : A ⊆ R := mem_powerset.mp (mem_filter.mp hA).1
  have hInd : G.IsIndepSet (A : Set (Fin 67)) := (mem_filter.mp hA).2
  refine ⟨A, hAS, hInd, ?_⟩
  intro J hJR hJ
  exact hMax J (mem_filter.mpr ⟨mem_powerset.mpr hJR, hJ⟩)

private theorem fibre_unique_anchor (hInd : G.IsIndepSet (A : Set (Fin 67)))
    {a x : Fin 67} (ha : a ∈ A)
    (hx : x ∈ fibre G v A a) :
    x ∉ A ∧ G.Adj a x ∧ ∀ z ∈ A.erase a, ¬ G.Adj z x := by
  rcases mem_filter.mp hx with ⟨hxOut, hFacts⟩
  rcases hFacts with ⟨_, hAx, hHit⟩
  have hAfilter : a ∈ A.filter (fun z => G.Adj z x) := mem_filter.mpr ⟨ha,hAx⟩
  have hUnique : ∀ z ∈ A.filter (fun z => G.Adj z x), z = a := by
    intro z hz
    by_contra hne
    have hNe : a ≠ z := fun he => hne he.symm
    have hpairSub : ({a,z} : Finset (Fin 67)) ⊆ A.filter (fun z => G.Adj z x) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hAfilter
      · exact hz
    have hpair : ({a,z} : Finset (Fin 67)).card = 2 := by simp [hNe]
    have : 2 ≤ (A.filter fun z => G.Adj z x).card := hpair ▸ card_le_card hpairSub
    change 2 ≤ hit G A x at this
    change hit G A x = 1 at hHit
    omega
  refine ⟨?_, hAx, ?_⟩
  · intro hxa
    have hne : a ≠ x := by intro he; subst x; exact G.irrefl hAx
    exact hInd ha hxa hne hAx
  · intro z hz hzx
    have hzmem : z ∈ A.filter (fun z => G.Adj z x) :=
      mem_filter.mpr ⟨mem_of_mem_erase hz,hzx⟩
    have heq := hUnique z hzmem
    exact (ne_of_mem_erase hz) heq

private theorem fibre_pair_adj (hInd : G.IsIndepSet (A : Set (Fin 67)))
    (hS : Safe G (G.neighborFinset v))
    (hAR : A ⊆ addableOutside G v)
    (hMax : ∀ J ⊆ addableOutside G v, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card)
    {a x y : Fin 67} (ha : a ∈ A) (hx : x ∈ fibre G v A a) (hy : y ∈ fibre G v A a)
    (hxy : x ≠ y) : G.Adj x y := by
  have hxf := fibre_unique_anchor hInd ha hx
  have hyf := fibre_unique_anchor hInd ha hy
  by_contra hNo
  have hQ : G.IsIndepSet ((A.erase a : Finset (Fin 67)) : Set (Fin 67)) :=
    hInd.mono (erase_subset _ _)
  have hxMiss : ∀ z ∈ A.erase a, ¬ G.Adj x z := by
    intro z hz hAdj
    exact hxf.2.2 z hz (G.adj_comm z x |>.mpr hAdj)
  have hyMiss : ∀ z ∈ A.erase a, ¬ G.Adj y z := by
    intro z hz hAdj
    exact hyf.2.2 z hz (G.adj_comm z y |>.mpr hAdj)
  have hIndXY : G.IsIndepSet
      ((insert x (insert y (A.erase a) : Finset (Fin 67)) : Finset (Fin 67)) : Set (Fin 67)) := by
    apply indep_insert_misses
    · exact indep_insert_misses hQ hyMiss
    · intro z hz
      rcases mem_insert.mp hz with rfl | hzQ
      · exact hNo
      · exact hxMiss z hzQ
  have hSub : insert x (insert y (A.erase a)) ⊆ addableOutside G v := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact fibre_mem_addable hS hx
    · rcases mem_insert.mp hz with rfl | hzQ
      · exact fibre_mem_addable hS hy
      · exact hAR (mem_of_mem_erase hzQ)
  have hxNotA : x ∉ A := hxf.1
  have hyNotA : y ∉ A := hyf.1
  have hyN : y ∉ A.erase a := fun hh => hyNotA (mem_of_mem_erase hh)
  have hxN : x ∉ insert y (A.erase a) := by
    intro hh
    rcases mem_insert.mp hh with he | hq
    · exact hxy he
    · exact hxNotA (mem_of_mem_erase hq)
  have hCard : (insert x (insert y (A.erase a))).card = A.card + 1 := by
    simp [hxN, hyN, ha]
    have hApos : 1 ≤ A.card := card_pos.mpr ⟨a,ha⟩
    omega
  have hle := hMax _ hSub hIndXY
  omega

private theorem safe_anchor_union (hS : Safe G (G.neighborFinset v))
    (ba : Basis G v A) : Safe G (G.neighborFinset v ∪ A) :=
  independent_addable_union hS ba.ind (fun z hz =>
    addable_of_zero_eligible hS (ba.sub hz) (ba.zero z hz))

private theorem anchor_disjoint (ba : Basis G v A) :
    Disjoint (G.neighborFinset v) A := by
  refine disjoint_left.mpr ?_
  intro x hxS hxA
  exact (mem_filter.mp (ba.sub hxA)).2.2 ((G.mem_neighborFinset v x).mp hxS)

private theorem basis_addable_max (rt : Root G v) (ba : Basis G v A) :
    A ⊆ addableOutside G v ∧
      ∀ J ⊆ addableOutside G v, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card := by
  have hS : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
  have hAR : A ⊆ addableOutside G v := by
    intro z hz
    exact mem_filter.mpr ⟨ba.sub hz, addable_of_zero_eligible hS (ba.sub hz) (ba.zero z hz)⟩
  refine ⟨hAR, ?_⟩
  intro J hJ hInd
  have hSafe := independent_addable_union hS hInd (fun z hz => (mem_filter.mp (hJ hz)).2)
  have hDisj : Disjoint (G.neighborFinset v) J := by
    refine disjoint_left.mpr ?_
    intro z hzS hzJ
    exact (mem_filter.mp (mem_filter.mp (hJ hzJ)).1).2.2
      ((G.mem_neighborFinset v z).mp hzS)
  have hBound := rt.safe _ hSafe
  have hsCard : (G.neighborFinset v).card = 9 := by
    rw [G.card_neighborFinset_eq_degree, rt.deg]
  rw [card_union_of_disjoint hDisj, hsCard] at hBound
  have hAsize := ba.size
  omega

theorem fibre_base_extensions (rt : Root G v) (ba : Basis G v A)
    {a x : Fin 67} (ha : a ∈ A) (hx : x ∈ fibre G v A a) :
    ∃ B : Finset (Fin 67), B = G.neighborFinset v ∪ A.erase a ∧ B.card = 12 ∧
      Safe G B ∧ Safe G (insert a B) ∧ Safe G (insert x B) := by
  let S := G.neighborFinset v
  let B := S ∪ A.erase a
  have hS : Safe G S := Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
  have hAR : A ⊆ addableOutside G v := by
    intro z hz
    exact mem_filter.mpr ⟨ba.sub hz,
      addable_of_zero_eligible hS (ba.sub hz) (ba.zero z hz)⟩
  have hB : Safe G B := by
    exact independent_addable_union hS (ba.ind.mono (erase_subset _ _))
      (fun z hz => (mem_filter.mp (hAR (mem_of_mem_erase hz))).2)
  have hBcard : B.card = 12 := by
    dsimp [B, S]
    rw [card_union_of_disjoint ((anchor_disjoint ba).mono_right (erase_subset _ _)),
      card_erase_of_mem ha]
    have hs : (G.neighborFinset v).card = 9 := by
      rw [G.card_neighborFinset_eq_degree, rt.deg]
    rw [hs, ba.size]
  have hFull : Safe G (S ∪ A) := safe_anchor_union hS ba
  have hBsafeA : Safe G (insert a B) := by
    have hEq : insert a B = S ∪ A := by
      dsimp [B, S]
      ext z
      simp only [mem_insert, mem_union, mem_erase]
      constructor
      · rintro (hza | (hzS | ⟨hne,hzA⟩))
        · subst z; exact Or.inr ha
        · exact Or.inl hzS
        · exact Or.inr hzA
      · rintro (hzS | hzA)
        · exact Or.inr (Or.inl hzS)
        · by_cases hza : z = a
          · exact Or.inl hza
          · exact Or.inr (Or.inr ⟨hza,hzA⟩)
    simpa [hEq] using hFull
  have hxf := fibre_unique_anchor ba.ind ha hx
  have hxR : x ∈ addableOutside G v := mem_filter.mpr ⟨
    (mem_filter.mp hx).1,
    addable_of_zero_eligible hS (mem_filter.mp hx).1 (mem_filter.mp hx).2.1⟩
  have hBsafeX : Safe G (insert x B) := by
    apply safe_add_vertex_over_independent hB (mem_filter.mp hxR).2
      (ba.ind.mono (erase_subset _ _))
    intro z hz hAdj
    exact hxf.2.2 z hz (G.adj_comm z x |>.mpr hAdj)
  exact ⟨B, rfl, hBcard, hB, hBsafeA, hBsafeX⟩

theorem fibre_nonbare_has_common_S_neighbor (rt : Root G v) (ba : Basis G v A)
    {a p : Fin 67} (ha : a ∈ A) (hp : p ∈ fibre G v A a)
    (hNotBare : ¬ Bare G a p) :
    ∃ i ∈ G.neighborFinset v, G.Adj a i ∧ G.Adj p i := by
  obtain ⟨B,hBdef,hBcard,hBsafe,hBsafeA,hBsafeP⟩ := fibre_base_extensions rt ba ha hp
  have hpFacts := fibre_unique_anchor ba.ind ha hp
  have hpNotB : p ∉ B := by
    rw [hBdef]
    intro h
    rcases mem_union.mp h with hS | hA
    · exact (mem_filter.mp (mem_filter.mp hp).1).2.2 ((G.mem_neighborFinset v p).mp hS)
    · exact hpFacts.1 (mem_of_mem_erase hA)
  have haNotB : a ∉ B := by
    rw [hBdef]
    intro h
    rcases mem_union.mp h with hS | hA
    · exact (mem_filter.mp (ba.sub ha)).2.2 ((G.mem_neighborFinset v a).mp hS)
    · exact notMem_erase _ _ hA
  have hpa : p ≠ a := by
    intro he
    exact hpFacts.1 (he ▸ ha)
  obtain ⟨z,hzB,hpz,haz⟩ := common_of_two_safe_extensions
    (G := G) (B := B) rt.safe hBcard hpNotB haNotB hpa hBsafeP hBsafeA hNotBare
  rw [hBdef] at hzB
  rcases mem_union.mp hzB with hzS | hzA
  · exact ⟨z,hzS,haz,hpz⟩
  · have hz' : z ∈ A.erase a := hzA
    exact False.elim ((hpFacts.2.2 z hz' (G.adj_comm z p |>.mpr hpz)))

theorem fibre_card_le_two (rt : Root G v) (ba : Basis G v A)
    {a : Fin 67} (ha : a ∈ A) : (fibre G v A a).card ≤ 2 := by
  classical
  have hS : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
  obtain ⟨hAR,hMax⟩ := basis_addable_max rt ba
  by_contra h
  have hthree : 3 ≤ (fibre G v A a).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hthree
  have hClique : G.IsClique (T : Set (Fin 67)) := by
    intro x hx y hy hxy
    exact fibre_pair_adj ba.ind hS hAR hMax ha (hTsub hx) (hTsub hy) hxy
  have hT : G.IsNClique 3 T := ⟨hClique,hTcard⟩
  have hFour : G.IsNClique 4 (insert a T) := hT.insert (a := a) (by
    intro x hx
    exact (fibre_unique_anchor ba.ind ha (hTsub hx)).2.1)
  exact rt.free _ hFour

theorem fibre_card_le_inner (rt : Root G v) (ba : Basis G v A)
    {a : Fin 67} (ha : a ∈ A) : (fibre G v A a).card ≤ inner G v a := by
  classical
  have hCard := fibre_card_le_two rt ba ha
  have hAnchor := rt.anchor_bounds ba ha
  by_cases hTwo : (fibre G v A a).card = 2
  · obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hTwo
    have hx : x ∈ fibre G v A a := by rw [hEq]; simp
    have hy : y ∈ fibre G v A a := by rw [hEq]; simp
    have hxyAdj := fibre_pair_adj ba.ind
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v)
      (by
        intro z hz
        have hs : Safe G (G.neighborFinset v) :=
          Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
        exact mem_filter.mpr ⟨ba.sub hz, addable_of_zero_eligible hs (ba.sub hz) (ba.zero z hz)⟩)
      (basis_addable_max rt ba).2
      ha hx hy hxy
    obtain ⟨B,hBdef,hBcard,hBsafe,hBsafeA,hBsafeX⟩ := fibre_base_extensions rt ba ha hx
    have hydata := fibre_base_extensions rt ba ha hy
    obtain ⟨B',hB'def,hB'card,hB'safe,hB'safeA,hB'safeY⟩ := hydata
    have hBeq : B' = B := by rw [hB'def,hBdef]
    rw [hBeq] at hB'safeY
    have hxNotB : x ∉ B := by
      rw [hBdef]
      intro hh
      rcases mem_union.mp hh with hs | hA
      · exact (mem_filter.mp (mem_filter.mp hx).1).2.2 ((G.mem_neighborFinset v x).mp hs)
      · exact (fibre_unique_anchor ba.ind ha hx).1 (mem_of_mem_erase hA)
    have hyNotB : y ∉ B := by
      rw [hBdef]
      intro hh
      rcases mem_union.mp hh with hs | hA
      · exact (mem_filter.mp (mem_filter.mp hy).1).2.2 ((G.mem_neighborFinset v y).mp hs)
      · exact (fibre_unique_anchor ba.ind ha hy).1 (mem_of_mem_erase hA)
    have haNotB : a ∉ B := by
      rw [hBdef]
      intro hh
      rcases mem_union.mp hh with hs | hA
      · exact (mem_filter.mp (ba.sub ha)).2.2 ((G.mem_neighborFinset v a).mp hs)
      · exact notMem_erase _ _ hA
    have hContacts := saturated_triangle_two_contacts rt.free rt.safe hBcard
      haNotB hxNotB hyNotB hBsafeA hBsafeX hB'safeY
      (fibre_unique_anchor ba.ind ha hx).2.1 (fibre_unique_anchor ba.ind ha hy).2.1 hxyAdj
    have hSub : (B.filter (G.Adj a)) ⊆ (G.neighborFinset v).filter (G.Adj a) := by
      intro z hz
      rw [hBdef] at hz
      rcases mem_union.mp (mem_filter.mp hz).1 with hzS | hzA
      · exact mem_filter.mpr ⟨hzS,(mem_filter.mp hz).2⟩
      · have hzA' : z ∈ A := mem_of_mem_erase hzA
        have hne : a ≠ z := (ne_of_mem_erase hzA).symm
        exact False.elim (ba.ind ha hzA' hne (mem_filter.mp hz).2)
    have hle : 2 ≤ inner G v a := le_trans hContacts (card_le_card hSub)
    simpa [hTwo] using hle
  · have hlt : (fibre G v A a).card ≤ 1 := by omega
    omega

#print axioms fibre_base_extensions
#print axioms fibre_card_le_two
#print axioms fibre_nonbare_has_common_S_neighbor
#print axioms fibre_card_le_inner

end Erdos151.Order67.G13.Swap
