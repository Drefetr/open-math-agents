import Order67Generalisation13DominatingRootLowerLuna
import Order67Generalisation13DefectAccounts
import Order67Generalisation13PoolCapacity
import Order67Generalisation13SaturatedPrivate
import Order67Generalisation13PoolLowerAssembly
import Mathlib.Tactic

/-! The addable-pool defect count for dominating neighbourhoods of size 8–12. -/
namespace Erdos151.Order67.G13

open Finset SimpleGraph
open scoped Classical

private theorem safe_of_independent_local {G : Graph} {A : Finset (Fin 67)}
    (hA : G.IsIndepSet (A : Set (Fin 67))) : Erdos151.Order67.Safe G A := by
  constructor
  · intro a ha b hb c hc hTri
    exact hA ha hb hTri.1.ne hTri.1
  · intro a ha b hb hAdj
    exact hA ha hb hAdj.1.ne hAdj.1

private theorem safe_union_no_cross_local {G : Graph} {A B : Finset (Fin 67)}
    (hA : Erdos151.Order67.Safe G A) (hB : Erdos151.Order67.Safe G B)
    (hBare : ∀ a ∈ A, ∀ b ∈ B, ¬ Bare G a b)
    (hAAB : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B,
      ¬ (G.Adj a a' ∧ G.Adj a b ∧ G.Adj a' b))
    (hBBA : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A,
      ¬ (G.Adj b b' ∧ G.Adj b a ∧ G.Adj b' a)) :
    Erdos151.Order67.Safe G (A ∪ B) := by
  constructor
  · intro a ha b hb c hc hTri
    rcases Finset.mem_union.mp ha with haA | haB <;>
      rcases Finset.mem_union.mp hb with hbA | hbB <;>
      rcases Finset.mem_union.mp hc with hcA | hcB
    · exact hA.1 a haA b hbA c hcA hTri
    · exact hAAB a haA b hbA c hcB hTri
    · exact hAAB a haA c hcA b hbB ⟨hTri.2.1, hTri.1, hTri.2.2.symm⟩
    · exact hBBA b hbB c hcB a haA ⟨hTri.2.2, hTri.1.symm, hTri.2.1.symm⟩
    · exact hAAB b hbA c hcA a haB ⟨hTri.2.2, hTri.1.symm, hTri.2.1.symm⟩
    · exact hBBA a haB c hcB b hbA ⟨hTri.2.1, hTri.1, hTri.2.2.symm⟩
    · exact hBBA a haB b hbB c hcA hTri
    · exact hB.1 a haB b hbB c hcB hTri
  · intro a ha b hb hAdj
    rcases Finset.mem_union.mp ha with haA | haB <;>
      rcases Finset.mem_union.mp hb with hbA | hbB
    · exact hA.2 a haA b hbA hAdj
    · exact hBare a haA b hbB hAdj
    · exact hBare b hbA a haB (bare_symm hAdj)
    · exact hB.2 a haB b hbB hAdj

private theorem safe_union_independent_addable
    {G : Graph} {S A : Finset (Fin 67)}
    (hS : Erdos151.Order67.Safe G S)
    (hA : G.IsIndepSet (A : Set (Fin 67)))
    (hAdd : ∀ a ∈ A, Erdos151.Order67.Safe G (insert a S)) :
    Erdos151.Order67.Safe G (S ∪ A) := by
  apply safe_union_no_cross_local hS (safe_of_independent_local hA)
  · intro s hs a ha hBare
    exact (hAdd a ha).2 a (Finset.mem_insert_self _ _) s
      (Finset.mem_insert_of_mem hs) (bare_symm hBare)
  · intro s hs t ht a ha hTri
    exact (hAdd a ha).1 s (Finset.mem_insert_of_mem hs) t
      (Finset.mem_insert_of_mem ht) a (Finset.mem_insert_self _ _) hTri
  · intro a ha b hb s hs hTri
    exact hA ha hb hTri.1.ne hTri.1

private theorem safe_add_vertex_over_independent
    {G : Graph} {S Q : Finset (Fin 67)} {x : Fin 67}
    (hBase : Erdos151.Order67.Safe G (S ∪ Q))
    (hP : Erdos151.Order67.Safe G (insert x S))
    (hQ : G.IsIndepSet (Q : Set (Fin 67)))
    (hMiss : ∀ q ∈ Q, ¬ G.Adj x q) :
    Erdos151.Order67.Safe G (insert x (S ∪ Q)) := by
  have hLeft : Erdos151.Order67.Safe G (insert x S) := hP
  have hRight : Erdos151.Order67.Safe G Q := safe_of_independent_local hQ
  have hUnion : Erdos151.Order67.Safe G ((insert x S) ∪ Q) := by
    apply safe_union_no_cross_local hLeft hRight
    · intro p hp q hq hBare
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hMiss q hq hBare.1
      · exact hBase.2 p (Finset.mem_union_left Q hpS) q (Finset.mem_union_right S hq) hBare
    · intro p hp p' hp' q hq hTri
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hMiss q hq hTri.2.1
      · rcases Finset.mem_insert.mp hp' with rfl | hp'S
        · exact hMiss q hq hTri.2.2
        · exact hBase.1 p (Finset.mem_union_left Q hpS) p'
            (Finset.mem_union_left Q hp'S) q (Finset.mem_union_right S hq) hTri
    · intro q hq q' hq' p hp hTri
      exact hQ hq hq' hTri.1.ne hTri.1
  have hSet : (insert x (S ∪ Q)) = (insert x S) ∪ Q := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_union]
    constructor <;> tauto
  rw [hSet]
  exact hUnion

private theorem zero_contacts_safe_add
    {G : Graph} {v x : Fin 67} (hS : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hx : x ∈ outside G v) (hCount : eligibleCount G v x = 0) :
    Erdos151.Order67.Safe G (insert x (G.neighborFinset v)) := by
  have hxProps : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  have hxN : x ∉ G.neighborFinset v := by
    intro h
    exact hxProps.2 ((G.mem_neighborFinset v x).mp h)
  have hNoBare : ∀ y ∈ G.neighborFinset v, ¬ Bare G x y := by
    intro y hy hBare
    have hyMem : y ∈ (G.neighborFinset v).filter (fun z => Eligible G v z x) :=
      Finset.mem_filter.mpr ⟨hy, bare_contact_eligible hBare⟩
    have : 1 ≤ eligibleCount G v x := by
      unfold eligibleCount
      exact Finset.card_pos.mpr ⟨y, hyMem⟩
    omega
  have hNoTri : ∀ y ∈ G.neighborFinset v, ∀ z ∈ G.neighborFinset v,
      ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := by
    intro y hy z hz hTri
    have hyz : y ≠ z := by
      intro heq
      subst z
      exact G.irrefl hTri.2.2
    have hTwo := triangle_forces_two_eligible hy hz hyz hTri
    omega
  exact safe_insert_compatible hS hxN hNoBare hNoTri

private theorem exists_max_independent_subset (G : Graph) (R : Finset (Fin 67)) :
    ∃ A ⊆ R, G.IsIndepSet (A : Set (Fin 67)) ∧
      ∀ J ⊆ R, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card := by
  classical
  let Q := R.powerset.filter (fun A : Finset (Fin 67) => G.IsIndepSet (A : Set (Fin 67)))
  have hQ : Q.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset R), ?_⟩⟩
    intro x hx y hy hxy
    exact False.elim (Finset.notMem_empty x hx)
  obtain ⟨A, hA, hMax⟩ := Finset.exists_max_image Q Finset.card hQ
  have hAS : A ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hInd : G.IsIndepSet (A : Set (Fin 67)) := (Finset.mem_filter.mp hA).2
  refine ⟨A, hAS, hInd, ?_⟩
  intro J hJR hJ
  exact hMax J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJR, hJ⟩)

private theorem indep_insert_misses {G : Graph} {I : Finset (Fin 67)} {x : Fin 67}
    (hI : G.IsIndepSet (I : Set (Fin 67)))
    (hMiss : ∀ y ∈ I, ¬ G.Adj x y) :
    G.IsIndepSet ((insert x I : Finset (Fin 67)) : Set (Fin 67)) := by
  intro a ha b hb hab hAdj
  rcases Finset.mem_insert.mp ha with rfl | haI <;>
    rcases Finset.mem_insert.mp hb with rfl | hbI
  · exact hab rfl
  · exact hMiss b hbI hAdj
  · exact hMiss a haI hAdj.symm
  · exact hI haI hbI hab hAdj

private noncomputable def privateFiber (G : Graph) (R A : Finset (Fin 67)) (a : Fin 67) :
    Finset (Fin 67) :=
  (R \ A).filter (fun x => G.Adj a x ∧ ((A.filter fun z => G.Adj z x).card = 1))

private theorem private_fiber_unique_anchor {G : Graph} {A R : Finset (Fin 67)}
    {a x : Fin 67} (ha : a ∈ A) (hx : x ∈ privateFiber G R A a) :
    x ∉ A ∧ G.Adj a x ∧ ∀ z ∈ A.erase a, ¬ G.Adj z x := by
  unfold privateFiber at hx
  obtain ⟨hxRA, hAdj, hCard⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxR, hxA⟩ := Finset.mem_sdiff.mp hxRA
  have hAfilter : a ∈ A.filter fun z => G.Adj z x := Finset.mem_filter.mpr ⟨ha, hAdj⟩
  have hUnique : ∀ z ∈ A.filter (fun z => G.Adj z x), z = a := by
    intro z hz
    by_contra hne
    have hNe : a ≠ z := by intro heq; exact hne heq.symm
    have hpairSub : ({a, z} : Finset (Fin 67)) ⊆ A.filter (fun z => G.Adj z x) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hAfilter
      · exact hz
    have hpair : ({a, z} : Finset (Fin 67)).card = 2 := by
      simp [hNe]
    have htwo : 2 ≤ (A.filter fun z => G.Adj z x).card :=
      hpair ▸ Finset.card_le_card hpairSub
    omega
  refine ⟨hxA, hAdj, ?_⟩
  intro z hz hzx
  have hzMem : z ∈ A.filter (fun z => G.Adj z x) := Finset.mem_filter.mpr ⟨(Finset.mem_of_mem_erase hz), hzx⟩
  have hza := hUnique z hzMem
  exact (Finset.ne_of_mem_erase hz) hza

private theorem private_fiber_pair_adj {G : Graph} {A R : Finset (Fin 67)}
    {a x y : Fin 67} (hA : G.IsIndepSet (A : Set (Fin 67)))
    (hAR : A ⊆ R)
    (hMax : ∀ J ⊆ R, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card)
    (ha : a ∈ A) (hx : x ∈ privateFiber G R A a) (hy : y ∈ privateFiber G R A a)
    (hxy : x ≠ y) : G.Adj x y := by
  have hxFacts := private_fiber_unique_anchor ha hx
  have hyFacts := private_fiber_unique_anchor ha hy
  by_contra hNo
  have hQ : G.IsIndepSet ((A.erase a : Finset (Fin 67)) : Set (Fin 67)) := by
    intro u hu w hw huw hAdj
    exact hA (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hw) huw hAdj
  have hxMiss : ∀ z ∈ A.erase a, ¬ G.Adj x z := by
    intro z hz hAdj
    exact hxFacts.2.2 z hz hAdj.symm
  have hyMiss : ∀ z ∈ A.erase a, ¬ G.Adj y z := by
    intro z hz hAdj
    exact hyFacts.2.2 z hz hAdj.symm
  have hZX : ∀ z ∈ insert y (A.erase a), ¬ G.Adj x z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzQ
    · exact hNo
    · exact hxMiss z hzQ
  have hInd : G.IsIndepSet ((insert x (insert y (A.erase a)) : Finset (Fin 67)) : Set (Fin 67)) := by
    apply indep_insert_misses
    · exact indep_insert_misses hQ hyMiss
    · exact hZX
  have hSub : insert x (insert y (A.erase a)) ⊆ R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
      · exact hAR (Finset.mem_of_mem_erase hz)
  have hxNotA : x ∉ A := hxFacts.1
  have hyNotA : y ∉ A := hyFacts.1
  have hxyCard : (insert x (insert y (A.erase a))).card = A.card + 1 := by
    have hyN : y ∉ A.erase a := fun hh => hyNotA (Finset.mem_of_mem_erase hh)
    have hxN : x ∉ insert y (A.erase a) := by
      intro hh
      rcases Finset.mem_insert.mp hh with hEq | hQ
      · exact hxy hEq
      · exact hxNotA (Finset.mem_of_mem_erase hQ)
    have hAc : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
    simp [hxN, hyN, ha]
    omega
  have hle := hMax _ hSub hInd
  omega

private theorem private_fiber_card_le_two {G : Graph} {A R : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hA : G.IsIndepSet (A : Set (Fin 67)))
    (hAR : A ⊆ R)
    (hMax : ∀ J ⊆ R, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card)
    {a : Fin 67} (ha : a ∈ A) : (privateFiber G R A a).card ≤ 2 := by
  by_contra h
  have hthree : 3 ≤ (privateFiber G R A a).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hthree
  have hClique : G.IsClique (T : Set (Fin 67)) := by
    intro x hx y hy hxy
    exact private_fiber_pair_adj hA hAR hMax ha (hTsub hx) (hTsub hy) hxy
  have hT : G.IsNClique 3 T := ⟨hClique, hTcard⟩
  have hFour : G.IsNClique 4 (insert a T) := hT.insert (a := a) (by
    intro x hx
    exact (private_fiber_unique_anchor ha (hTsub hx)).2.1)
  exact hG _ hFour

private theorem max_independent_dominates_pool {G : Graph} {A R : Finset (Fin 67)}
    (hAR : A ⊆ R) (hA : G.IsIndepSet (A : Set (Fin 67)))
    (hMax : ∀ J ⊆ R, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card) :
    ∀ x ∈ R \ A, ∃ a ∈ A, G.Adj a x := by
  intro x hx
  have hxR := (Finset.mem_sdiff.mp hx).1
  have hxA := (Finset.mem_sdiff.mp hx).2
  by_contra hNo
  have hMiss : ∀ a ∈ A, ¬ G.Adj x a := by
    intro a ha hAdj
    exact hNo ⟨a, ha, hAdj.symm⟩
  have hInd := indep_insert_misses hA hMiss
  have hSub : insert x A ⊆ R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxR
    · exact hAR hz
  have hCard : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxA
  have := hMax (insert x A) hSub hInd
  omega

private theorem private_fiber_le_local_contacts
    {G : Graph} {v : Fin 67} {A R : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hSafe : Erdos151.Order67.Safe G (G.neighborFinset v))
    (hRadd : ∀ x ∈ R, Erdos151.Order67.Safe G (insert x (G.neighborFinset v)))
    (hRout : R ⊆ outside G v)
    (hAout : A ⊆ outside G v) (hAR : A ⊆ R)
    (hInd : G.IsIndepSet (A : Set (Fin 67)))
    (hMax : ∀ J ⊆ R, G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ A.card)
    (hDom : ∀ a ∈ A, ∃ s ∈ G.neighborFinset v, G.Adj a s)
    (ha : a ∈ A) :
    (privateFiber G R A a).card ≤
      ((G.neighborFinset v).filter (G.Adj a)).card +
        (if A.card + (G.neighborFinset v).card = 13 then 0 else 1) := by
  classical
  let S := G.neighborFinset v
  have hSdisj : Disjoint S A := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxS hxA
    have hxOut := hAout hxA
    exact (Finset.mem_filter.mp hxOut).2.2 ((G.mem_neighborFinset v x).mp hxS)
  have hContact : 1 ≤ (S.filter (G.Adj a)).card := by
    obtain ⟨s, hs, hAdj⟩ := hDom a ha
    exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hAdj⟩⟩
  have hF := private_fiber_card_le_two hG hInd hAR hMax ha
  by_cases hSat : A.card + S.card = 13
  · by_cases hTwo : (privateFiber G R A a).card = 2
    · obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hTwo
      have hx' : x ∈ privateFiber G R A a := by rw [hEq]; simp
      have hy' : y ∈ privateFiber G R A a := by rw [hEq]; simp
      have hxf := private_fiber_unique_anchor ha hx'
      have hyf := private_fiber_unique_anchor ha hy'
      have hxyAdj := private_fiber_pair_adj hInd hAR hMax ha hx' hy' hxy
      let B := S ∪ A.erase a
      have hBsafe : Erdos151.Order67.Safe G B := by
        dsimp [B, S]
        exact safe_union_independent_addable hSafe (hInd.mono (Finset.erase_subset _ _))
          (fun z hz => hRadd z (hAR (Finset.mem_of_mem_erase hz)))
      have hBcard : B.card = 12 := by
        dsimp [B, S]
        rw [Finset.card_union_of_disjoint (hSdisj.mono_right (Finset.erase_subset _ _)),
          Finset.card_erase_of_mem ha]
        have hAc : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hBsafeA : Erdos151.Order67.Safe G (insert a B) := by
        have hFull := safe_union_independent_addable hSafe hInd (fun z hz => hRadd z (hAR hz))
        have hEqSets : insert a B = S ∪ A := by
          ext z
          simp only [B, S, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (hza | (hs | ⟨hne, hzA⟩))
            · subst z; exact Or.inr ha
            · exact Or.inl hs
            · exact Or.inr hzA
          · rintro (hs | hzA)
            · exact Or.inr (Or.inl hs)
            · by_cases hza : z = a
              · exact Or.inl hza
              · exact Or.inr (Or.inr ⟨hza, hzA⟩)
        simpa [hEqSets] using hFull
      have hBsafeX : Erdos151.Order67.Safe G (insert x B) := by
        change Erdos151.Order67.Safe G (insert x (S ∪ A.erase a))
        apply safe_add_vertex_over_independent hBsafe (hRadd x ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).1))
          (hInd.mono (Finset.erase_subset _ _))
        intro z hz hAdj
        exact hxf.2.2 z hz (G.adj_comm z x |>.mpr hAdj)
      have hBsafeY : Erdos151.Order67.Safe G (insert y B) := by
        change Erdos151.Order67.Safe G (insert y (S ∪ A.erase a))
        apply safe_add_vertex_over_independent hBsafe (hRadd y ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).1))
          (hInd.mono (Finset.erase_subset _ _))
        intro z hz hAdj
        exact hyf.2.2 z hz (G.adj_comm z y |>.mpr hAdj)
      have hxa : G.Adj a x := hxf.2.1
      have hya : G.Adj a y := hyf.2.1
      have hxR : x ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).1
      have hyR : y ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).1
      have hxNotS : x ∉ S := by
        intro hs
        exact (Finset.mem_filter.mp (hRout hxR)).2.2 ((G.mem_neighborFinset v x).mp hs)
      have hyNotS : y ∉ S := by
        intro hs
        exact (Finset.mem_filter.mp (hRout hyR)).2.2 ((G.mem_neighborFinset v y).mp hs)
      have haNotS : a ∉ S := by
        intro hs
        exact (Finset.mem_filter.mp (hAout ha)).2.2 ((G.mem_neighborFinset v a).mp hs)
      have hxNotB : x ∉ B := by
        intro hh
        rcases Finset.mem_union.mp hh with hs | he
        · exact hxNotS hs
        · exact hxf.1 (Finset.mem_of_mem_erase he)
      have hyNotB : y ∉ B := by
        intro hh
        rcases Finset.mem_union.mp hh with hs | he
        · exact hyNotS hs
        · exact hyf.1 (Finset.mem_of_mem_erase he)
      have haNotB : a ∉ B := by
        intro hh
        rcases Finset.mem_union.mp hh with hs | he
        · exact haNotS hs
        · exact (Finset.notMem_erase _ _) he
      have hTwoContacts := saturated_triangle_two_contacts (G := G) (B := B)
        (r := a) (u := x) (w := y) hG cap hBcard
        haNotB hxNotB hyNotB
        hBsafeA hBsafeX hBsafeY hxa hya hxyAdj
      have hSub : (B.filter (G.Adj a)) ⊆ (S.filter (G.Adj a)) := by
        intro z hz
        have hzB := (Finset.mem_filter.mp hz).1
        have hzAdj := (Finset.mem_filter.mp hz).2
        rcases Finset.mem_union.mp hzB with hzS | hzE
        · exact Finset.mem_filter.mpr ⟨hzS, hzAdj⟩
        · have hzA : z ∈ A := Finset.mem_of_mem_erase hzE
          have hNe : a ≠ z := (Finset.ne_of_mem_erase hzE).symm
          have hNot : ¬ G.Adj a z := hInd ha hzA hNe
          exact False.elim (hNot hzAdj)
      have hContactTwo := le_trans hTwoContacts (Finset.card_le_card hSub)
      have hSatDeg : A.card + G.degree v = 13 := by
        simpa [S, G.card_neighborFinset_eq_degree] using hSat
      have hIf : (if A.card + (G.neighborFinset v).card = 13 then 0 else 1) = 0 := by
        simp [hSatDeg, G.card_neighborFinset_eq_degree]
      rw [hIf]
      exact le_trans hTwo.le hContactTwo
    · have hlt : (privateFiber G R A a).card ≤ 1 := by omega
      have hSatDeg : A.card + G.degree v = 13 := by
        simpa [S, G.card_neighborFinset_eq_degree] using hSat
      have hIf : (if A.card + (G.neighborFinset v).card = 13 then 0 else 1) = 0 := by
        simp [hSatDeg, G.card_neighborFinset_eq_degree]
      rw [hIf]
      exact le_trans hlt hContact
  · have hNotSatDeg : A.card + G.degree v ≠ 13 := by
      intro heq
      apply hSat
      simpa [S, G.card_neighborFinset_eq_degree] using heq
    have hIf : (if A.card + (G.neighborFinset v).card = 13 then 0 else 1) = 1 := by
      simp [hNotSatDeg, G.card_neighborFinset_eq_degree]
    rw [hIf]
    calc
      (privateFiber G R A a).card ≤ 2 := hF
      _ ≤ ((G.neighborFinset v).filter (G.Adj a)).card + 1 := by
        have hContact' : 1 ≤ ((G.neighborFinset v).filter (G.Adj a)).card := by
          simpa [S] using hContact
        omega

theorem exists_max_addable_pool_private_bound (G : Graph) (v : Fin 67)
    (hG : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hRootDom : Dominates G v) :
    ∃ A : Finset (Fin 67), A ⊆ addableOutside G v ∧
      G.IsIndepSet (A : Set (Fin 67)) ∧
      (∀ x ∈ addableOutside G v \ A, ∃ a ∈ A, G.Adj a x) ∧
      (∑ a ∈ A, ((addableOutside G v \ A).filter (fun x =>
        G.Adj a x ∧ (A.filter (fun z => G.Adj z x)).card = 1)).card) ≤
        (∑ a ∈ A, ((G.neighborFinset v).filter (G.Adj a)).card) +
          (if A.card + (G.neighborFinset v).card = 13 then 0 else A.card) := by
  classical
  let R := addableOutside G v
  let S := G.neighborFinset v
  obtain ⟨A, hAR, hInd, hMax⟩ := exists_max_independent_subset G R
  have hRout : R ⊆ outside G v := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hAout : A ⊆ outside G v := hAR.trans hRout
  have hSafe : Erdos151.Order67.Safe G S :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v
  have hRadd : ∀ x ∈ R, Erdos151.Order67.Safe G (insert x S) := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hDom : ∀ a ∈ A, ∃ s ∈ S, G.Adj a s := by
    intro a ha
    obtain ⟨s, hvs, has⟩ := hRootDom a (hAout ha)
    exact ⟨s, (G.mem_neighborFinset v s).mpr hvs, has⟩
  have hPoolDom := max_independent_dominates_pool hAR hInd hMax
  have hPriv :
      (∑ a ∈ A, (privateFiber G R A a).card) ≤
        (∑ a ∈ A, (S.filter (G.Adj a)).card) +
          (if A.card + S.card = 13 then 0 else A.card) := by
    by_cases hSat : A.card + S.card = 13
    · have hEach : ∀ a ∈ A, (privateFiber G R A a).card ≤ (S.filter (G.Adj a)).card := by
        intro a ha
        have h := private_fiber_le_local_contacts hG cap hSafe hRadd hRout hAout
          hAR hInd hMax hDom ha
        have hSatCard : A.card + (G.neighborFinset v).card = 13 := by simpa [S] using hSat
        have hSatDeg : A.card + G.degree v = 13 := by
          simpa [G.card_neighborFinset_eq_degree] using hSatCard
        have hIfDeg : (if A.card + G.degree v = 13 then 0 else 1) = 0 := by
          simp [hSatDeg]
        have h' : (privateFiber G R A a).card ≤ (S.filter (G.Adj a)).card := by
          simpa [S, G.card_neighborFinset_eq_degree, hSatDeg] using h
        exact h'
      have hsum := Finset.sum_le_sum hEach
      have hSatDeg : A.card + G.degree v = 13 := by
        simpa [S, G.card_neighborFinset_eq_degree] using hSat
      simpa [S, hSatDeg] using hsum
    · have hEach : ∀ a ∈ A, (privateFiber G R A a).card ≤ (S.filter (G.Adj a)).card + 1 := by
        intro a ha
        have h := private_fiber_le_local_contacts hG cap hSafe hRadd hRout hAout
          hAR hInd hMax hDom ha
        have hNotSatCard : A.card + (G.neighborFinset v).card ≠ 13 := by
          intro heq
          apply hSat
          simpa [S] using heq
        have hNotSatDeg : A.card + G.degree v ≠ 13 := by
          intro heq
          apply hSat
          simpa [S, G.card_neighborFinset_eq_degree] using heq
        have hIfDeg : (if A.card + G.degree v = 13 then 0 else 1) = 1 := by
          simp [hNotSatDeg]
        have h' : (privateFiber G R A a).card ≤ (S.filter (G.Adj a)).card + 1 := by
          simpa [S, G.card_neighborFinset_eq_degree, hNotSatDeg] using h
        exact h'
      calc
        (∑ a ∈ A, (privateFiber G R A a).card) ≤
            ∑ a ∈ A, ((S.filter (G.Adj a)).card + 1) := Finset.sum_le_sum hEach
        _ = (∑ a ∈ A, (S.filter (G.Adj a)).card) + A.card := by simp [Finset.sum_add_distrib]
        _ = (∑ a ∈ A, (S.filter (G.Adj a)).card) + (if A.card + S.card = 13 then 0 else A.card) := by
          have hNotSatDeg : A.card + G.degree v ≠ 13 := by
            intro heq
            apply hSat
            simpa [S, G.card_neighborFinset_eq_degree] using heq
          simp [S, hNotSatDeg]
  refine ⟨A, ?_, hInd, hPoolDom, ?_⟩
  · simpa [R] using hAR
  · simpa [privateFiber, R, S] using hPriv

#print axioms exists_max_addable_pool_private_bound
end Erdos151.Order67.G13
