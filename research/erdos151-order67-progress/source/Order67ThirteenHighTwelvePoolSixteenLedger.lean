import Order67BarePacking
import Order67Reduction

/-! Private fibres of a maximum independent set bound the order of a pool with a small safe number. -/
namespace Erdos151.Order67.Reservoir
open Finset SimpleGraph
open scoped Classical

section
variable {n : Nat} {G : SimpleGraph (Fin n)}
local notation "Pts" => Finset (Fin n)

private theorem noTriangleAt (hG : G.CliqueFree 4) {x a b c : Fin n}
    (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have h1 : G.IsNClique 1 ({c} : Pts) := by
    refine ⟨?_,card_singleton _⟩
    intro u hu v hv hne
    have hu' : u = c := mem_singleton.mp hu
    have hv' : v = c := mem_singleton.mp hv
    exact False.elim (hne (hu'.trans hv'.symm))
  have h2 : G.IsNClique 2 ({b,c} : Pts) :=
    h1.insert (a := b) (by intro y hy; rw [mem_singleton.mp hy]; exact hbc)
  have h3 : G.IsNClique 3 ({a,b,c} : Pts) :=
    h2.insert (a := a) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hab
      · rw [mem_singleton.mp hy]
        exact hac)
  apply hG _ (h3.insert (a := x) ?_)
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact ha
  rcases mem_insert.mp hy with rfl | hy
  · exact hb
  rw [mem_singleton.mp hy]
  exact hc

private theorem neighbourSafe (hG : G.CliqueFree 4) (R : Pts) (x : Fin n) :
    Safe G (R.filter (fun y => G.Adj y x)) := by
  constructor
  · intro a ha b hb c hc h
    exact noTriangleAt hG (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm
      (mem_filter.mp hc).2.symm h.1 h.2.1 h.2.2
  · intro a ha b hb h
    exact h.2 ⟨x,(mem_filter.mp ha).2.symm,(mem_filter.mp hb).2.symm⟩

private theorem pairSafe {I J : Pts} (hI : G.IsIndepSet I) (hJ : G.IsIndepSet J)
    (hB : ∀ y ∈ J, ∀ x ∈ I, ¬ Bare G y x) : Safe G (I ∪ J) := by
  constructor
  · intro a ha b hb c hc h
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb <;>
      rcases mem_union.mp hc with hc|hc
    · exact hI ha hb h.1.ne h.1
    · exact hI ha hb h.1.ne h.1
    · exact hI ha hc h.2.1.ne h.2.1
    · exact hJ hb hc h.2.2.ne h.2.2
    · exact hI hb hc h.2.2.ne h.2.2
    · exact hJ ha hc h.2.1.ne h.2.1
    · exact hJ ha hb h.1.ne h.1
    · exact hJ ha hb h.1.ne h.1
  · intro a ha b hb h
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hI ha hb h.1.ne h.1
    · exact hB b hb a ha ⟨h.1.symm,fun ⟨w,hwb,hwa⟩ => h.2 ⟨w,hwa,hwb⟩⟩
    · exact hB a ha b hb h
    · exact hJ ha hb h.1.ne h.1

private theorem addIndep {A B : Pts} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (h : ∀ y ∈ B, ∀ x ∈ A, ¬ G.Adj y x) : G.IsIndepSet (↑(A ∪ B : Pts) : Set (Fin n)) := by
  intro x hx y hy hxy hE
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hA hx hy hxy hE
  · exact h y hy x hx hE.symm
  · exact h x hx y hy hE
  · exact hB hx hy hxy hE

private theorem pairIndep {x y : Fin n} (h : ¬ G.Adj x y) :
    G.IsIndepSet (↑({x,y} : Pts) : Set (Fin n)) := by
  intro a ha b hb _ e
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact e.ne rfl
  · exact h e
  · exact h e.symm
  · exact e.ne rfl

private theorem countSwap (I R : Pts) :
    (∑ y ∈ R, (I.filter (G.Adj y)).card) =
      ∑ x ∈ I, (R.filter fun y => G.Adj y x).card := by
  have e (y : Fin n) : (I.filter (G.Adj y)).card =
      ∑ x ∈ I, if G.Adj y x then 1 else (0 : ℕ) := by simp [sum_boole]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [sum_boole]

/-! A sixteen-point pool has no vertex with four independent neighbours. -/
theorem pool_sixteen_no_four_independent_neighbors
    (hG : G.CliqueFree 4) {D I : Pts}
    (hA : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hS : ∀ T ⊆ D, Safe G T → T.card ≤ 5)
    (hD16 : D.card = 16) (hID : I ⊆ D) (hI : G.IsIndepSet I) (hI4 : I.card = 4) :
    (∀ v ∈ D \ I, (I.filter (G.Adj v)).card ≤ 3) ∧
    (∀ x ∈ I, 4 ≤ (D.filter fun y => G.Adj y x).card) := by
  let a : Nat := 4
  have hMax (J : Pts) (hj : J ⊆ D) (hJ : G.IsIndepSet J) : J.card ≤ I.card := by
    have hh := hA J hj hJ
    omega
  let R := D \ I
  have hR : R ⊆ D := sdiff_subset
  have hSize : R.card = D.card - I.card := card_sdiff_of_subset hID
  have hSize' := card_le_card hID
  let c := fun y : Fin n => (I.filter (G.Adj y)).card
  let P := R.filter (fun y => c y = 1)
  have hDom (y : Fin n) (hy : y ∈ R) : 1 ≤ c y := by
    by_contra! hz
    have hNot (v : Fin n) (hv : v ∈ I) (e : G.Adj y v) : False := by
      have hPos : 0 < c y := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
      omega
    have hi1 : G.IsIndepSet (↑({y} : Pts) : Set (Fin n)) := by
      intro a ha b hb hne
      have ha' : a = y := mem_singleton.mp ha
      have hb' : b = y := mem_singleton.mp hb
      exact False.elim (hne (ha'.trans hb'.symm))
    have h := hMax (I ∪ {y}) (union_subset hID (singleton_subset_iff.mpr (hR hy)))
      (addIndep hI hi1 (by intro u hu; rw [mem_singleton.mp hu]; exact hNot))
    rw [union_comm,singleton_union,card_insert_of_notMem (mem_sdiff.mp hy).2] at h
    omega
  have hTotal : (∑ y ∈ R, c y) ≤ I.card*(a+1) := by
    change (∑ y ∈ R, (I.filter (G.Adj y)).card) ≤ _
    rw [countSwap]
    calc
      _ ≤ ∑ _x ∈ I, (a+1) :=
        sum_le_sum fun x _ => hS _ (Subset.trans (filter_subset _ _) hR) (neighbourSafe hG R x)
      _ = _ := by simp
  have hLower : 2*R.card ≤ (∑ y ∈ R, c y) + P.card := by
    have h : (∑ _z ∈ R, (2 : ℕ)) ≤ ∑ y ∈ R, (c y + if c y = 1 then 1 else 0) := by
      apply sum_le_sum
      intro y hy
      have := hDom y hy
      split <;> omega
    rw [sum_add_distrib,sum_boole,sum_const,smul_eq_mul,Nat.mul_comm] at h
    simpa [P] using h
  let F := fun x : Fin n => P.filter fun y => G.Adj y x
  have hPart (Q : Pts) (hQ : Q ⊆ P) :
      (∑ x ∈ I, (Q.filter fun y => G.Adj y x).card) = Q.card := by
    rw [← countSwap]
    calc
      _ = ∑ _y ∈ Q, (1 : ℕ) := sum_congr rfl fun y hy => (mem_filter.mp (hQ hy)).2
      _ = _ := by simp
  have hPsum : (∑ x ∈ I, (F x).card) = P.card := hPart P (Subset.refl _)
  have hOther {x y : Fin n} (hx : x ∈ I) (hy : y ∈ F x)
      {w : Fin n} (hw : w ∈ I) (he : G.Adj y w) : w = x := by
    obtain ⟨hyP,hyx⟩ := mem_filter.mp hy
    have hz : (I.filter (G.Adj y)).card = 1 := (mem_filter.mp hyP).2
    obtain ⟨z,hz⟩ := card_eq_one.mp hz
    have hw' : w ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨hw,he⟩
    have hx' : x ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨hx,hyx⟩
    rw [hz,mem_singleton] at hw' hx'
    exact hw'.trans hx'.symm
  have hFsub {x : Fin n} : F x ⊆ R := Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hClique (x : Fin n) (hx : x ∈ I) (y : Fin n) (hy : y ∈ F x)
      (z : Fin n) (hz : z ∈ F x) (hne : y ≠ z) : G.Adj y z := by
    by_contra hn
    have hMiss (u : Fin n) (hu : u ∈ ({y,z} : Pts)) (v : Fin n)
        (hv : v ∈ I.erase x) (he : G.Adj u v) : False := by
      have huF : u ∈ F x := by
        rcases mem_insert.mp hu with rfl | h
        · exact hy
        · rw [mem_singleton.mp h]
          exact hz
      exact (mem_erase.mp hv).1 (hOther hx huF (mem_erase.mp hv).2 he)
    have hSub : ({y,z} : Pts) ⊆ R :=
      insert_subset (hFsub hy) (singleton_subset_iff.mpr (hFsub hz))
    have h := hMax (I.erase x ∪ {y,z})
      (union_subset (Subset.trans (erase_subset _ _) hID) (Subset.trans hSub hR))
      (addIndep (hI.mono (coe_subset.mpr (erase_subset _ _))) (pairIndep hn) hMiss)
    have hDis : Disjoint (I.erase x) ({y,z} : Pts) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hSub hb)).2 (mem_erase.mp ha).2
    rw [card_union_of_disjoint hDis,card_erase_of_mem hx,card_pair hne] at h
    omega
  have hFcap (x : Fin n) (hx : x ∈ I) : (F x).card ≤ 2 := by
    by_contra! hc
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
    have hTri : G.IsNClique 3 T := ⟨fun u hu v hv hn => hClique x hx u (hT hu) v (hT hv) hn,ht⟩
    exact hG _ (hTri.insert (a := x) fun u hu => (mem_filter.mp (hT hu)).2.symm)
  let Y := P.filter fun y => ∀ x ∈ I, ¬ Bare G y x
  have hYp : Y ⊆ P := filter_subset _ _
  have hYr : Y ⊆ R := Subset.trans hYp (filter_subset _ _)
  have hYcl (y : Fin n) (hy : y ∈ Y) (z : Fin n) (hz : z ∈ Y)
      (hne : y ≠ z) : G.Adj y z := by
    by_contra hn
    have hSub : ({y,z} : Pts) ⊆ Y := insert_subset hy (singleton_subset_iff.mpr hz)
    have hSafe : Safe G (I ∪ {y,z}) := pairSafe hI (pairIndep hn)
      (fun _ hu => (mem_filter.mp (hSub hu)).2)
    have h := hS _ (union_subset hID (Subset.trans hSub (Subset.trans hYr hR))) hSafe
    have hDis : Disjoint I ({y,z} : Pts) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hYr (hSub hb))).2 ha
    rw [card_union_of_disjoint hDis,card_pair hne] at h
    omega
  have hY3 : Y.card ≤ 3 := by
    by_contra! hc
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
    exact hG T ⟨fun u hu v hv hn => hYcl u (hT hu) v (hT hv) hn,ht⟩
  have hDouble (x : Fin n) (hx : x ∈ I) :
      2*(F x).card ≤ 2 + (Y.filter fun y => G.Adj y x).card := by
    have hcap := hFcap x hx
    by_cases hsmall : (F x).card ≤ 1
    · omega
    have hSub : F x ⊆ Y.filter fun y => G.Adj y x := by
      intro y hy
      obtain ⟨z,hz,hne⟩ := exists_mem_ne (show 1 < (F x).card by omega) y
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩,(mem_filter.mp hy).2⟩
      intro u hu hB
      have he := hOther hx hy hu hB.1
      subst u
      exact hB.2 ⟨z,hClique x hx z hz y hy hne,(mem_filter.mp hz).2⟩
    have hh := card_le_card hSub
    omega
  have hD := sum_le_sum hDouble
  rw [← mul_sum,hPsum,sum_add_distrib,sum_const,smul_eq_mul,hPart Y hYp] at hD
  have hP5 : P.card ≤ 5 := by omega
  have hR12 : R.card = 12 := by omega
  have hSum19 : 19 ≤ ∑ y ∈ R, c y := by omega
  have hAnchor (x : Fin n) (hx : x ∈ I) : 4 ≤ (D.filter fun y => G.Adj y x).card := by
    have hEach (z : Fin n) : (R.filter fun y => G.Adj y z).card ≤ 5 :=
      hS _ (Subset.trans (filter_subset _ _) hR) (neighbourSafe hG R z)
    have hSum : 19 ≤ ∑ z ∈ I, (R.filter fun y => G.Adj y z).card := by
      change 19 ≤ ∑ y ∈ R, (I.filter (G.Adj y)).card at hSum19
      rw [countSwap] at hSum19
      exact hSum19
    have hRest : (∑ z ∈ I.erase x, (R.filter fun y => G.Adj y z).card) ≤
        (I.erase x).card * 5 := by
      have hh := sum_le_sum (s := I.erase x) (fun z _ => hEach z)
      simpa [sum_const,smul_eq_mul] using hh
    have hSplit := sum_erase_add I (fun z => (R.filter fun y => G.Adj y z).card) hx
    have hErase : (I.erase x).card = 3 := by rw [card_erase_of_mem hx,hI4]
    have hRlarge : 4 ≤ (R.filter fun y => G.Adj y x).card := by omega
    exact hRlarge.trans (card_le_card (filter_subset_filter _ hR))
  refine ⟨?_,hAnchor⟩
  intro v hv
  by_contra! hv4
  change c v ≥ 4 at hv4
  have hRest : 2 * (R.erase v).card ≤
      ∑ y ∈ R.erase v, (c y + if c y = 1 then 1 else 0) := by
    have hh : (∑ _y ∈ R.erase v, (2 : Nat)) ≤
        ∑ y ∈ R.erase v, (c y + if c y = 1 then 1 else 0) := by
      apply sum_le_sum
      intro y hy
      have hd := hDom y (mem_of_mem_erase hy)
      split <;> omega
    simpa [sum_const,smul_eq_mul,Nat.mul_comm] using hh
  have hSum : (∑ y ∈ R, (c y + if c y = 1 then 1 else 0)) =
      (∑ y ∈ R, c y) + P.card := by
    rw [sum_add_distrib,sum_boole]
    rfl
  have hSplit := sum_erase_add R (fun y => c y + if c y = 1 then 1 else 0) hv
  rw [hSum] at hSplit
  have hErase : (R.erase v).card = 11 := by rw [card_erase_of_mem hv,hR12]
  have hV : 4 ≤ c v + (if c v = 1 then 1 else 0) := by omega
  change (∑ y ∈ R, c y) ≤ I.card * (a+1) at hTotal
  omega

#print axioms pool_sixteen_no_four_independent_neighbors
end
end Erdos151.Order67.Reservoir
