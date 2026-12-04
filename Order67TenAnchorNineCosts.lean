import Order67TenAnchorExtremeCosts
import Order67TenAnchorNineResidue

/-! A saturated private group cannot place four disjoint pairs in three triangles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_nine_saturated_cross_cost {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 9)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hFour : (privateGroup (G := G) I a).card = 4) :
    11 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  let B := G.induce (R : Set (Fin 67))
  change R.card = 9 at hR
  have hP : P.card = 4 := hFour
  obtain ⟨iso⟩ := ten_anchor_nine_residue_turan hNo14 hI hSize hR hEdges
  change Bᶜ ≃g turanGraph 9 3 at iso
  obtain ⟨hFiber, _, hSpend⟩ := ten_anchor_size_four_cross_ledger hG hNo14 hI hSize ha hFour
  change (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) at hFiber
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSpend
  change 11 ≤ crossContacts (G := G) I R a
  by_contra! hSmall
  have hUpper : (∑ p ∈ P, (fiber p).card) ≤ 8 := by
    simpa [hP] using sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hSum : (∑ p ∈ P, (fiber p).card) = ∑ _p ∈ P, (2 : Nat) := by
    rw [sum_const, smul_eq_mul, hP]
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun p hp => (hFiber p hp).2)).mp hSum
  have hFiberR (p : Fin 67) : fiber p ⊆ R := filter_subset _ _
  have hColor (p : Fin 67) (hp : p ∈ P) (x y : Fin 67) (hx : x ∈ fiber p) (hy : y ∈ fiber p) :
      (iso ⟨x, hFiberR p hx⟩).val % 3 = (iso ⟨y, hFiberR p hy⟩).val % 3 := by
    by_cases hxy : x = y
    · subst y
      rfl
    by_contra hDiff
    have hT : (turanGraph 9 3).Adj (iso ⟨x, hFiberR p hx⟩) (iso ⟨y, hFiberR p hy⟩) :=
      turanGraph_adj.mpr hDiff
    have hNeg := (B.compl_adj _ _).mp (iso.map_rel_iff.mp hT)
    exact hNeg.2 ((hFiber p hp).1 hx hy hxy)
  have hDis (p q : Fin 67) (hne : p ≠ q) : Disjoint (fiber p) (fiber q) :=
    Finset.disjoint_left.mpr fun _ hp hq => hne (singleton_inj.mp ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have hNonempty (p : P) : (fiber p.val).Nonempty := card_pos.mp (by rw [hEach p.val p.property]; decide)
  let pick (p : P) := (hNonempty p).choose
  have hPick (p : P) : pick p ∈ fiber p.val := (hNonempty p).choose_spec
  let color (p : P) : Fin 3 := Fin.ofNat 3 (iso ⟨pick p, hFiberR p.val (hPick p)⟩).val
  have hClass (i : Fin 3) : Fintype.card {v : Fin 9 // v.val % 3 = i.val} = 3 := by
    revert i
    decide +kernel
  have hInj : Function.Injective color := by
    intro p q hEq
    by_contra hne
    have hval : p.val ≠ q.val := fun h => hne (Subtype.ext h)
    let U := fiber p.val ∪ fiber q.val
    have hU : U.card = 4 := by
      change (fiber p.val ∪ fiber q.val).card = 4
      rw [card_union_of_disjoint (hDis p.val q.val hval), hEach p.val p.property, hEach q.val q.property]
    have hUR : U ⊆ R := union_subset (hFiberR _) (hFiberR _)
    have hSame (u : U) : (iso ⟨u.val, hUR u.property⟩).val % 3 = (color p).val := by
      rcases mem_union.mp u.property with hu | hu
      · exact hColor p.val p.property u.val (pick p) hu (hPick p)
      · rw [hEq]
        exact hColor q.val q.property u.val (pick q) hu (hPick q)
    let toClass (u : U) : {v : Fin 9 // v.val % 3 = (color p).val} := ⟨iso ⟨u.val, hUR u.property⟩, hSame u⟩
    have hInjective : Function.Injective toClass := by
      intro u v he
      apply Subtype.ext
      have hUV : (⟨u.val, hUR u.property⟩ : (R : Set (Fin 67))) = ⟨v.val, hUR v.property⟩ :=
        iso.injective (congrArg Subtype.val he)
      exact congrArg (fun z : (R : Set (Fin 67)) => z.val) hUV
    have hc := Fintype.card_le_of_injective _ hInjective
    rw [Fintype.card_coe, hU, hClass] at hc
    omega
  have hc := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_coe, hP, Fintype.card_fin] at hc
  omega

end Erdos151.Order67
