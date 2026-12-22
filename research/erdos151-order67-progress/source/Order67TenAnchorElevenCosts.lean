import Order67TenAnchorElevenGeometry

/-! Nonbare residues raise the cross cost of an ordinary unique contact. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem ten_anchor_eleven_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 11)
    (hNoBare : ∀ v ∈ residue (G := G) I, ∀ w ∈ residue (G := G) I, ¬ Bare G v w)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    ((privateGroup (G := G) I a).card = 2 → 7 ≤ crossContacts (G := G) I (residue (G := G) I) a) ∧
    ((privateGroup (G := G) I a).card = 3 → 10 ≤ crossContacts (G := G) I (residue (G := G) I) a) := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hB : B.card = 0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr (fun y hy => hNoBare x (mem_filter.mp hx).1 y
      (mem_tenAnchorUntouched.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2)
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 11 at hR
  obtain ⟨hCard, _, hWS⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hCard
  constructor
  · intro hP
    change P.card = 2 at hP
    have hc : W.card ≤ 3 := card_le_three_of_independent_one hG (fun U hu hU => by
      have h := hWS U hu hU
      change P.card + U.card ≤ 3 at h
      omega)
    change 7 ≤ crossContacts (G := G) I R a
    omega
  · intro hP
    change P.card = 3 at hP
    have hc : W.card = 0 := by
      by_contra! hNonempty
      obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
      have hInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
        intro u hu v hv hne
        simp only [mem_coe, mem_singleton] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      have h := hWS {y} (singleton_subset_iff.mpr hy) hInd
      change P.card + ({y} : Finset (Fin 67)).card ≤ 3 at h
      simp [hP] at h
    change 10 ≤ crossContacts (G := G) I R a
    omega

end Erdos151.Order67
