import Order67ElevenAnchorJointCredit
import Mathlib.Algebra.BigOperators.Fin

/-! The physical eleven-anchor graph supplies the scanner's numeric budgets. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

noncomputable def elevenAnchorPrivateSize (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67))
    (a : Fin 67) : Fin 4 :=
  ⟨min (privateGroup (G := G) I a).card 3, (min_le_right _ _).trans_lt (by decide)⟩

theorem eleven_anchor_private_size_eq {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    {a : Fin 67} (ha : a ∈ I) :
    (elevenAnchorPrivateSize G I a).val = (privateGroup (G := G) I a).card := by
  exact min_eq_left (eleven_anchor_private_size_le_three hNo14 hI hSize ha)

def elevenAnchorGroupCount {ι : Type*} (I : Finset ι) (p : ι → Fin 4) (j : Fin 4) : Nat :=
  (I.filter fun a => p a = j).card

theorem eleven_anchor_sum_private_weights {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (weight : Nat → Nat) :
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      weight 0 * c 0 + weight 1 * c 1 + weight 2 * c 2 + weight 3 * c 3 := by
  have hSum : (∑ a ∈ I, weight (privateGroup (G := G) I a).card) =
      ∑ a ∈ I, weight (elevenAnchorPrivateSize G I a).val := by
    apply sum_congr rfl
    intro a ha
    rw [eleven_anchor_private_size_eq hNo14 hI hSize ha]
  rw [hSum, ← sum_fiberwise' I (elevenAnchorPrivateSize G I) (fun j => weight j.val)]
  simp [elevenAnchorGroupCount, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

open Classical in
/-- The effective-count identity and the combined cross/unique budget used by
the eleven-anchor profile enumerator. -/
theorem eleven_anchor_actual_numeric_budgets {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let priv := c 1 + 2 * c 2 + 3 * c 3
    z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
      (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
      2 * e + (z - 3) * c 2 + max z (2 * z - 6) * c 3 + z ≤
        12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2 := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let z := R.card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let priv := c 1 + 2 * c 2 + 3 * c 3
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := fun a => crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
    2 * e + (z - 3) * c 2 + max z (2 * z - 6) * c 3 + z ≤
      12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2
  have hz : z ≤ 8 := eleven_anchor_residue_size_le_eight hG hNo14 hI hSize
  have hCount := eleven_anchor_sum_private_weights hNo14 hI hSize (fun _ => 1)
  change (∑ _a ∈ I, (1 : Nat)) = _ at hCount
  simp [hSize] at hCount
  change 11 = c 0 + c 1 + c 2 + c 3 at hCount
  have hPrivate := eleven_anchor_sum_private_weights hNo14 hI hSize id
  change (∑ a ∈ I, (privateGroup (G := G) I a).card) = _ at hPrivate
  simp only [id_eq, zero_mul, one_mul, zero_add] at hPrivate
  change (∑ a ∈ I, (privateGroup (G := G) I a).card) = priv at hPrivate
  have hIdentity := eleven_anchor_effective_profile_identity (G := G) hSize
  rw [hPrivate] at hIdentity
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) at hIdentity
  have hPrivateBound : priv ≤ 56 - z := by
    have hOut : (univ \ I).card = 56 := by simp [card_sdiff, hSize]
    have hRSub : R ⊆ univ \ I := filter_subset _ _
    have hOneSub : ((univ \ I).filter fun x => bareContacts G I x = 1) ⊆ (univ \ I) \ R := by
      intro x hx
      apply mem_sdiff.mpr
      refine ⟨(mem_filter.mp hx).1, ?_⟩
      intro hxR
      have hz' : bareContacts G I x = 0 := by
        rw [← card_bareSupport, (mem_residue.mp hxR).2, card_empty]
      have hxOne := (mem_filter.mp hx).2
      omega
    have h := card_le_card hOneSub
    rw [card_sdiff_of_subset hRSub, hOut, ← privateGroup_card_sum, hPrivate] at h
    exact h
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  change z ≤ ord ∧ 2 * z ≤ ord + ∑ a ∈ I, q a ∧
    2 * e + ord + ∑ a ∈ I, cross a ≤ 13 * z at hPhys
  have hJoint := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_joint_credit hG hNo14 hI hLocal hSize ha)
  change (∑ a ∈ I, (elevenAnchorCrossBase z (privateGroup (G := G) I a).card + q a)) ≤
    ∑ a ∈ I, (cross a + elevenAnchorUniqueCredit z (privateGroup (G := G) I a).card) at hJoint
  simp only [sum_add_distrib] at hJoint
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorCrossBase z),
    eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorUniqueCredit z)] at hJoint
  change _ ≤ (∑ a ∈ I, cross a) + _ at hJoint
  norm_num only [elevenAnchorCrossBase, elevenAnchorUniqueCredit] at hJoint
  simp only [if_true, if_false, zero_mul, zero_add, add_zero] at hJoint
  change (z - 3) * c 2 + max z (2 * z - 6) * c 3 + (∑ a ∈ I, q a) ≤
    (∑ a ∈ I, cross a) + (2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2) at hJoint
  exact ⟨hz, hCount.symm, hPrivateBound, hIdentity, by omega⟩

end Erdos151.Order67
