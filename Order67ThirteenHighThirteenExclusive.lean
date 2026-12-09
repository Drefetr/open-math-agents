import Order67PrivateGroups
import Order67ThirteenHighThirteenPQ

/-!
# Exclusive lows of a high family at independence thirteen

Let `I` be an independent thirteen-set in a graph with no safe fourteen-set, and
let `X` be a family of highs.  A low is *exclusive* to `X` when it is a low whose
unique bare high neighbour lies in `X`.  Writing `t = |I ∩ H|` for the high width
and `F` for the number of exclusive lows, the covering argument gives

  `F - |X ∩ I| ≤ 5 * (13 - t)`.

The proof counts the bare contacts from the low anchors `I \ H` to the exclusive
lows.  All but at most `|X ∩ I|` exclusive lows meet a low anchor, by the
bare-private fiber bound; and the contact budget of the anchors is `5 * |I \ H|`,
reduced by one for each exclusive low that is itself a selected anchor.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes)
open Erdos151.Order67.ManyHigh (bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H X I : Finset (Fin 67)}

private theorem bare_symm_exclusive {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- The lows whose unique bare high neighbour lies in `X`. -/
noncomputable def exclusiveLowSet (G : SimpleGraph (Fin 67)) (H X : Finset (Fin 67)) :
    Finset (Fin 67) :=
  (lows H).filter fun x => ∃ u ∈ X, Bare G u x ∧ ∀ v ∈ H, Bare G v x → v = u

open Classical in
theorem mem_exclusiveLowSet {x : Fin 67} :
    x ∈ exclusiveLowSet G H X ↔
      x ∉ H ∧ ∃ u ∈ X, Bare G u x ∧ ∀ v ∈ H, Bare G v x → v = u := by
  simp [exclusiveLowSet, lows]

open Classical in
theorem exclusiveLowSet_subset_lows : exclusiveLowSet G H X ⊆ lows H :=
  filter_subset _ _

open Classical in
/-- The exclusive lows of `X` have at most
`5 * (13 - |I ∩ H|) + |X ∩ I|` members. -/
theorem exclusive_low_card_le
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hXH : X ⊆ H)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (exclusiveLowSet G H X).card ≤ 5 * (13 - (I ∩ H).card) + (X ∩ I).card := by
  classical
  let E := exclusiveLowSet G H X
  let L := I \ H
  let E' := E ∩ I
  let E'' := E \ I
  let U := E''.filter fun u => ∀ a ∈ L, ¬ Bare G a u
  have hEsub : E ⊆ lows H := exclusiveLowSet_subset_lows
  have hLcard : L.card = 13 - (I ∩ H).card := by
    have h := card_sdiff_add_card_inter I H
    change L.card + (I ∩ H).card = I.card at h
    omega
  have hE'L : E' ⊆ L := by
    intro a ha
    obtain ⟨haE, haI⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨haI, (mem_sdiff.mp (hEsub haE)).2⟩
  have hE'leL : E'.card ≤ L.card := card_le_card hE'L
  have hE'_excl (a : Fin 67) (ha : a ∈ E') : bareContacts G H a = 1 := by
    have haE : a ∈ E := (mem_inter.mp ha).1
    obtain ⟨_, u, huX, hua, huniq⟩ := mem_exclusiveLowSet.mp haE
    have huH : u ∈ H := hXH huX
    have hFilter : H.filter (Bare G a) = {u} := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvH, hva⟩ := mem_filter.mp hv
        exact mem_singleton.mpr (huniq v hvH (bare_symm_exclusive hva))
      · intro hv
        rw [mem_singleton] at hv
        subst hv
        exact mem_filter.mpr ⟨huH, bare_symm_exclusive hua⟩
    change (H.filter (Bare G a)).card = 1
    rw [hFilter]
    simp
  have hSpoke (a : Fin 67) (haL : a ∈ L) :
      spokes G H a + (if a ∈ E' then 1 else 0) ≤ 5 := by
    have haH : a ∉ H := (mem_sdiff.mp haL).2
    have hDeg : bareDegree G a ≤ 5 := hLow a haH
    have hCut := (bare_row_cut (G := G) (H := H) a).1
    have hCut2 := (bare_row_cut (G := G) (H := H) a).2
    have hSplit : spokes G H a + bareContacts G H a = bareDegree G a :=
      (Nat.add_comm _ _).trans (hCut2 ▸ hCut)
    by_cases haE' : a ∈ E'
    · rw [if_pos haE']
      have hbc : bareContacts G H a = 1 := hE'_excl a haE'
      omega
    · rw [if_neg haE']
      omega
  have hSpokeSum : (∑ a ∈ L, spokes G H a) + E'.card ≤ 5 * L.card := by
    have hSum := sum_le_sum (s := L) hSpoke
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
    have hIndicator : (∑ a ∈ L, (if a ∈ E' then 1 else 0)) = E'.card := by
      rw [← sum_filter]
      have hFE : L.filter (fun a => a ∈ E') = E' := by
        ext a
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hE'L h, h⟩⟩
      rw [hFE]
      simp
    rw [hIndicator] at hSum
    omega
  have hex (u : Fin 67) (hu : u ∈ U) : ∃ a ∈ X ∩ I, Bare G a u := by
    have huE'' : u ∈ E'' := (mem_filter.mp hu).1
    have huE : u ∈ E := (mem_sdiff.mp huE'').1
    have huI : u ∉ I := (mem_sdiff.mp huE'').2
    obtain ⟨a, haI, hbare⟩ := bare_contact_of_independent_thirteen hNo14 hI hI13 huI
    obtain ⟨_, uh, huX, hbar, huniq⟩ := mem_exclusiveLowSet.mp huE
    have haNotL : a ∉ L := fun haL => (mem_filter.mp hu).2 a haL hbare
    have haH : a ∈ H := by
      by_contra haH
      exact haNotL (mem_sdiff.mpr ⟨haI, haH⟩)
    have haX : a ∈ X := (huniq a haH hbare) ▸ huX
    exact ⟨a, mem_inter.mpr ⟨haX, haI⟩, hbare⟩
  have hUbound : U.card ≤ (X ∩ I).card := by
    choose f hf using hex
    let g : Fin 67 → Fin 67 := fun u => if hu : u ∈ U then f u hu else u
    have hgu_eq (u : Fin 67) (hu : u ∈ U) : g u = f u hu := by
      change (if hu : u ∈ U then f u hu else u) = f u hu
      exact dif_pos hu
    have hTarget : ∀ u ∈ U, g u ∈ X ∩ I := by
      intro u hu
      rw [hgu_eq u hu]
      exact (hf u hu).1
    have hgw_eq (w : Fin 67) (hw : w ∈ U) : g w = f w hw := by
      change (if hw : w ∈ U then f w hw else w) = f w hw
      exact dif_pos hw
    have hInj : Set.InjOn g U := by
      intro u hu w hw heq
      have hgu : g u = f u hu := hgu_eq u hu
      have hgw : g w = f w hw := hgw_eq w hw
      have hEq' : f u hu = f w hw := by rw [← hgu, ← hgw]; exact heq
      have hguB : Bare G (f u hu) u := (hf u hu).2
      have hgwB : Bare G (f u hu) w := by rw [hEq']; exact (hf w hw).2
      have haX : f u hu ∈ X ∩ I := (hf u hu).1
      have haI : f u hu ∈ I := (mem_inter.mp haX).2
      have haH : f u hu ∈ H := hXH (mem_inter.mp haX).1
      let Pa := U.filter fun x => Bare G (f u hu) x
      have huPa : u ∈ Pa := mem_filter.mpr ⟨hu, hguB⟩
      have hwPa : w ∈ Pa := mem_filter.mpr ⟨hw, hgwB⟩
      have hPsub : Pa ⊆ (univ \ I).filter
          (fun x => Bare G (f u hu) x ∧ ∀ z ∈ I, z ≠ f u hu → ¬ Bare G z x) := by
        intro x hx
        obtain ⟨hxU, hxB⟩ := mem_filter.mp hx
        have hxE'' : x ∈ E'' := (mem_filter.mp hxU).1
        have hxE : x ∈ E := (mem_sdiff.mp hxE'').1
        have hxI : x ∉ I := (mem_sdiff.mp hxE'').2
        obtain ⟨_, uh, huX, hbar, huniq⟩ := mem_exclusiveLowSet.mp hxE
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxI⟩, hxB, ?_⟩
        intro z hzI hzne hzB
        have hzH : z ∈ H := by
          by_contra hzH
          exact (mem_filter.mp hxU).2 z (mem_sdiff.mpr ⟨hzI, hzH⟩) hzB
        have hzEq : z = uh := huniq z hzH hzB
        have hguEq : f u hu = uh := huniq (f u hu) haH hxB
        exact hzne (hzEq.trans hguEq.symm)
      have hCard := card_le_card hPsub
      have hPriv := thirteen_thirteen_private_fiber_card_le_one hNo14 hI hI13 haI
      have hLe : Pa.card ≤ 1 := hCard.trans hPriv
      have hsub : ({u, w} : Finset (Fin 67)) ⊆ Pa := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact huPa
        · exact hwPa
      have h2 : ({u, w} : Finset (Fin 67)).card ≤ 1 := (card_le_card hsub).trans hLe
      by_contra hne
      have h2eq : ({u, w} : Finset (Fin 67)).card = 2 := by simp [hne]
      omega
    exact card_le_card_of_injOn g hTarget hInj
  have hUncovered : E''.card - U.card ≤ ∑ a ∈ L, spokes G H a := by
    have hUsub : U ⊆ E'' := filter_subset _ _
    have hDiffSub : E'' ⊆ lows H := fun x hx => hEsub (mem_sdiff.mp hx).1
    have hCover (x : Fin 67) (hx : x ∈ E'' \ U) : ∃ a ∈ L, Bare G a x := by
      by_contra! hNone
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hNone⟩)
    let W := E'' \ U
    have hWsub : W ⊆ lows H := fun x hx => hDiffSub (mem_sdiff.mp hx).1
    have hLower : W.card ≤ ∑ x ∈ W, bareContacts G L x := by
      have hEach (x : Fin 67) (hx : x ∈ W) : 1 ≤ bareContacts G L x := by
        obtain ⟨a, haL, hax⟩ := hCover x hx
        exact card_pos.mpr ⟨a, mem_filter.mpr ⟨haL, bare_symm_exclusive hax⟩⟩
      have hSum := sum_le_sum (s := W) hEach
      rw [sum_const, smul_eq_mul, mul_one] at hSum
      exact hSum
    have hSwap : (∑ x ∈ W, bareContacts G L x) = ∑ a ∈ L, bareContacts G W a :=
      sum_bareContacts_comm W L
    have hUpper : (∑ a ∈ L, bareContacts G W a) ≤ ∑ a ∈ L, spokes G H a := by
      apply sum_le_sum
      intro a ha
      apply card_le_card
      intro x hx
      obtain ⟨hxW, hax⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hWsub hxW, hax⟩
    have hWcard : W.card = E''.card - U.card := card_sdiff_of_subset hUsub
    omega
  have hPart : E'.card + E''.card = E.card := by
    have h := card_sdiff_add_card_inter E I
    change E''.card + E'.card = E.card at h
    omega
  have hE''le : E''.card ≤ (∑ a ∈ L, spokes G H a) + (X ∩ I).card := by
    have hUle : U.card ≤ E''.card := card_le_card (filter_subset _ _)
    omega
  have hSumLe : E'.card + (∑ a ∈ L, spokes G H a) ≤ 5 * L.card := by omega
  change E.card ≤ 5 * (13 - (I ∩ H).card) + (X ∩ I).card
  rw [← hLcard]
  omega

#print axioms exclusive_low_card_le

end Erdos151.Order67.ThirteenHighThirteen
