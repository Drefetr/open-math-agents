import Order67DiscardedLowPairs

/-! Two actual discarded lows in the saturated four-entrant cycle geometry. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem cycleThinBareSymm {u v : Fin n} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

private theorem cycleThinThreeContacts {R : Finset (Fin n)} {l x u v : Fin n}
    (hx : x ∈ R) (hu : u ∈ R) (hv : v ∈ R)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hlx : Bare G l x) (hlu : Bare G l u) (hlv : Bare G l v) :
    3 ≤ bareContacts G R l := by
  classical
  have hSub : ({x, u, v} : Finset (Fin n)) ⊆ R.filter (Bare G l) := by
    simp [insert_subset_iff, hx, hu, hv, hlx, hlu, hlv]
  simpa [bareContacts, hxu, hxv, huv] using card_le_card hSub

/-- The common low is discarded and paired with the two path entrants; a
second discarded low is paired with the two opposite cycle entrants. -/
theorem h6_cycle_thin_discarded_lows {I K H : Finset (Fin n)}
    {p b l a a' q r : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ z ∈ I, Bare G p z)
    (hl : l ∈ I) (hlLow : l ∉ H) (hbl : Bare G b l)
    (ha : a ∈ K \ I) (ha' : a' ∈ K \ I) (haa' : a ≠ a')
    (hba : Bare G b a) (hba' : Bare G b a')
    (hCap : bareContacts G K b ≤ 2)
    (hNew : K \ I ⊆ ({a, a', q, r} : Finset (Fin n)))
    (hqr : q ≠ r)
    (haGood : ∀ z ∉ H, G.Adj a z → Bare G a z)
    (ha'Good : ∀ z ∉ H, G.Adj a' z → Bare G a' z)
    (hrGood : ∀ z ∉ H, G.Adj r z → Bare G r z) :
    l ∈ I \ K ∧ Bare G p l ∧ Bare G r l ∧
      ∃ z ∈ I \ K, z ∉ H ∧ Bare G p z ∧ Bare G a z ∧ Bare G a' z := by
  classical
  have hlGone : l ∈ I \ K := by
    refine mem_sdiff.mpr ⟨hl, ?_⟩
    intro hlK
    have hla : l ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ hl)
    have hla' : l ≠ a' := fun h => (mem_sdiff.mp ha').2 (h ▸ hl)
    have hc := cycleThinThreeContacts hlK (mem_sdiff.mp ha).1 (mem_sdiff.mp ha').1
      hla hla' haa' hbl hba hba'
    omega
  have hBlock (z : Fin n) (hz : z ∈ K \ I) (hzOut : z ∉ ({q, r} : Finset (Fin n))) :
      ¬ G.Adj z l := by
    have hz' := hNew hz
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl | rfl
    · exact fun h => hba.2 ⟨l, hbl.1.symm, h.symm⟩
    · exact fun h => hba'.2 ⟨l, hbl.1.symm, h.symm⟩
    · exact (hzOut (by simp)).elim
    · exact (hzOut (by simp)).elim
  have hPair := ordinary_saturated_discard_pair_of_blockers hChain hGain hlGone
    (show ({q, r} : Finset (Fin n)).card = 2 by simp [hqr]) hBlock
  have hrl : Bare G r l := hrGood l hlLow (hPair r (by simp))
  obtain ⟨z, hz, hzLow, hpz, haz, ha'z⟩ :=
    ordinary_terminal_forced_discard_pair hChain hGain hOld hl hbl ha ha' haa'
      hba hba' hCap haGood ha'Good
  exact ⟨hlGone, hOld l hl, hrl, z, hz, hzLow, hpz, haz, ha'z⟩

/-- A receiver containing the source and the two cycle entrants must pay
positive omitted-low excess. -/
theorem h6_cycle_thin_cycle_receiver_excess {I K H R : Finset (Fin n)}
    {p b l a a' : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ z ∈ I, Bare G p z) (hl : l ∈ I) (hbl : Bare G b l)
    (ha : a ∈ K \ I) (ha' : a' ∈ K \ I) (haa' : a ≠ a')
    (hba : Bare G b a) (hba' : Bare G b a') (hCap : bareContacts G K b ≤ 2)
    (haGood : ∀ z ∉ H, G.Adj a z → Bare G a z)
    (ha'Good : ∀ z ∉ H, G.Adj a' z → Bare G a' z)
    (hpOut : p ∉ K) (hR : G.IsIndepSet R) (hp : p ∈ R) (haR : a ∈ R) (ha'R : a' ∈ R) :
    1 ≤ ∑ z ∈ (univ \ H) \ R, (bareContacts G R z - 2) :=
  ordinary_terminal_forced_discard_pair_low_excess hChain hGain hOld hl hbl ha ha' haa'
    hba hba' hCap haGood ha'Good hpOut hR hp haR ha'R

/-- The common low also obstructs a zero-excess receiver containing its
source, the path entrant `r`, and the opposite-side vertex `b`. -/
theorem h6_cycle_thin_opposite_receiver_excess {H R : Finset (Fin n)} {p b l r : Fin n}
    (hlLow : l ∉ H) (hpl : Bare G p l) (hbl : Bare G b l) (hrl : Bare G r l)
    (hpr : p ≠ r) (hpb : p ≠ b) (hrb : r ≠ b)
    (hR : G.IsIndepSet R) (hp : p ∈ R) (hr : r ∈ R) (hb : b ∈ R) :
    1 ≤ ∑ z ∈ (univ \ H) \ R, (bareContacts G R z - 2) := by
  classical
  have hlOut : l ∉ R := fun hlR => hR hp hlR hpl.1.ne hpl.1
  have hc := cycleThinThreeContacts hp hr hb hpr hpb hrb
    (cycleThinBareSymm hpl) (cycleThinBareSymm hrl) (cycleThinBareSymm hbl)
  have hlMem : l ∈ (univ \ H) \ R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hlLow⟩, hlOut⟩
  have hs := single_le_sum (f := fun z => bareContacts G R z - 2) (fun _ _ => Nat.zero_le _) hlMem
  omega

end Erdos151.Order67
