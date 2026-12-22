import Order67ThirteenHighTwelveMarkedDiscardCapacity

/-! Original-graph tests for which highs a retained or discarded low can meet. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (retained highMask)
open RankTwelveCrossing (flipBare)
open LocalEndpoint (Endpoint)
open scoped Classical

noncomputable def retainedCharge (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67)) (x : Fin 67) : Nat :=
  ∑ j ∈ (H \ J).erase x, (bareContacts G (retained G H J x) j - (2-bareContacts G (J ∩ H) j))

theorem zero_excess_forbids_shared_triple {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (e : Endpoint G H I) (hZero : e.lowExcess=0) {l x y z : Fin 67} (hl : l ∈ lows H)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : x ∈ e.J ∩ H) (hy : y ∈ e.J ∩ H) (hz : z ∈ e.J ∩ H)
    (hlx : Bare G l x) (hly : Bare G l y) (hlz : Bare G l z) : False := by
  let S := e.J ∩ H
  let P : Finset (Fin 67) := {x,y,z}
  have h (w : Fin 67) (hw : w ∈ S) (hb : Bare G l w) : w ∈ highMask G H l ∩ S :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hw).2,hb⟩,hw⟩
  have sub : P ⊆ highMask G H l ∩ S := insert_subset (h x hx hlx)
    (insert_subset (h y hy hly) (singleton_subset_iff.mpr (h z hz hlz)))
  have h3 : P.card=3 := by simp [P,hxy,hxz,hyz]
  have ht := single_le_sum (s := lows H) (f := fun v => (highMask G H v ∩ S).card-2)
    (fun _ _ => Nat.zero_le _) hl
  have ha := common_support_low_excess e (Subset.rfl : S ⊆ e.J ∩ H)
  have hc := card_le_card sub
  omega

theorem marked_discard_row_bound {G : SimpleGraph (Fin 67)} {H I Q : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (h : AfterIsolation.Conclusion G H) (e : Endpoint G H I)
    {x : Fin 67} (hx : x ∈ H) (h8 : spokes G H x=8) (hxQ : x ∉ Q) (hQ : Q ⊆ H)
    (hPure : ∀ y ∈ Q, ∀ l ∉ H, G.Adj y l → Bare G y l)
    (hForced : ∀ y ∈ Q, y ∈ e.J ∨
      (2 ≤ bareContacts G (e.J ∩ H) y ∧ retainedCharge G H e.J x=0))
    (hPair : ∀ y ∈ Q, ∀ z ∈ Q, y≠z → Bare G y z ∨
      ∃ (I' : Finset (Fin 67)) (t : Endpoint G H I'), t.lowExcess=0 ∧
        x ∈ t.J ∩ H ∧ y ∈ t.J ∩ H ∧ z ∈ t.J ∩ H) :
    Q.card + (retained G H e.J x).card ≤ 8 := by
  apply marked_discard_capacity h hx h8 hQ hPure
  · intro l hl
    obtain ⟨_,hDis,hCost⟩ := physical_retained_mask ctx e.independent hx hl
    apply Finset.disjoint_left.mpr
    intro y hy hyQ
    rcases hForced y hyQ with hJ | ⟨h2,h0⟩
    · exact Finset.disjoint_left.mp hDis hy (mem_inter.mpr ⟨hJ,hQ hyQ⟩)
    · have hne : y≠x := fun he => hxQ (he ▸ hyQ)
      have hPos : 0 < (((highMask G H l).erase x).filter (fun y => 2 ≤ bareContacts G (e.J ∩ H) y)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hy⟩,h2⟩⟩
      change _ ≤ retainedCharge G H e.J x at hCost
      rw [h0] at hCost
      omega
  · intro l hl hxl
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hyQ,hly⟩ := mem_filter.mp hy
    obtain ⟨hzQ,hlz⟩ := mem_filter.mp hz
    by_contra hne
    rcases hPair y hyQ z hzQ hne with hb | ⟨_,t,h0,hX,hY,hZ⟩
    · first | exact hb.2 ⟨l,hly.1,hlz.1⟩ | exact hb.2 ⟨l,hly.1.symm,hlz.1.symm⟩
    · exact zero_excess_forbids_shared_triple t h0 hl (by rintro rfl; exact hxQ hyQ)
        (by rintro rfl; exact hxQ hzQ) hne hX hY hZ (flipBare hxl) hly hlz

#print axioms zero_excess_forbids_shared_triple
#print axioms marked_discard_row_bound
end Erdos151.Order67.RankTwelveMask
