import Order67ThirteenHighElevenZeroSixSpokeMixedCutTransport
import Order67ThirteenHighElevenZeroSixSpokeMixedCover

/-! Lifting local-three support and full bare degrees to atlas labels. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem mixed_bare_cut_compatible
    {n : ℕ} {G : SimpleGraph (Fin 67)} {B : SimpleGraph (Fin n)} [DecidableRel B.Adj]
    {H T : Finset (Fin 67)} {R : Finset (Fin n)} {e : Fin n ↪ Fin 67}
    (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y))
    (he : ∀ x, e x ∈ H) (hR : R.map e = T) (hR3 : R.card = 3)
    (hT : G.IsIndepSet T) (hCap : ∀ w ∈ H, bareContacts G T w ≤ 2) :
    mixedSupportCompatible B R := by
  constructor
  · intro x hx y hy hab
    have hh := (hAdj x y).mp hab
    have hMem (z : Fin n) (hz : z ∈ R) : e z ∈ T := hR ▸ mem_map.mpr ⟨z,hz,rfl⟩
    exact hT (hMem x hx) (hMem y hy) hh.1.ne hh.1
  · intro z
    by_contra! hn
    have hContact := mixed_bare_cut_contacts hAdj R z
    rw [hR,filter_eq_self.mpr hn,hR3] at hContact
    have hBound := hCap (e z) (he z)
    omega

open Classical in
theorem mixed_bare_cut_total_degree
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (w : Fin 67) :
    bareContacts G (I ∩ H) w + bareContacts G (H \ I) w + spokes G H w = bareDegree G w := by
  have h := bareContacts_partition (G := G) (I := H) (H := I) w
  rw [inter_comm H I] at h
  obtain ⟨h1,h2⟩ := ManyHigh.bare_row_cut (G := G) (H := H) w
  omega

open Classical in
theorem mixed_physical_pair
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hvI : v ∈ I) (hv : v ∈ H)
    (hv8 : bareDegree G v = 8) (hv6 : spokes G H v = 6) :
    ∃ a ∈ H \ I, ∃ b ∈ H \ I, ∃ T : Finset (Fin 67),
      a ≠ b ∧ Bare G v a ∧ Bare G v b ∧
      (spokes G H a ≤ 4 ∨ spokes G H b ≤ 4) ∧
      a ∈ T ∧ b ∈ T ∧ T ⊆ H ∧ G.IsIndepSet T ∧ T.card = 3 ∧
      (∀ x ∈ T, bareDegree G x = 9) ∧ (∀ w ∈ H, bareContacts G T w ≤ 2) := by
  let N := ManyHigh.bareRow G v ∩ H
  have hN2 : N.card = 2 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change N.card + spokes G H v = bareDegree G v at h
    omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hN2
  have ha : a ∈ N := he.symm ▸ mem_insert_self _ _
  have hb : b ∈ N := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hBare (z : Fin 67) (hz : z ∈ N) : Bare G v z := (mem_filter.mp (mem_inter.mp hz).1).2
  have hW (z : Fin 67) (hz : z ∈ N) : z ∈ H \ I :=
    mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h => hI hvI h (hBare z hz).1.ne (hBare z hz).1⟩
  obtain ⟨T,hTH,hTI,hT3,hNT,hNine,hCap⟩ := rank_eleven_six_spoke_mixed_local_high_support
    c hH hAlpha hSp hGrade hNo hv hv8 hv6
  obtain ⟨z,hz,hzOther⟩ := rank_eleven_six_spoke_no_nine_six_eight_six_has_other_mate
    c hH hAlpha hSp hGrade hNo hv hv8 hv6
  have hzW : z ∈ N := hz
  have hz9 := hNine z (hNT hz)
  have hz5 := hNo z (mem_inter.mp hz).2 hz9
  have hz4 : spokes G H z ≤ 4 := by
    by_contra! h
    exact hzOther (Or.inr ⟨hz9,by omega⟩)
  rw [he] at hzW
  have hOne : spokes G H a ≤ 4 ∨ spokes G H b ≤ 4 := by
    simp only [mem_insert,mem_singleton] at hzW
    rcases hzW with rfl | rfl
    · exact Or.inl hz4
    · exact Or.inr hz4
  exact ⟨a,hW a ha,b,hW b hb,T,hab,hBare a ha,hBare b hb,hOne,
    hNT ha,hNT hb,hTH,hTI,hT3,hNine,hCap⟩

#print axioms mixed_physical_pair

end Erdos151.Order67
