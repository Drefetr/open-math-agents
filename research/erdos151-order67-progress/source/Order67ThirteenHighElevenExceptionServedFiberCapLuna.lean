import Order67ThirteenHighElevenExceptionServedHubTerminal

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

private theorem bareSymmServedGroupLuna {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

/-- A shared exceptional vertex cannot serve too many (9,6) hubs: each
served hub's actual terminal contains four other c=6 hubs for a c=3
exception, or at least three for a c=4 exception, all outside the served
fiber because the exception itself is selected. -/
theorem rank_eleven_exception_served_fiber_cap_luna
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (k : Nat)
    (hPcard : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = k)
    (hk : 4 ≤ k)
    (hqsp : spokes G H q = 3 ∨ spokes G H q = 4)
    (F : Finset (Fin 67))
    (hF : F ⊆ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6))
    (hServes : ∀ p ∈ F, q ∈ bareRow G p ∩ H) :
    (spokes G H q = 3 → 4 + F.card ≤ k) ∧
    (spokes G H q = 4 → 3 + F.card ≤ k) := by
  classical
  have hCap : ∀ p ∈ F,
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ q ∈ J ∧
        ((spokes G H q = 3 → ((J ∩ H).filter (fun x => spokes G H x = 6)).card = 4) ∧
         (spokes G H q = 4 → 3 ≤ ((J ∩ H).filter (fun x => spokes G H x = 6)).card)) := by
    intro p hp
    have hpP := hF hp
    have hpH := (mem_filter.mp hpP).1
    have hp6 := (mem_filter.mp hpP).2.2
    have hp9 := (mem_filter.mp hpP).2.1
    obtain ⟨J,hJ,_,_,_,_,hqJ,_,_,hThree,hFour⟩ :=
      rank_eleven_exception_served_hub_ten_profile
        c hH hAlpha hSp hGrade hpH hp6 (hServes p hp) hqsp
    exact ⟨J,hJ,hqJ, hThree, hFour⟩
  constructor
  · intro hq3
    by_cases hFzero : F.card = 0
    · omega
    have hpos : 0 < F.card := by omega
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    obtain ⟨J,hJ,hqJ,hThree,hFour⟩ := hCap p hp
    let S := (J ∩ H).filter (fun x => spokes G H x = 6)
    have hSsub : S ⊆ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) \ F := by
      intro x hx
      have hxJH := (mem_filter.mp hx).1
      have hxJ := (mem_inter.mp hxJH).1
      have hxH := (mem_inter.mp hxJH).2
      have hx6 := (mem_filter.mp hx).2
      have hx9 := hGrade x hxH
      have hxP : x ∈ H.filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 6) :=
        mem_filter.mpr ⟨hxH,⟨hx9,hx6⟩⟩
      refine mem_sdiff.mpr ⟨hxP,?_⟩
      intro hxF
      have hqRow := hServes x hxF
      have hxqBare : Bare G x q := by simpa [bareRow] using (mem_inter.mp hqRow).1
      have hqxBare : Bare G q x := bareSymmServedGroupLuna hxqBare
      have hqxNe : q ≠ x := by
        intro he
        subst x
        have hq6 : spokes G H q = 6 := hx6
        omega
      exact hJ hqJ hxJ hqxNe hqxBare.1
    have hScard := card_le_card hSsub
    have hSlo : 4 ≤ S.card := by rw [hThree hq3]
    have hFsub := hF
    have hDiff : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) \ F).card + F.card = k := by
      rw [card_sdiff_add_card_eq_card hFsub, hPcard]
    omega
  · intro hq4
    by_cases hFzero : F.card = 0
    · omega
    have hpos : 0 < F.card := by omega
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    obtain ⟨J,hJ,hqJ,hThree,hFour⟩ := hCap p hp
    let S := (J ∩ H).filter (fun x => spokes G H x = 6)
    have hSsub : S ⊆ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) \ F := by
      intro x hx
      have hxJH := (mem_filter.mp hx).1
      have hxJ := (mem_inter.mp hxJH).1
      have hxH := (mem_inter.mp hxJH).2
      have hx6 := (mem_filter.mp hx).2
      have hx9 := hGrade x hxH
      have hxP : x ∈ H.filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 6) :=
        mem_filter.mpr ⟨hxH,⟨hx9,hx6⟩⟩
      refine mem_sdiff.mpr ⟨hxP,?_⟩
      intro hxF
      have hqRow := hServes x hxF
      have hxqBare : Bare G x q := by simpa [bareRow] using (mem_inter.mp hqRow).1
      have hqxBare : Bare G q x := bareSymmServedGroupLuna hxqBare
      have hqxNe : q ≠ x := by
        intro he
        subst x
        have hq6 : spokes G H q = 6 := hx6
        omega
      exact hJ hqJ hxJ hqxNe hqxBare.1
    have hScard := card_le_card hSsub
    have hSlo : 3 ≤ S.card := hFour hq4
    have hFsub := hF
    have hDiff : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) \ F).card + F.card = k := by
      rw [card_sdiff_add_card_eq_card hFsub, hPcard]
    omega

#print axioms rank_eleven_exception_served_fiber_cap_luna
end Erdos151.Order67
