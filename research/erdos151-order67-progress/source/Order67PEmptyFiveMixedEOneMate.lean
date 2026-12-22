import Order67PEmptyFiveMixedEOneTopology

/-! Each attached active type A has a bare mate in the active class. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_five_eone_active_has_mate
    {G : SimpleGraph (Fin 67)} {H L Q F : Finset (Fin 67)} {z : Fin 67} {f : Fin 67 → Fin 67}
    (hCover : H = (insert z L ∪ Q) ∪ F)
    (hLeaf : ∀ u ∈ L, H.filter (G.Adj u) = {f u})
    (hInj : Set.InjOn f (↑L : Set (Fin 67)))
    (hz : bareContacts G H z = 0)
    {u d : Fin 67} (hu : u ∈ L) (hp : f u ∈ Q)
    (hp10 : bareDegree G (f u) = 10) (hp7 : spokes G H (f u) = 7)
    (hFrow : F.filter (Bare G (f u)) = {d}) :
    ∃ q ∈ Q, Bare G (f u) q := by
  have hpH : f u ∈ H := by
    rw [hCover]
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hp)))
  by_contra! hNone
  have hSub : H.filter (Bare G (f u)) ⊆ {u,d} := by
    intro x hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    rw [hCover] at hxH
    rcases mem_union.mp hxH with hx | hxF
    · rcases mem_union.mp hx with hx | hxQ
      · rcases mem_insert.mp hx with he | hxL
        · have hpz : Bare G (f u) z := he ▸ hpx
          have hzPos : 0 < bareContacts G H z :=
            card_pos.mpr ⟨f u,mem_filter.mpr ⟨hpH,
              ⟨hpz.1.symm,fun ⟨y,hy₁,hy₂⟩ => hpz.2 ⟨y,hy₂,hy₁⟩⟩⟩⟩
          omega
        · have he : f u ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hpH,hpx.1.symm⟩
          rw [hLeaf x hxL] at he
          exact mem_insert.mpr (Or.inl (hInj hxL hu (mem_singleton.mp he).symm))
      · exact (hNone x hxQ hpx).elim
    · have he : x ∈ F.filter (Bare G (f u)) := mem_filter.mpr ⟨hxF,hpx⟩
      rw [hFrow] at he
      exact mem_insert.mpr (Or.inr he)
  have hh := (card_le_card hSub).trans (card_insert_le u {d})
  rw [card_singleton] at hh
  change bareContacts G H (f u) ≤ 2 at hh
  obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) (f u)
  rw [he'] at he
  omega

#print axioms noP_five_eone_active_has_mate
end Erdos151.Order67.ThirteenHighThirteen
