import Order67G11LampStop
import Order67G11ForkDouble

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

noncomputable def dark (G : SimpleGraph (Fin 67)) :=
  (live G univ).filter fun v => bareDegree G v = 0

theorem early (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (small : (live G univ).card ≤ 30)
    (mid : poolExcess G ≤ 27) :
    3*1268 ≤ Flow.afterLeaves X ∨
      8*((live G univ).card - (densePool G univ).card) ≤ (live G univ).card + 8*(dark G).card := by
  by_cases good : 3*1268 ≤ Flow.afterLeaves X
  · exact .inl good
  right
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have fails (x) (lx : x ∈ live G univ) (done : live G (univ.erase x) = ∅) :
      bareDegree G x = 0 ∧ insideMarked G (live G univ) x ≤ 9 := by
    let R := (univ : Finset (Fin 67)).erase x
    have keep : highSet G ⊆ R := Surge.high_kept hd (subset_univ _) lx
    have sub : quiet G ⊆ R := Surge.quiet_kept (subset_univ _) lx
    have price := Tide.price_step lx (subset_univ _)
    have init := leafWidth_univ G X
    rw [show residualBare G univ x = bareDegree G x from rfl] at price
    have count : Rᶜ.card = 1 := by simp [R]
    obtain ⟨e,fit,paid⟩ := Pair.leaf_fits G R keep (Surge.bare_bound hd) sub cap
      (good_of_live_empty h4 done)
    have lo : 312 ≤ e := Surge.minimum count (by decide) (by decide) fit
    unfold Flow.afterLeaves at good
    unfold R at paid
    omega
  have each (x) (lx : x ∈ live G univ) :
      insideMarked G (lightPool G univ) x ≤ 1 + (if x ∈ dark G then 8 else 0) := by
    by_cases n : 2 ≤ insideMarked G (lightPool G univ) x
    · have inc : lightPool G univ ⊆ internalLight G univ := by
        intro y hy
        obtain ⟨ly,z⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨ly,(insideMarked_mono G (subset_univ _) y).trans
          (by rwa [insideMarked_univ])⟩
      have hx : x ∈ internalOffers G univ 2 := mem_filter.mpr ⟨lx,n.trans (insideMarked_mono G inc x)⟩
      rcases stop_or_hub h4 hx small mid with done | ⟨z,lz,big,done⟩
      · have le := insideMarked_mono G (show lightPool G univ ⊆ live G univ from filter_subset _ _) x
        obtain ⟨b,d⟩ := fails x lx done
        rw [if_pos (show x ∈ dark G from mem_filter.mpr ⟨lx,b⟩)]
        omega
      · have := fails z lz done; omega
    · omega
  have left (x) (h : x ∈ lightPool G univ) : 8 ≤ insideMarked G (live G univ) x :=
    live_degree (mem_filter.mp h).1
  have total := (sum_le_sum left).trans ((insideMarked_cross G _ _).trans_le (sum_le_sum each))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (show dark G ⊆ live G univ from filter_subset _ _),
    sum_const,smul_eq_mul] at total
  have := card_sdiff_add_card_eq_card (show lightPool G univ ⊆ live G univ from filter_subset _ _)
  unfold densePool
  omega

#print axioms early
end Erdos151.Order67.G11.Frontier.Transfer.Lamp