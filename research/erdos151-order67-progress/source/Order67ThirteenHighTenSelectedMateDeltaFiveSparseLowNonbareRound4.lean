import Order67ThirteenHighTenSelectedMateDeltaFiveOldLowOutsideRootSwapRound4
/-! A sparse bare cut forces an ordinary non-bare contact by locality. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I L : Finset (Fin 67)} {v : Fin 67}
open Classical in
theorem thirteen_ten_local_five_sparse_force_nonbare_round4
    (hLocal : OrdinaryLocal G I) (hLind : G.IsIndepSet L) (hL5 : L.card = 5)
    (hvI : v ∈ I) (hOut : ∀ l ∈ L, l ∉ I)
    (hBareRoot : ∀ l ∈ L, Bare G l v)
    (hCut : (∑ l ∈ L, bareContacts G (I.erase v) l) ≤ 3) :
    ∃ l ∈ L, ∃ t ∈ I, G.Adj l t ∧ ¬ Bare G l t := by
  by_contra hn
  have hAllBare (l : Fin 67) (hl : l ∈ L) (t : Fin 67) (ht : t ∈ I) (hlt : G.Adj l t) : Bare G l t := by
    by_contra hnBare
    exact hn ⟨ l,hl,t,ht,hlt,hnBare⟩
  let T := L.filter (fun l => 0 < bareContacts G (I.erase v) l)
  have hT3 : T.card ≤ 3 := by
    have hEach : (∑ l ∈ T, (1 : Nat)) ≤ ∑ l ∈ T, bareContacts G (I.erase v) l := by
      apply sum_le_sum
      intro l hl
      exact (mem_filter.mp hl).2
    have hSub : T ⊆ L := filter_subset _ _
    have hMono := sum_le_sum_of_subset_of_nonneg (f := fun l => bareContacts G (I.erase v) l)
      hSub (fun _ _ _ => Nat.zero_le _)
    have hTsum : (∑ l ∈ T, (1 : Nat)) = T.card := by simp
    omega
  let U := L \ T
  have hU2 : 1 < U.card := by
    have hp := card_sdiff_add_card_inter L T
    have hsub : T ⊆ L := filter_subset _ _
    rw [inter_eq_right.mpr hsub,hL5] at hp
    change U.card + T.card = 5 at hp
    omega
  obtain ⟨ a,ha,b,hb,hab⟩ := one_lt_card.mp hU2
  have hPrivate (l : Fin 67) (hl : l ∈ U) : OrdinaryPrivateAt G I v l := by
    have hlL := (mem_sdiff.mp hl).1
    have hlT := (mem_sdiff.mp hl).2
    have hZero : bareContacts G (I.erase v) l = 0 := by
      have hnpos : ¬ 0 < bareContacts G (I.erase v) l := by
        intro hp
        exact hlT (mem_filter.mpr ⟨ hlL,hp⟩)
      omega
    refine ⟨ hOut l hlL,(hBareRoot l hlL).1,?_⟩
    intro t ht htv hlt
    have hbare := hAllBare l hlL t ht hlt
    have htF : t ∈ (I.erase v).filter (Bare G l) :=
      mem_filter.mpr ⟨ mem_erase.mpr ⟨ htv,ht⟩,hbare⟩
    have hp : 0 < bareContacts G (I.erase v) l := card_pos.mpr ⟨ t,htF⟩
    omega
  have habEdge := hLocal.2 v hvI a b (hPrivate a ha) (hPrivate b hb) hab
  exact hLind (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab habEdge
#print axioms thirteen_ten_local_five_sparse_force_nonbare_round4
end
end Erdos151.Order67.ElevenHighThirteen
