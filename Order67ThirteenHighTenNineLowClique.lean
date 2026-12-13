import Order67ThirteenHighTenNineSparse

/-! A single lost slot makes all low-anchor mates a clique. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x i : Fin 67}

theorem NineRow.low_clique (r : NineRow G H J x) (il : i∈J \ H)
    (few : (∑ a∈J∩H,slotLoss G H J a)≤1) :
    (matesAt G H J i).card≤2-(privateLows G H J i).card := by
  let M := matesAt G H J i
  let F := privateLows G H J i
  have clique (u) (hu : u∈M) (v) (hv : v∈M) (uv : u≠v) : G.Adj u v := by
    by_contra no
    let S : Finset (Fin 67) := {u,v}
    have sub : S⊆M := insert_subset hu (singleton_subset_iff.mpr hv)
    have size : S.card=2 := by simp [S,uv]
    have pt (z) (hz : z∈S) : 1≤((S.erase z).filter fun t => ¬G.Adj z t).card := by
      rcases mem_insert.mp hz with h|h
      · subst z
        exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_erase.mpr ⟨uv.symm,by simp [S]⟩,no⟩⟩
      have e := mem_singleton.mp h
      subst z
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_erase.mpr ⟨uv,by simp [S]⟩,fun h => no h.symm⟩⟩
    have := r.mate_loss il S sub 1 pt
    omega
  have dis : Disjoint M F := Finset.disjoint_left.mpr (fun u hu hf => (r.mate_private il hu hf).ne rfl)
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  have adj (u) (hu : u∈M∪F) : G.Adj u i := by
    rcases mem_union.mp hu with m|f
    · exact (mate_data m).2.1
    exact (mem_private_lows f).2.2.1
  have small : (M∪F).card≤2 := by
    by_contra! big
    obtain ⟨T,sub,nt⟩ := exists_subset_card_eq (show 3≤(M∪F).card by omega)
    have cl : G.IsNClique 3 T := by
      refine ⟨?_,nt⟩
      intro u hu v hv ne
      rcases mem_union.mp (sub hu) with m|f <;> rcases mem_union.mp (sub hv) with n|g
      · exact clique u m v n ne
      · exact r.mate_private il m g
      · exact (r.mate_private il n f).symm
      exact loc.2 i (mem_sdiff.mp il).1 u v (mem_private_lows f).2 (mem_private_lows g).2 ne
    exact r.ctx.fourFree _ (cl.insert (a:=i) (fun z hz => (adj z (sub hz)).symm))
  rw [card_union_of_disjoint dis] at small
  change M.card≤2-F.card
  omega

#print axioms NineRow.low_clique
end Erdos151.Order67.TenSlack
