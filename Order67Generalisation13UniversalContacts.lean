import Order67Generalisation13RankTwelveExcluded

/-! Return the full contact inequality to the original root, including its marked neighbours. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem contacts_lower_original {G : Graph} (hG : G.CliqueFree 4)
    (hc : ∀ T, Safe G T → T.card≤13) (v : Fin 67) (h8 : 8≤G.degree v) :
    12*G.degree v≤contacts G v+63 := by
  classical
  by_cases hd : Dominates G v
  · obtain ⟨A,hA,ind,cover,priv⟩ := exists_max_addable_pool_private_bound G v hG hc hd
    exact contacts_lower_of_private_pool G v hG hc h8 A hA ind cover priv
  unfold Dominates at hd
  push_neg at hd
  obtain ⟨x,hx,hm⟩ := hd
  obtain ⟨hxv,hvx⟩ := (mem_filter.mp hx).2
  have hCom : ¬ ∃ w, G.Adj v w ∧ G.Adj x w := fun ⟨w,hvw,hxw⟩ => hm w hvw hxw
  obtain ⟨F,hF,hSafe,hBare,hNew,hAdj⟩ := add_bare_edge_with_adjacencies hG hxv.symm hvx hCom
  have cap (T) (hs : Safe F T) := hc T (hSafe T hs)
  have old {a b : Fin 67} (h : G.Adj a b) : F.Adj a b := (hAdj a b).mpr (Or.inl h)
  have ins : F.neighborFinset v=insert x (G.neighborFinset v) := by
    ext z
    simp [hAdj,hxv.symm,or_comm]
  have nx : x∉G.neighborFinset v := fun h => hvx ((G.mem_neighborFinset _ _).mp h)
  have deg : F.degree v=G.degree v+1 := by
    rw [← F.card_neighborFinset_eq_degree,ins,card_insert_of_notMem nx,G.card_neighborFinset_eq_degree]
  have bd : F.degree v≤13 := by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF v)
  have recBound := contacts_lower_original hF cap v (by omega)
  let row (J : Graph) (y : Fin 67) := ((outside J v).filter (Eligible J v y)).card
  have cost : row F x≤12 := by
    have sub : (outside F v).filter (Eligible F v x) ⊆ (F.neighborFinset x).erase v := by
      intro z hz
      obtain ⟨ho,he⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨(mem_filter.mp ho).2.1,(F.mem_neighborFinset _ _).mpr he.1⟩
    have hh := card_le_card sub
    rw [card_erase_of_mem ((F.mem_neighborFinset _ _).mpr hNew.1.symm)] at hh
    have dd := cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood F hF x)
    dsimp [row]
    omega
  have mono (y : Fin 67) (hy : y∈G.neighborFinset v) : row F y≤row G y := by
    have vy := (G.mem_neighborFinset _ _).mp hy
    have yx : y≠x := fun e => nx (e ▸ hy)
    apply card_le_card
    intro z hz
    obtain ⟨ho,he⟩ := mem_filter.mp hz
    have out : z∈outside G v := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ho).2.1,
      fun h => (mem_filter.mp ho).2.2 (old h)⟩
    have yz : G.Adj y z := ((hAdj _ _).mp he.1).resolve_right
      (fun e => e.elim (fun h => vy.ne h.1.symm) (fun h => yx h.1))
    exact mem_filter.mpr ⟨out,yz,fun hb => ⟨yz,fun ⟨w,hw,hw'⟩ =>
      (he.2 (hBare _ _ hb)).2 ⟨w,old hw,old hw'⟩⟩⟩
  have compare := sum_le_sum mono
  rw [contacts_by_neighbor,ins,sum_insert nx] at recBound
  rw [contacts_by_neighbor]
  dsimp [row] at compare cost
  omega
termination_by 13-G.degree v
decreasing_by omega

#print axioms contacts_lower_original
end Erdos151.Order67.G13
