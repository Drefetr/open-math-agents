import Order67ThirteenHighTenFivePrivate

/-! Restrict private outsiders to lows before counting their fibres. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows sum_ordinaryContacts_comm)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem low_private_count (hG : G.CliqueFree 4) (loc : OrdinaryLocal G J)
    (miss : ∀ a∈J∩H, ∀ v∉H, v∉J → ∃ z∈J.erase a, G.Adj v z) :
    2*((lows H) \ J).card≤(∑ v∈J,ordinaryContacts G (lows H) v)+2*(J \ H).card := by
  let O := lows H \ J
  let R := OrdinaryPrivateAt G J
  have few (a) (ha : a∈J \ H) : (O.bipartiteAbove R a).card≤2 := by
    by_contra! h
    obtain ⟨T,sub,n⟩ := exists_subset_card_eq (show 3≤(O.bipartiteAbove R a).card by omega)
    have priv (v) (hv : v∈T) : OrdinaryPrivateAt G J a v := ((mem_bipartiteAbove R).mp (sub hv)).2
    have cl : G.IsNClique 3 T := ⟨fun v hv w hw ne =>
      loc.2 a (mem_sdiff.mp ha).1 v w (priv v hv) (priv w hw) ne,n⟩
    exact hG _ (cl.insert (a:=a) (fun v hv => (priv v hv).2.1.symm))
  have pay (v) (hv : v∈O) :
      2≤ordinaryContacts G J v+((J \ H).bipartiteBelow R v).card := by
    obtain ⟨vl,vj⟩ := mem_sdiff.mp hv
    obtain ⟨a,aj,va⟩ := loc.1 v vj
    have pos : 0<ordinaryContacts G J v := card_pos.mpr ⟨a,mem_filter.mpr ⟨aj,va⟩⟩
    by_cases b : 2≤ordinaryContacts G J v
    · omega
    have lone (z) (hz : z∈J) (ne : z≠a) (vz : G.Adj v z) : False :=
      ne (card_le_one.mp (show (J.filter (G.Adj v)).card≤1 from Nat.le_of_lt_succ (Nat.lt_of_not_ge b))
        z (mem_filter.mpr ⟨hz,vz⟩) a (mem_filter.mpr ⟨aj,va⟩))
    have ah : a∉H := by
      intro ah
      obtain ⟨z,hz,vz⟩ := miss a (mem_inter.mpr ⟨aj,ah⟩) v (mem_sdiff.mp vl).2 vj
      exact lone z (mem_erase.mp hz).2 (mem_erase.mp hz).1 vz
    have one : 0<((J \ H).bipartiteBelow R v).card := card_pos.mpr
      ⟨a,(mem_bipartiteBelow R).mpr ⟨mem_sdiff.mpr ⟨aj,ah⟩,vj,va,lone⟩⟩
    omega
  have r := sum_le_sum pay
  rw [sum_const,smul_eq_mul,sum_add_distrib,←sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at r
  have lo := sum_le_sum few
  rw [sum_const,smul_eq_mul] at lo
  have sub := sum_le_sum_of_subset (f:=ordinaryContacts G J) (show O⊆lows H from sdiff_subset)
  rw [sum_ordinaryContacts_comm (G:=G) J (lows H)]
  change 2*O.card≤_
  omega

#print axioms low_private_count
end Erdos151.Order67.TenSlack
