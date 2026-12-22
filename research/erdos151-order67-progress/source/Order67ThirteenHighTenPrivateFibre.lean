import Order67ThirteenHighTenPrivateReplacement

/-! Low private fibres at a maximum independent ten. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes sum_ordinaryContacts_comm)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {a b x : Fin 67}

noncomputable def privateLows (G : Graph) (H J : Finset (Fin 67)) (a : Fin 67) :=
  (lows H \ J).bipartiteAbove (OrdinaryPrivateAt G J) a

theorem mem_private_lows {u : Fin 67} (h : u∈privateLows G H J a) :
    u∈lows H ∧ OrdinaryPrivateAt G J a u := by
  obtain ⟨out,p⟩ := (mem_bipartiteAbove (OrdinaryPrivateAt G J)).mp h
  exact ⟨(mem_sdiff.mp out).1,p⟩

theorem fibre_cap (H : Finset (Fin 67)) (hG : G.CliqueFree 4) (loc : OrdinaryLocal G J) (aj : a∈J) :
    (privateLows G H J a).card≤2 := by
  by_contra! h
  obtain ⟨T,sub,n⟩ := exists_subset_card_eq (show 3≤(privateLows G H J a).card by omega)
  have priv (v) (hv : v∈T) := (mem_private_lows (sub hv)).2
  have cl : G.IsNClique 3 T := ⟨fun v hv w hw ne => loc.2 a aj v w (priv v hv) (priv w hw) ne,n⟩
  exact hG _ (cl.insert (a:=a) (fun v hv => (priv v hv).2.1.symm))

theorem fibre_two_extra (loc : OrdinaryLocal G J) (aj : a∈J)
    (two : (privateLows G H J a).card=2) :
    bareDegree G a+2≤ordinaryContacts G (lows H) a+bareContacts G H a := by
  let F := privateLows G H J a
  let S := (lows H).filter (Bare G a)
  have dis : Disjoint S F := by
    apply Finset.disjoint_left.mpr
    intro u hu uf
    have n := card_erase_of_mem uf
    change F.card=2 at two
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(F.erase u).card by omega)
    obtain ⟨vu,vf⟩ := mem_erase.mp hv
    have pv := (mem_private_lows vf).2
    exact (mem_filter.mp hu).2.2 ⟨v,pv.2.1,loc.2 a aj v u pv (mem_private_lows uf).2 vu⟩
  have sub : S∪F⊆(lows H).filter (G.Adj a) := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    exact mem_filter.mpr ⟨(mem_private_lows h).1,(mem_private_lows h).2.2.1.symm⟩
  have sz := card_le_card sub
  rw [card_union_of_disjoint dis] at sz
  change spokes G H a+(privateLows G H J a).card≤ordinaryContacts G (lows H) a at sz
  have := bare_row_cut (G:=G) (H:=H) a
  omega

theorem two_fibres_exchange (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (ji : G.IsIndepSet J) (js : J.card=10) (xj : x∉J) (xh : x∈H) (full : bareContacts G J x=10)
    (aj : a∈J∩H) (bj : b∈J∩H) (ba : b≠a)
    (pa : (privateLows G H J a).card=2) (pb : (privateLows G H J b).card=2) :
    9+5*(J∩H).card+bareDegree G a+bareDegree G b≤∑ z∈J∩H,bareDegree G z := by
  have loc := ordinary_local_of_maximum_independent ji (js.trans ha.symm)
  let A := privateLows G H J a
  let B := privateLows G H J b
  have distinct (u) (hu : u∈A) (v) (hv : v∈B) : v≠u := by
    intro e
    subst v
    exact (mem_private_lows hu).2.2.2 b (mem_inter.mp bj).1 ba (mem_private_lows hv).2.2.1
  by_contra! fail
  have all (u) (hu : u∈A) (v) (hv : v∈B) : G.Adj v u := by
    by_contra no
    obtain ⟨ul,pu⟩ := mem_private_lows hu
    obtain ⟨vl,pv⟩ := mem_private_lows hv
    exact (not_le.mpr fail) (private_pair_cost c ha ji js xj xh full aj bj ba pu
      (mem_sdiff.mp ul).2 pv (mem_sdiff.mp vl).2 (distinct u hu v hv) no)
  have cl : G.IsNClique 2 A :=
    ⟨fun u hu v hv ne => loc.2 a (mem_inter.mp aj).1 u v (mem_private_lows hu).2 (mem_private_lows hv).2 ne,pa⟩
  obtain ⟨v,w,vw,e⟩ := card_eq_two.mp pb
  have vb : v∈B := by unfold B; rw [e]; simp
  have wb : w∈B := by unfold B; rw [e]; simp
  have t := cl.insert (a:=v) (fun u hu => all u hu v vb)
  exact c.fourFree _ (t.insert (a:=w) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|m
    · exact loc.2 b (mem_inter.mp bj).1 w u (mem_private_lows wb).2 (mem_private_lows vb).2 vw.symm
    exact all u m w wb))

#print axioms mem_private_lows
#print axioms fibre_cap
#print axioms fibre_two_extra
#print axioms two_fibres_exchange
end Erdos151.Order67.TenSlack
