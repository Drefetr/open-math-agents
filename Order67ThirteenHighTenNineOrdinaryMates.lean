import Order67ThirteenHighTenNineMateRows

/-! The ordered-pair bound also controls ordinary contacts when at most one anchor is impure. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x b u v : Fin 67}

def OtherAt (G : Graph) (H J : Finset (Fin 67)) (b u : Fin 67) : Prop :=
  G.Adj u b ∧ ∃ a∈J∩H,b≠a ∧ G.Adj u a ∧ ∀ z∈J,G.Adj u z → z=b ∨ z=a

noncomputable def otherAt (G : Graph) (H J : Finset (Fin 67)) (b : Fin 67) :=
  (lows H \ J).bipartiteAbove (OtherAt G H J) b

theorem other_data (h : u∈otherAt G H J b) : u∈lows H \ J ∧ OtherAt G H J b u :=
  (mem_bipartiteAbove (OtherAt G H J)).mp h

theorem NineRow.other_high (r : NineRow G H J x) (bj : b∈J∩H)
    (pure : ∀ a∈J∩H,∀ c∈J∩H,a≠c → PureAt G a ∨ PureAt G c) :
    (otherAt G H J b).card≤4 := by
  let M := otherAt G H J b
  have pick (u) (hu : u∈M) := (other_data hu).2.2
  choose! f hf ne edge hit using pick
  have inj : Set.InjOn f M := by
    intro u hu v hv eq
    by_contra uv
    have pv : ∀ z∈J,G.Adj v z → z=b ∨ z=f u := by rw [eq]; exact hit v hv
    have adj := r.two_swap (hf u hu) (mem_inter.mp bj).1 (ne u hu) (other_data hu).1
      (other_data hv).1 uv (hit u hu) pv
    rcases pure b bj (f u) (hf u hu) (ne u hu) with pb|pf
    · exact (pb v (other_data hv).2.1.symm).2 ⟨u,(other_data hu).2.1,adj⟩
    have fv : G.Adj v (f u) := by rw [eq]; exact edge v hv
    exact (pf v fv.symm).2 ⟨u,edge u hu,adj⟩
  have mapf (u) (hu : u∈M) : f u∈(J∩H).erase b := mem_erase.mpr ⟨(ne u hu).symm,hf u hu⟩
  have := card_le_card_of_injOn f mapf inj
  rw [card_erase_of_mem bj,r.width] at this
  exact this

theorem NineRow.other_private (r : NineRow G H J x) (bl : b∈J \ H)
    (um : u∈otherAt G H J b) (vp : v∈privateLows G H J b) : G.Adj u v := by
  obtain ⟨uo,_,a,aj,ba,ua,hit⟩ := other_data um
  obtain ⟨vl,p⟩ := mem_private_lows vp
  have uv : u≠v := by
    intro e
    subst v
    exact p.2.2 a (mem_inter.mp aj).1 ba.symm ua
  apply r.two_swap aj (mem_sdiff.mp bl).1 ba uo (mem_sdiff.mpr ⟨vl,p.1⟩) uv hit
  intro z zj vz
  by_cases zb : z=b
  · exact Or.inl zb
  exact (p.2.2 z zj zb vz).elim

theorem NineRow.other_low (r : NineRow G H J x) (bl : b∈J \ H)
    (pos : 0<(privateLows G H J b).card) :
    (otherAt G H J b).card≤3*(2-(privateLows G H J b).card) := by
  have bj := (mem_sdiff.mp bl).1
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  let M := otherAt G H J b
  let F := privateLows G H J b
  change M.card≤3*(2-F.card)
  change 0<F.card at pos
  obtain ⟨p,hp⟩ := card_pos.mp pos
  have priv := (mem_private_lows hp).2
  have small : M.card≤3 := by
    apply nine_mixed_common_private r.ctx r.rank r.cap r.ind r.size r.width bl priv
    · exact fun _ h => (other_data h).1
    · intro u hu
      obtain ⟨_,_,a,aj,_,_,hit⟩ := other_data hu
      exact ⟨a,aj,hit⟩
    exact fun _ hu => ⟨(other_data hu).2.1,r.other_private bl hu hp⟩
  by_cases many : 2≤F.card
  · by_contra! fail
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<M.card by omega)
    have n := card_erase_of_mem hp
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<(F.erase p).card by omega)
    obtain ⟨qp,qf⟩ := mem_erase.mp hq
    obtain ⟨_,ub,a,aj,ba,au,_⟩ := other_data hu
    have np : ¬OrdinaryPrivateAt G J b u :=
      fun h => h.2.2 a (mem_inter.mp aj).1 ba.symm au
    obtain ⟨v,hv,_,no,vh⟩ := private_choice r.ctx.fourFree loc bj np ub (H:=H)
      ⟨q,p,(mem_private_lows qf).2,priv,qp,(mem_sdiff.mp (mem_private_lows qf).1).2,
        (mem_sdiff.mp (mem_private_lows hp).1).2⟩
    exact no (r.other_private bl hu ((mem_bipartiteAbove (OrdinaryPrivateAt G J)).mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,vh⟩,hv.1⟩,hv⟩))
  omega


#print axioms other_data
#print axioms NineRow.other_high
#print axioms NineRow.other_private
#print axioms NineRow.other_low
end Erdos151.Order67.TenSlack
