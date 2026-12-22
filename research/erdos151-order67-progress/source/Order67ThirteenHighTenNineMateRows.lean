import Order67ThirteenHighTenNineMixedCap
import Order67ThirteenHighTenMixedSwap
import Order67ThirteenHighTenNineTwoSwap

/-! Count exterior lows with a bare high anchor and exactly one other contact. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a b u v : Fin 67}

def MateAt (G : Graph) (H J : Finset (Fin 67)) (b u : Fin 67) : Prop :=
  G.Adj u b ∧ ∃ a∈J∩H, b≠a ∧ Bare G a u ∧ ∀ z∈J,G.Adj u z → z=b ∨ z=a

noncomputable def matesAt (G : Graph) (H J : Finset (Fin 67)) (b : Fin 67) :=
  (lows H \ J).bipartiteAbove (MateAt G H J) b

theorem mate_data (h : u∈matesAt G H J b) : u∈lows H \ J ∧ MateAt G H J b u :=
  (mem_bipartiteAbove (MateAt G H J)).mp h

theorem NineRow.mate_bound (r : NineRow G H J x) (bj : b∈J) :
    (matesAt G H J b).card≤((J∩H).erase b).card := by
  let M := matesAt G H J b
  have pick (u) (hu : u∈M) := (mate_data hu).2.2
  choose! f hf ne edge hit using pick
  have inj : Set.InjOn f M := by
    intro u hu v hv eq
    by_contra uv
    have pv : ∀ z∈J,G.Adj v z → z=b ∨ z=f u := by rw [eq]; exact hit v hv
    have adj := r.two_swap (hf u hu) bj (ne u hu) (mate_data hu).1 (mate_data hv).1 uv (hit u hu) pv
    have av : Bare G (f u) v := by rw [eq]; exact edge v hv
    exact av.2 ⟨u,(edge u hu).1.symm,adj⟩
  exact card_le_card_of_injOn f (fun u hu => mem_erase.mpr ⟨(ne u hu).symm,hf u hu⟩) inj

theorem NineRow.mate_private (r : NineRow G H J x) (bl : b∈J \ H)
    (um : u∈matesAt G H J b) (vp : v∈privateLows G H J b) : G.Adj u v := by
  obtain ⟨uo,_,a,aj,ba,au,hit⟩ := mate_data um
  obtain ⟨vl,p⟩ := mem_private_lows vp
  have uv : u≠v := by
    intro e
    subst v
    exact p.2.2 a (mem_inter.mp aj).1 ba.symm au.1.symm
  apply r.two_swap aj (mem_sdiff.mp bl).1 ba uo (mem_sdiff.mpr ⟨vl,p.1⟩) uv hit
  intro z zj vz
  by_cases zb : z=b
  · exact Or.inl zb
  exact (p.2.2 z zj zb vz).elim

theorem NineRow.low_mate_bound (r : NineRow G H J x) (bl : b∈J \ H) :
    (matesAt G H J b).card≤3*(2-(privateLows G H J b).card) := by
  have bj := (mem_sdiff.mp bl).1
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  let M := matesAt G H J b
  let F := privateLows G H J b
  have upper : M.card≤5 := (r.mate_bound bj).trans ((card_le_card (erase_subset _ _)).trans_eq r.width)
  change M.card≤3*(2-F.card)
  by_cases pos : 0<F.card
  · obtain ⟨p,hp⟩ := card_pos.mp pos
    have priv := (mem_private_lows hp).2
    have small : M.card≤3 := by
      apply nine_mixed_common_private r.ctx r.rank r.cap r.ind r.size r.width bl priv
      · exact fun _ h => (mate_data h).1
      · intro u hu
        obtain ⟨_,_,a,aj,_,_,hit⟩ := mate_data hu
        exact ⟨a,aj,hit⟩
      exact fun _ hu => ⟨(mate_data hu).2.1,r.mate_private bl hu hp⟩
    by_cases many : 2≤F.card
    · by_contra! fail
      obtain ⟨u,hu⟩ := card_pos.mp (show 0<M.card by omega)
      have n := card_erase_of_mem hp
      obtain ⟨q,hq⟩ := card_pos.mp (show 0<(F.erase p).card by omega)
      obtain ⟨qp,qf⟩ := mem_erase.mp hq
      obtain ⟨_,ub,a,aj,ba,au,_⟩ := mate_data hu
      have np : ¬OrdinaryPrivateAt G J b u :=
        fun h => h.2.2 a (mem_inter.mp aj).1 ba.symm au.1.symm
      obtain ⟨v,hv,_,no,vh⟩ := private_choice r.ctx.fourFree loc bj np ub (H:=H)
        ⟨q,p,(mem_private_lows qf).2,priv,qp,(mem_sdiff.mp (mem_private_lows qf).1).2,
          (mem_sdiff.mp (mem_private_lows hp).1).2⟩
      exact no (r.mate_private bl hu ((mem_bipartiteAbove (OrdinaryPrivateAt G J)).mpr
        ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,vh⟩,hv.1⟩,hv⟩))
    omega
  omega

#print axioms mate_data
#print axioms NineRow.mate_bound
#print axioms NineRow.mate_private
#print axioms NineRow.low_mate_bound
end Erdos151.Order67.TenSlack
