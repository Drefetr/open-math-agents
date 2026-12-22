import Order67ThirteenHighTenNineBalance
import Order67ThirteenHighTenNineOdd

/-! The exceptional anchor has five high contacts. The other four anchors are pure. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

def PairPure (G : Graph) (H J : Finset (Fin 67)) : Prop :=
  ∀ a∈J∩H,∀ b∈J∩H,a≠b → PureAt G a ∨ PureAt G b

theorem NineRow.pair_pure (r : NineRow G H J x) (hH : H.card=13) (cut : SixSpokesAboveEight G)
    (high : ∀ z∈H,5≤bareDegree G z) (rows : PrivateDegreeRows G H) (dx : bareContacts G H x=3) :
    PairPure G H J := by
  obtain ⟨_,_,tight⟩ := r.balance hH cut rows dx
  obtain ⟨a,aj,ga,_,odd,nine⟩ := r.odd hH cut rows dx
  have val := tight a aj
  have two := (rows a (mem_inter.mp aj).2 (by omega)).2.2.2.1 (by omega) val
  have sa := bare_row_cut (G:=G) (H:=H) a
  have da : bareContacts G H a=5 := by
    by_contra ne
    have h := thin_high_low_score r.ctx r.rank (x:=a) (by omega) (by omega) (by omega) (by omega)
    have np : ¬PureAt G a := by
      intro p
      rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes p] at val
      omega
    rw [show purity G a=0 from by simp [purity,np]] at h
    omega
  let T := (J∩H).erase a
  have size : T.card=4 := by unfold T; rw [card_erase_of_mem aj,r.width]
  have cap (z) (hz : z∈T) : spokes G H z≤6 := by
    have := grade_budget r.ctx hH r.rank cut (mem_inter.mp (mem_erase.mp hz).2).2
    have := nine z hz
    omega
  have s := (r.mark_spokes hH cut dx).2
  have er : (∑ z∈T,spokes G H z)+spokes G H a=∑ z∈J∩H,spokes G H z :=
    sum_erase_add _ _ aj
  have all := EightExterior.score_at_member T _ _ 0 cap (by rw [sum_const,smul_eq_mul,size]; omega)
  have rest (z) (hz : z∈J∩H) (ne : z≠a) : PureAt G z := by
    have m := mem_erase.mpr ⟨ne,hz⟩
    have := all z m
    have := bare_row_cut (G:=G) (H:=H) z
    have nz := nine z m
    exact grade_nine_pure_of_at_most_three_high_bare_contacts r.ctx r.rank high nz (by omega)
  intro u uj v vj uv
  by_cases ua : u=a
  · exact Or.inr (rest v vj (fun h => uv (ua.trans h.symm)))
  exact Or.inl (rest u uj ua)

#print axioms NineRow.pair_pure
end Erdos151.Order67.TenSlack
