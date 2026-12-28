import NestedCore

namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralAllowance Erdos151.Adaptive Order27 Component
open scoped Classical
noncomputable section

variable {n p : ℕ} {G : SimpleGraph (Fin n)} {x z : Fin n} {T P : Finset (Fin n)}

theorem volume_mono (F : SimpleGraph (Fin n)) {B W : Finset (Fin n)} (sub : B ⊆ W) :
    mass F B ≤ mass F W :=
  (sum_le_sum (s:=B) fun y _ => into_mono F sub y).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => into_nonneg ..))

theorem marked_link (h4 : G.CliqueFree 4) (xa : x ∈ activeSet G) :
    16 ≤ mass (markedGraph G) (link G x) := by
  rw [← root_live] at xa
  obtain ⟨Q,w,sp,u,e⟩ := (mem_filter.mp xa).2
  have sub : Q.neighborFinset x ⊆ link G x := by
    intro i hi
    have edge := (mem_neighborFinset _ _ _).mp hi
    exact mem_filter.mpr ⟨by rw [← root_live]; exact mem_filter.mpr ⟨mem_univ _,Q,w,sp,x,edge.symm⟩,w.1 edge⟩
  have lo := minimum (h4.anti (show Q ≤ G from fun _ _ e => (w.1 e).1)) w.2 (member e)
  apply le_trans _ (volume_mono (markedGraph G) sub)
  apply le_trans _ (mass_mono_graph w.1 (Q.neighborFinset x))
  have row (y) (hy : y ∈ Q.neighborFinset x) : (2:ℤ) ≤ into Q (Q.neighborFinset x) y := by
    rw [into_card]
    exact_mod_cast two_link w.2 x y hy
  have s := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree] at s
  exact le_trans (by omega) s

theorem joined_mass (F : SimpleGraph (Fin n)) {B W : Finset (Fin n)} (h : Disjoint B W) :
    mass F (B ∪ W) = mass F B + mass F W + 2 * (∑ z ∈ W, into F B z) := by
  rw [mass_partition F (show B ⊆ B ∪ W from subset_union_left),parts h,transfer F W B]
  rfl

theorem large_volume (h4 : G.CliqueFree 4) (xa : x ∈ activeSet G)
    (hp : 1 ≤ p) (lp : p ≤ 3) (h : Stuck G x p)
    (sub : T ⊆ link G x) (eq : T.card = p) (ind : G.IsIndepSet (T : Set (Fin n))) :
    let q : ℤ := (cutRow G x).q
    176+2*q+16*(q-p)+16 ≤ exc (J G)+8*(supportSize G:ℤ) := by
  let F := markedGraph G
  let W := link G x
  let B := core G x
  have total : exc (J G) = mass F (activeSet G) - 8*(supportSize G:ℤ) := by
    rw [← energy_root,energy_sum,root_live,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold mass
    rw [mul_comm (8:ℤ)]
    rfl
  have inc : B ∪ W ⊆ (activeSet G).erase x := by
    intro y hy
    rcases mem_union.mp hy with a|a
    · exact mem_erase.mpr ⟨(mem_outer.mp (mem_inter.mp a).1).2.1.symm,(mem_inter.mp a).2⟩
    exact mem_erase.mpr ⟨(link_near _ a).ne.symm,(mem_filter.mp a).1⟩
  have free : mass F T = 0 := by
    apply sum_eq_zero
    intro y hy
    apply sum_eq_zero
    intro z hz
    have nn : ¬ F.Adj y z := fun e => ind hy hz e.1.ne e.1
    simp [incidence,nn]
  have big := (h T sub eq ind).1
  rw [joined_mass _ (separate.mono_right sub),free] at big
  have more := volume_mono F inc
  rw [joined_mass _ separate] at more
  have add := sum_sdiff sub (f:=into F B)
  have bound := sum_le_sum (s:=W \ T) (fun z hz => inside h4 xa hp lp h (mem_sdiff.mp hz).1)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),link_card,eq] at bound
  have size := mass_erase F xa
  rw [into_card,show ((activeSet G).filter (F.Adj x)).card = (cutRow G x).q from rfl] at size
  have heavy := marked_link h4 xa
  dsimp only [W,B,F] at *
  omega

#print axioms large_volume
end
end Erdos151.Cap21.Nested
