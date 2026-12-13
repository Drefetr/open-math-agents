import Order67ThirteenHighTenCrossBudget
import Order67NineAnchorVerifiedFloor

/-! At a five-high grade-ten centre every low outside the row still meets it after a high is removed. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (effective)
open ElevenSlack (crossLoss excess)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x y : Fin 67}

theorem four_miss (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=10)
    (four : (J∩H).card=4) (xh : x∈H) (yh : y∈H) (xy : x≠y)
    (xt : x∉J) (yt : y∉J) (seen : 9≤bareContacts G J x)
    (miss : bareContacts G (J∩H) y=0) : False := by
  have floor : 63≤effective G J := effective_floor_at_local_ten c.fourFree c.no14 ind
    (ordinary_local_of_maximum_independent ind (size.trans ha.symm)) size
  have b := cross_budget c hH ha cut ind
  unfold crossLoss excess at b
  have a := single_le_sum (s:=univ \ J) (f:=fun v => bareContacts G J v-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,xt⟩)
  have pair : ({x,y} : Finset (Fin 67))⊆H \ J := insert_subset
    (mem_sdiff.mpr ⟨xh,xt⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨yh,yt⟩))
  have r := sum_le_sum_of_subset (f:=bareContacts G (J \ H)) pair
  rw [sum_insert (by simp [xy]),sum_singleton] at r
  have q := single_le_sum (s:=H \ J) (f:=fun v => 2-bareContacts G J v)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨yh,yt⟩)
  have hx := bareContacts_partition (G:=G) (I:=J) (H:=H) x
  have hy := bareContacts_partition (G:=G) (I:=J) (H:=H) y
  have cap : bareContacts G (J∩H) x≤4 := (card_le_card (filter_subset _ _)).trans_eq four
  omega

theorem five_private (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10)
    (dx : bareContacts G H x=5) (yh : y∈H) (xy : Bare G x y) :
    ∀ z∉H, z∉bareRow G x → ∃ v∈(bareRow G x).erase y, G.Adj z v := by
  intro z zh zo
  by_contra! no
  let A := bareRow G x
  let T := insert z (A.erase y)
  have ai : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have ya : y∈A := mem_filter.mpr ⟨mem_univ _,xy⟩
  have ti : G.IsIndepSet T := indep_insert_of_misses (ai.mono (show A.erase y⊆A from erase_subset _ _)) no
  have ac : A.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have es : (A.erase y).card=9 := by rw [card_erase_of_mem ya,ac]
  have ts : T.card=10 := by
    unfold T
    rw [card_insert_of_notMem (fun h => zo (mem_erase.mp h).2),es]
  have eq : T∩H=(A∩H).erase y := by
    ext v
    simp only [T,mem_inter,mem_insert,mem_erase]
    grind
  have pc : (A∩H).card=5 := (bare_row_cut (G:=G) (H:=H) x).2.trans dx
  have four : (T∩H).card=4 := by rw [eq,card_erase_of_mem (mem_inter.mpr ⟨ya,yh⟩),pc]
  have xt : x∉T := by
    intro h
    rcases mem_insert.mp h with e|m
    · exact zh (e ▸ xh)
    · exact (mem_filter.mp (mem_erase.mp m).2).2.1.ne rfl
  have yt : y∉T := by
    intro h
    rcases mem_insert.mp h with e|m
    · exact zh (e ▸ yh)
    · exact (mem_erase.mp m).1 rfl
  apply four_miss c hH ha cut ti ts four xh yh xy.1.ne xt yt
  · rw [←es]
    exact card_le_card fun v hv => mem_filter.mpr ⟨mem_insert_of_mem hv,(mem_filter.mp (mem_erase.mp hv).2).2⟩
  · rw [eq]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨m,b⟩ := mem_filter.mp hv
    exact ai ya (mem_inter.mp (mem_erase.mp m).2).1 b.1.ne b.1

#print axioms four_miss
#print axioms five_private
end Erdos151.Order67.TenSlack
