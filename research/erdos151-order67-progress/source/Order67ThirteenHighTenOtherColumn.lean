import Order67ThirteenHighTenSevenNarrow

/-! The eight-high centre and six pivot contacts leave at most one excess elsewhere. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open ElevenSlack (excess crossLoss)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x u : Fin 67}

theorem other_column (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet T) (ts : T.card=10) (four : (T∩H).card=4)
    (xh : x∈H) (xt : x∈T) (gx : bareDegree G x=10) (dx : bareContacts G H x=8)
    (uh : u∈H) (ut : u∉T) (du : bareContacts G H u=2) (keep : 5≤bareContacts G T u) :
    ∀ w∈H \ T, w≠u → excess G T + (2-bareContacts G (T∩H) w) + bareContacts G T u ≤11 := by
  intro w hw ne
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ind
    (ordinary_local_of_maximum_independent ind (ts.trans ha.symm)) ts
  have b := cross_budget c hH ha cut ind
  unfold crossLoss at b
  have a := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨xt,xh⟩)
  have r := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨uh,ut⟩)
  have := ManyHigh.bare_row_cut (G:=G) (H:=H) x
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  have sub : ({u,w} : Finset (Fin 67))⊆H \ T := by
    intro y hy
    rcases mem_insert.mp hy with rfl|e
    · exact mem_sdiff.mpr ⟨uh,ut⟩
    · rw [mem_singleton.mp e]
      exact hw
  have pay := sum_le_sum_of_subset (f:=bareContacts G (T \ H)) sub
  rw [sum_insert (by simp [ne.symm]),sum_singleton] at pay
  have short := single_le_sum (s:=H \ T) (f:=fun z => 2-bareContacts G T z) (fun _ _ => Nat.zero_le _) hw
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) w
  omega

#print axioms other_column
end Erdos151.Order67.TenSlack
