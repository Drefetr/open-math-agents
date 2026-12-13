import Order67ThirteenHighTenSevenNarrow
import Order67NineAnchorVerifiedFloor

/-! High ordinary low counts force a ten retaining the entire pivot row. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}

theorem four_seed (c : ManyHigh.Context G H) (hd : bareContacts G H u=4)
    (caseU : (bareDegree G u=8 ∧ 7≤ordinaryContacts G (lows H) u) ∨
      (bareDegree G u=9 ∧ 6≤ordinaryContacts G (lows H) u)) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card=10 ∧ (J∩H).card=4 ∧ bareRow G u⊆J := by
  let A := bareRow G u
  let M := (lows H).filter (G.Adj u)
  change (bareDegree G u=8 ∧ 7≤M.card) ∨ (bareDegree G u=9 ∧ 6≤M.card) at caseU
  have ac : A.card=bareDegree G u := TwelveHighUpper.bare_row_card u
  have cut := bare_row_cut (G:=G) (H:=H) u
  have pc : (A∩H).card=4 := cut.2.trans hd
  have part := card_sdiff_add_card_inter A H
  have sub : M∩A ⊆ A \ H := by
    intro y hy
    obtain ⟨m,a⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨a,(mem_sdiff.mp (mem_filter.mp m).1).2⟩
  have miss (z) (hz : z∈M \ A) (v) (hv : v∈A) : ¬G.Adj z v := fun zv =>
    (mem_filter.mp hv).2.2 ⟨z,(mem_filter.mp (mem_sdiff.mp hz).1).2.symm,zv⟩
  by_cases hg9 : bareDegree G u=9
  · have big : 0<(M \ A).card := by
      have := card_le_card sub
      have := card_sdiff_add_card_inter M A
      omega
    obtain ⟨x,hx⟩ := card_pos.mp big
    have xi := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u) (miss x hx)
    have xa := (mem_sdiff.mp hx).2
    have xh := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).2
    refine ⟨insert x A,xi,?_,?_,fun z hz => mem_insert_of_mem hz⟩
    · rw [card_insert_of_notMem xa,ac,hg9]
    · have eq : insert x A∩H=A∩H := by ext z; simp only [mem_inter,mem_insert]; grind
      rw [eq,pc]
  have hg : bareDegree G u=8 := by omega
  have big : 3≤(M \ A).card := by
    have := card_le_card sub
    have := card_sdiff_add_card_inter M A
    omega
  obtain ⟨x,hx,y,hy,ne,no⟩ : ∃ x∈M \ A, ∃ y∈M \ A, x≠y ∧ ¬G.Adj x y := by
    by_contra! all
    obtain ⟨T,st,ts⟩ := exists_subset_card_eq big
    have cl : G.IsNClique 3 T := ⟨fun a ha b hb ab => all a (st ha) b (st hb) ab,ts⟩
    exact c.fourFree _ (cl.insert (a:=u) (fun z hz => (mem_filter.mp (mem_sdiff.mp (st hz)).1).2))
  have xi := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u) (miss x hx)
  have yi := indep_insert_of_misses xi (x:=y) (by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact fun h => no h.symm
    · exact miss y hy z m)
  have xa := (mem_sdiff.mp hx).2
  have ya := (mem_sdiff.mp hy).2
  have xh := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).2
  have yh := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hy).1).1).2
  refine ⟨insert y (insert x A),yi,?_,?_,fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)⟩
  · rw [card_insert_of_notMem (by simp [ya,ne.symm]),card_insert_of_notMem xa,ac,hg]
  · have eq : insert y (insert x A)∩H=A∩H := by
      ext z
      simp only [mem_inter,mem_insert]
      grind
    rw [eq,pc]

theorem four_cap {x : Fin 67} (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=8)
    (uh : u∈H) (xu : Bare G x u) (du : bareContacts G H u=4)
    (caseU : (bareDegree G u=8 ∧ 7≤ordinaryContacts G (lows H) u) ∨
      (bareDegree G u=9 ∧ 6≤ordinaryContacts G (lows H) u)) : False := by
  obtain ⟨T,ti,ts,four,sub⟩ := four_seed c du caseU
  have xt := sub (mem_filter.mpr ⟨mem_univ x,bare_symm xu⟩)
  have ut : u∉T := fun h => ti xt h xu.1.ne xu.1
  have keep : 8≤bareContacts G T u := by
    have ac := TwelveHighUpper.bare_row_card u (G:=G)
    have le : (bareRow G u).card≤bareContacts G T u := card_le_card
      fun v hv => mem_filter.mpr ⟨sub hv,(mem_filter.mp hv).2⟩
    omega
  have a := single_le_sum (s:=univ \ T) (f:=fun y => bareContacts G T y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,ut⟩)
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ti
    (ordinary_local_of_maximum_independent ti (ts.trans ha.symm)) ts
  have b := cross_budget c hH ha cut ti
  unfold ElevenSlack.crossLoss ElevenSlack.excess at b
  have r := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨xt,xh⟩)
  have q := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨uh,ut⟩)
  have := bare_row_cut (G:=G) (H:=H) x
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  omega

#print axioms four_seed
#print axioms four_cap
end Erdos151.Order67.TenSlack
