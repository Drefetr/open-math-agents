import Order67ThirteenHighTenExteriorTwentyFour
import Order67NineAnchorVerifiedFloor

/-! Two independent marked lows force an exchange at a grade-seven row. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}

theorem seven_seed (c : ManyHigh.Context G H) (hd : bareContacts G H u=2)
    (hg : bareDegree G u=7) (hl : 8≤ordinaryContacts G (lows H) u) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card=9 ∧ (J∩H).card=2 ∧ bareRow G u⊆J := by
  let A := bareRow G u
  let M := (lows H).filter (G.Adj u)
  have mc : 8≤M.card := hl
  have ac : A.card=7 := (TwelveHighUpper.bare_row_card u).trans hg
  have cut := bare_row_cut (G:=G) (H:=H) u
  have pc : (A∩H).card=2 := cut.2.trans hd
  have part := card_sdiff_add_card_inter A H
  have sub : M∩A ⊆ A \ H := by
    intro y hy
    obtain ⟨m,a⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨a,(mem_sdiff.mp (mem_filter.mp m).1).2⟩
  have big : 3≤(M \ A).card := by
    have := card_le_card sub
    have := card_sdiff_add_card_inter M A
    omega
  obtain ⟨x,hx,y,hy,ne,no⟩ : ∃ x∈M \ A, ∃ y∈M \ A, x≠y ∧ ¬G.Adj x y := by
    by_contra! all
    obtain ⟨T,st,ts⟩ := exists_subset_card_eq big
    have cl : G.IsNClique 3 T := ⟨fun a ha b hb ab => all a (st ha) b (st hb) ab,ts⟩
    exact c.fourFree _ (cl.insert (a:=u) (fun z hz => (mem_filter.mp (mem_sdiff.mp (st hz)).1).2))
  have miss (z) (hz : z∈M \ A) (v) (hv : v∈A) : ¬G.Adj z v := fun zv =>
    (mem_filter.mp hv).2.2 ⟨z,(mem_filter.mp (mem_sdiff.mp hz).1).2.symm,zv⟩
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
  · rw [card_insert_of_notMem (by simp [ya,ne.symm]),card_insert_of_notMem xa,ac]
  · have eq : insert y (insert x A)∩H=A∩H := by
      ext z
      simp only [mem_inter,mem_insert]
      grind
    rw [eq,pc]

#print axioms seven_seed
end Erdos151.Order67.TenSlack
