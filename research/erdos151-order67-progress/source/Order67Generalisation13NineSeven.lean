import Order67Generalisation13OriginalDeficit

namespace Erdos151.Order67.G13
open Finset SimpleGraph ElevenHighThirteen
open scoped Classical

theorem nine_seven_needs_ten {G : Graph} (hG : G.CliqueFree 4)
    (hn : ∀ T, Safe G T → T.card≤13) {H : Finset (Fin 67)}
    (low : ∀ z∉H, bareDegree G z≤5) {v : Fin 67}
    (grade : bareDegree G v=9) (many : 7 ≤ spokes G H v) :
    ∃ z∈H, Bare G v z ∧ 10≤bareDegree G z := by
  classical
  by_contra! no
  let P := univ.filter (Bare G v)
  let L := (lows H).filter (Bare G v)
  have sub : L⊆P := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  let f (y : Fin 67) := 13-bareDegree G y
  have lo := sum_le_sum (s:=L) (f:=fun _ => 8) (g:=f) (fun y hy => by
    have hl := low y (mem_sdiff.mp (mem_filter.mp hy).1).2
    dsimp [f]
    omega)
  have rest := sum_le_sum (s:=P \ L) (f:=fun _ => 4) (g:=f) (fun y hy => by
    have hb := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have yh : y∈H := by
      by_contra miss
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,miss⟩,hb⟩)
    have := no y yh hb
    dsimp [f]
    omega)
  have split := sum_sdiff sub (f:=f)
  have cards := card_sdiff_add_card_eq_card sub
  have total : (∑ y∈P,f y)≤63 := original_bare_deficit hG hn v (by omega)
  simp only [sum_const,smul_eq_mul] at lo rest
  change P.card=9 at grade
  change 7≤L.card at many
  omega

#print axioms nine_seven_needs_ten
end Erdos151.Order67.G13
