import Order67ThirteenHighTenGrade21Selected
import Order67ThirteenHighTenGrade21End

/-! With at most sixteen high incidences the thin profile cannot pay bonus 21. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint EightExterior
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

theorem six_excess_impossible {G : Graph} {H : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=8)
    (he : bareHighExcess G H (bareRow G x)≤6) :
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let l := fun y => ordinaryContacts G (lows H) y-purity G y
    (∀ v∈P,rowOK (d v) (bareDegree G v) (l v) false false=true) →
    (∃ u∈P,d u=2 ∧ bareDegree G u=7 ∧ 8≤l u) → False := by
  intro P d l row trig
  have pc : P.card=8 := dx
  obtain ⟨u,up,du,gu,lu⟩ := trig
  obtain ⟨uh,xu⟩ := mem_filter.mp up
  obtain ⟨T,ti,ts,four,sub,keep⟩ := seven_exchange c ha du gu (lu.trans (Nat.sub_le _ _))
  have xt := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,bare_symm xu⟩,xh⟩)
  have ut : u∉T := fun h => ti xt h xu.1.ne xu.1
  let K := T∩H
  have xk : x∈K := mem_inter.mpr ⟨xt,xh⟩
  have outside : P⊆univ \ T := by
    intro y hy
    have a := (mem_filter.mp hy).2.1
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => ti xt h a.ne a⟩
  have kp : K⊆H \ P := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2,
    fun h => (mem_sdiff.mp (outside h)).2 (mem_inter.mp hy).1⟩
  have sz := card_sdiff_add_card_eq_card (show P⊆H from filter_subset _ _)
  have rem := card_sdiff_add_card_eq_card kp
  have one : ((H \ P) \ K).card=1 := by change K.card=4 at four; omega
  obtain ⟨w,we⟩ := card_eq_one.mp one
  have wm : w∈(H \ P) \ K := by rw [we]; simp
  have cov : H \ P=insert w K := by
    rw [←singleton_union,←we,sdiff_union_of_subset kp]
  have pi : G.IsIndepSet P := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show P⊆bareRow G x from fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  obtain ⟨lb,ub⟩ := selected_grade_bounds c hH ha cut ti ts four xh xt gx
  have x4 : 4≤ElevenSlack.excess G T := by
    have a := single_le_sum (s:=univ \ T) (f:=fun v => bareContacts G T v-2)
      (fun _ _ => Nat.zero_le _) (outside up)
    unfold ElevenSlack.excess
    omega
  have budget (v) (hv : v∈K.erase x) : 2*bareDegree G v≤15+bareContacts G H v := by
    have := grade_budget c hH ha cut (mem_inter.mp (mem_erase.mp hv).2).2
    have := ManyHigh.bare_row_cut (G:=G) (H:=H) v
    omega
  obtain ⟨eq,star⟩ := selected_star (show P=H.filter (Bare G x) from rfl) dx xh he cov xk four
    (ti.mono (show K⊆T from inter_subset_left)) x4 lb ub budget
  exact star_end c hH ha cut xh (show P=H.filter (Bare G x) from rfl) pi outside cov
    (show K⊆T from inter_subset_left) xk up gu du sub rfl keep eq star
    (fun v hv dv => ((trigger_ok (row v hv)).2 dv.le).1)

#print axioms six_excess_impossible
end Erdos151.Order67.TenSlack
