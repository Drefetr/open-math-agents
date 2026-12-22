import Order67ThirteenHighTenTriggerPoint
import Order67ThirteenHighTenGrade22End
import Order67ThirteenHighTenGrade22Tight
import Order67ThirteenHighTenTightColumns
import Order67ThirteenHighTenGrade22Thin

/-! With at most seventeen high incidences the thin profile cannot pay bonus 22. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint EightExterior
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

theorem thin_exchange_impossible {G : Graph} {H : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=8)
    (he : bareHighExcess G H (bareRow G x)≤7) :
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let l := fun y => ordinaryContacts G (lows H) y-purity G y
    (∑ v∈P,d v)≤17 → 22≤(∑ v∈P,(bareDegree G v-5)) → 60≤(∑ v∈P,l v) →
    (∀ v∈P,rowOK (d v) (bareDegree G v) (l v) false false=true) → (∀ v∈P,d v≤3) → False := by
  intro P d l hD hB hL row thin
  have pc : P.card=8 := dx
  obtain ⟨many,few,u,up,du,gu,lu⟩ := grade22_thin_data pc hD hB hL row thin
  obtain ⟨uh,xu⟩ := mem_filter.mp up
  obtain ⟨T,ti,ts,four,sub,keep⟩ := seven_exchange c ha du gu (lu.trans (Nat.sub_le _ _))
  have xt := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,bare_symm xu⟩,xh⟩)
  have ut : u∉T := fun h => ti xt h xu.1.ne xu.1
  have lim := narrow c hH ha cut ti ts four xh xt gx dx uh ut du keep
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
  let Q := P.filter fun v => d v=3
  have uq : u∉Q := fun h => by have := (mem_filter.mp h).2; omega
  obtain ⟨lb,ub⟩ := selected_grade_bounds c hH ha cut ti ts four xh xt gx
  obtain ⟨k,cn,tn,_,ds,gs,dt⟩ := grade22_thin_tight_physical (show P=H.filter (Bare G x) from rfl)
    pc pi (show Q⊆P from filter_subset _ _) many (fun v hv => (mem_filter.mp hv).2) up uq outside
    (show K⊆T from inter_subset_left) ti four xk (mem_sdiff.mp wm).2 cov keep lim hD lb ub
  have cols := tight_columns hH dx he dt
  have lo (v) (hv : v∈K.erase x) : 2≤d v := by
    obtain ⟨vh,vp⟩ := mem_sdiff.mp (kp (mem_erase.mp hv).2)
    exact (cols v vh vp).trans (card_le_card (filter_subset_filter _ (show P⊆H from filter_subset _ _)))
  have sel := selected_grade_eq c hH ha cut ti ts four xh xt gx ds gs lo
  apply thin_end c hH ha cut (show P=H.filter (Bare G x) from rfl) xk (mem_sdiff.mp wm).2 cov cn tn sel cols thin _ _ few
  · intro v hv dv
    exact ((trigger_ok (row v hv)).2 dv.le).1
  · intro v hv dv
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one] at k
    have eq := eq_of_subset_of_card_le (filter_subset (fun q => Bare G q w) Q) k.ge
    have m : v∈Q.filter (fun q => Bare G q w) := by rw [eq]; exact mem_filter.mpr ⟨hv,dv⟩
    exact (mem_filter.mp m).2

#print axioms thin_exchange_impossible
end Erdos151.Order67.TenSlack
