import Order67ThirteenHighTenOtherColumn

/-! A large column either avoids the omitted vertex or forces a shortage there. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenSlack (excess)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x u : Fin 67}

theorem six_columns (hH : H.card=13) (ind : G.IsIndepSet T) (four : (T∩H).card=4)
    (xt : x∈T) (dx : bareContacts G H x=8)
    (up : Bare G x u) (uh : u∈H) (du : bareContacts G H u=2)
    (keep : 5≤bareContacts G T u)
    (lim : ∀ w∈H \ T, w≠u → excess G T + (2-bareContacts G (T∩H) w) + bareContacts G T u ≤11) :
    (∑ v∈H.filter (Bare G x), (bareContacts G H v-3))≤2 := by
  let P := H.filter (Bare G x)
  let K := T∩H
  have pc : P.card=8 := dx
  have sub : P⊆univ \ T := by
    intro y hy
    have a := (mem_filter.mp hy).2.1
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => ind xt h a.ne a⟩
  have ph : P⊆H := filter_subset _ _
  have kh : K⊆H := inter_subset_right
  have dis : Disjoint P K := disjoint_left.mpr fun y hy hk =>
    (mem_sdiff.mp (sub hy)).2 (mem_inter.mp hk).1
  have cov : P∪K⊆H := union_subset ph kh
  have sz := card_sdiff_add_card_eq_card cov
  rw [card_union_of_disjoint dis,pc,show K.card=4 from four] at sz
  have pi : G.IsIndepSet P := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show P⊆ManyHigh.bareRow G x from fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have pt (v) (hv : v∈P) : bareContacts G H v-3 ≤ bareContacts G T v-2 := by
    have incl : H.filter (Bare G v) ⊆ T.filter (Bare G v) ∪ (H \ (P∪K)) := by
      intro z hz
      obtain ⟨zh,a⟩ := mem_filter.mp hz
      by_cases zt : z∈T
      · exact mem_union_left _ (mem_filter.mpr ⟨zt,a⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨zh,?_⟩)
      intro h
      rcases mem_union.mp h with p|k
      · exact pi hv p a.1.ne a.1
      · exact zt (mem_inter.mp k).1
    have := (card_le_card incl).trans (card_union_le _ _)
    unfold bareContacts
    omega
  have pu : u∈P := mem_filter.mpr ⟨uh,up⟩
  have total := sum_le_sum_of_subset (f:=fun v => bareContacts G T v-2) sub
  have one : (H \ (P∪K)).card=1 := by omega
  obtain ⟨w,we⟩ := card_eq_one.mp one
  have wm : w∈H \ (P∪K) := by rw [we]; simp
  obtain ⟨wh,out⟩ := mem_sdiff.mp wm
  have wt : w∉T := fun h => out (mem_union_right _ (mem_inter.mpr ⟨h,wh⟩))
  have wu : w≠u := by rintro rfl; exact out (mem_union_left _ pu)
  have budget := lim w (mem_sdiff.mpr ⟨wh,wt⟩) wu
  unfold excess at budget
  rw [←sum_erase_add _ (fun v => bareContacts G T v-2) pu] at total
  change (∑ v∈P, (bareContacts G H v-3))≤2
  rw [←sum_erase_add _ _ pu,du]
  by_contra! many
  have small := sum_le_sum (s:=P.erase u) (fun v hv => pt v (mem_erase.mp hv).2)
  have two : 2≤bareContacts G K w := by change 2≤bareContacts G (T∩H) w; omega
  obtain ⟨v,hv,big⟩ : ∃ v∈P.erase u, 4≤bareContacts G H v := by
    by_contra! no
    have z := sum_eq_zero (s:=P.erase u) (f:=fun v => bareContacts G H v-3)
      (fun v hv => by have := no v hv; omega)
    omega
  have vp := (mem_erase.mp hv).2
  have no : ¬Bare G v w := by
    intro vw
    have disj : Disjoint (H.filter (Bare G v)) (K.filter (Bare G w)) :=
      disjoint_left.mpr fun y hy hz => vw.2 ⟨y,(mem_filter.mp hy).2.1.symm,(mem_filter.mp hz).2.1.symm⟩
    have both : H.filter (Bare G v) ∪ K.filter (Bare G w) ⊆ H \ P := by
      intro y hy
      rcases mem_union.mp hy with p|k
      · obtain ⟨yh,b⟩ := mem_filter.mp p
        exact mem_sdiff.mpr ⟨yh,fun yp => pi vp yp b.1.ne b.1⟩
      · have yk := (mem_filter.mp k).1
        exact mem_sdiff.mpr ⟨kh yk,fun yp => disjoint_left.mp dis yp yk⟩
    have cnt := card_le_card both
    rw [card_union_of_disjoint disj] at cnt
    have := card_sdiff_add_card_eq_card ph
    unfold bareContacts at big two
    omega
  have bnd : bareContacts G H v≤bareContacts G T v := by
    apply card_le_card
    intro y hy
    obtain ⟨yh,b⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_,b⟩
    by_contra nt
    have yw : y∈H \ (P∪K) := by
      refine mem_sdiff.mpr ⟨yh,?_⟩
      intro q
      rcases mem_union.mp q with p|k
      · exact pi vp p b.1.ne b.1
      · exact nt (mem_inter.mp k).1
    rw [we,mem_singleton] at yw
    exact no (yw ▸ b)
  have strict := sum_lt_sum (s:=P.erase u) (f:=fun v => bareContacts G H v-3)
    (g:=fun v => bareContacts G T v-2) (fun v h => pt v (mem_erase.mp h).2)
    ⟨v,hv,by omega⟩
  omega

#print axioms six_columns
end Erdos151.Order67.TenSlack
