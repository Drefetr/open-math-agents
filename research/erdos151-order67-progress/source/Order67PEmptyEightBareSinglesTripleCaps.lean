import Order67PEmptyEightBareSinglesTriples

/-! Two retained leaves rule out any third contact in a capped terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem two_retained_contacts_exclude_third
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {x u v w : Fin 67}
    (hu : u ∈ J) (hv : v ∈ J) (hw : w ∈ J)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hxu : Bare G x u) (hxv : Bare G x v)
    (hCap : bareContacts G J x ≤ 2) : ¬Bare G x w := by
  intro hxw
  have hSub : ({u,v,w} : Finset (Fin 67)) ⊆ J.filter (Bare G x) :=
    insert_subset (mem_filter.mpr ⟨hu,hxu⟩)
      (insert_subset (mem_filter.mpr ⟨hv,hxv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,hxw⟩)))
  have hh := card_le_card hSub
  rw [card_insert_of_notMem (by simp [huv,huw]),card_pair hvw] at hh
  change 2 + 1 ≤ bareContacts G J x at hh
  omega

#print axioms two_retained_contacts_exclude_third
end Erdos151.Order67.ThirteenHighThirteen

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

theorem triple_contacts_exclude_single_selected
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {x u v w y : Fin 67}
    {p q r s : Fin 67}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hUV : u ≠ v) (hUW : u ≠ w) (hVW : v ≠ w)
    (hUY : u ≠ y) (hVY : v ≠ y) (hWY : w ≠ y)
    (hu : p ≠ s → u ∈ J) (hv : q ≠ s → v ∈ J) (hw : r ≠ s → w ∈ J)
    (hy : y ∈ J) (hxu : Bare G x u) (hxv : Bare G x v) (hxw : Bare G x w)
    (hCap : bareContacts G J x ≤ 2) : ¬Bare G x y := by
  by_cases hp : p = s
  · subst s
    exact two_retained_contacts_exclude_third (hv hpq.symm) (hw hpr.symm) hy hVW hVY hWY hxv hxw hCap
  by_cases hq : q = s
  · subst s
    exact two_retained_contacts_exclude_third (hu hpq) (hw hqr.symm) hy hUW hUY hWY hxu hxw hCap
  exact two_retained_contacts_exclude_third (hu hp) (hv hq) hy hUV hUY hVY hxu hxv hCap

#print axioms triple_contacts_exclude_single_selected
end Erdos151.Order67.ThirteenHighThirteen
