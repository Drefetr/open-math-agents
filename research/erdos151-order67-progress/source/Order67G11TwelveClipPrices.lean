import Order67G11TwelveClipBase
import Order67G11ElevenRootPrice

/-! At a marked neighbour y of z, each vertex in a known common
neighbourhood consumes a distinct position in the link at y. The
same witness family gives the lower bound after summing the prices. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical
open Generalisation12.Luna

variable {G : SimpleGraph (Fin 67)} {z y : Fin 67}
abbrev Family (G : SimpleGraph (Fin 67)) := ∀ v, SharedRoot G v 13

noncomputable def price (G : SimpleGraph (Fin 67)) (X : Family G) (z y : Fin 67) : Nat :=
  if Bare G z y then 2*(bareDegree G y-1) else markedPrice G X y z

theorem price_lower (X : Family G) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13) (d : G.degree z = 13) :
    186 ≤ ∑ y ∈ G.neighborFinset z, price G X z y := by
  have p := original_partition G z
  have h := (strongContactFloor_le_lambdaSum G z h4 cap).trans (low_price_bound G X z)
  rw [d] at p h
  have eq : strongContactFloor 13 (bareDegree G z) = 186 := by
    have each : ∀ i ∈ List.range 14, strongContactFloor 13 i = 186 := by decide +kernel
    exact each _ (List.mem_range.mpr (by omega))
  rw [eq] at h
  apply h.trans_eq
  have b : (G.neighborFinset z).filter (Bare G z) = univ.filter (Bare G z) := by
    ext u
    simp only [mem_filter,mem_neighborFinset,mem_univ,true_and]
    exact and_iff_right_of_imp fun hu => hu.1
  have m : (G.neighborFinset z).filter (fun u => ¬ Bare G z u) = markedNbrs G z := by
    ext u; simp [markedNbrs]
  rw [← b,← m,mul_sum,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ba : Bare G z a <;> simp [price,ba]

theorem priced_mark (X : Family G) (hd : G.degree y ≤ 13)
    (e : G.Adj z y) {T : Finset (Fin 67)} (ne : T.Nonempty)
    (first : ∀ q ∈ T, G.Adj z q) (second : ∀ q ∈ T, G.Adj y q) :
    price G X z y + T.card ≤ 12 + bareDegree G y := by
  obtain ⟨w,hw⟩ := ne
  have no : ¬ Bare G z y := fun b => b.2 ⟨w,(first w hw).symm,(second w hw).symm⟩
  have hz := low_marked_flip G (v := z) (y := y) (mem_filter.mpr ⟨mem_univ _,e,no⟩)
  let a : {v // v ∈ markedNbrs G y} := ⟨z,hz⟩
  have inside (q) (hq : q ∈ T) : q ∈ markedNbrs G y :=
    mem_filter.mpr ⟨mem_univ _,second q hq,fun b => b.2 ⟨z,e,first q hq⟩⟩
  have sub : T ⊆ ((X y).link.neighborFinset a).image Subtype.val := by
    intro q hq
    exact mem_image.mpr ⟨⟨q,inside q hq⟩,((X y).link.mem_neighborFinset _ _).mpr
      ((X y).extendsG a ⟨q,inside q hq⟩ (first q hq)),rfl⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [card_neighborFinset_eq_degree] at bound
  have ub := card_le_card (show insert z T ⊆ markedNbrs G y from insert_subset hz inside)
  rw [card_insert_of_notMem (fun h => G.irrefl (first z h))] at ub
  have := original_partition G y
  rw [price, if_neg no, markedPrice, dif_pos hz]
  change T.card ≤ (X y).link.degree ⟨z,hz⟩ at bound
  omega

theorem low_price (X : Family G) (hd : ∀ i, G.degree i ≤ 13)
    (e : G.Adj z y) (low : bareDegree G y ≤ 5) :
    price G X z y + (if Bare G z y then 8 else 0) ≤ 16 := by
  by_cases b : Bare G z y
  · rw [price,if_pos b,if_pos b]
    omega
  · have p := Eleven.mark_price X hd (z := z) (y := y) (mem_filter.mpr ⟨mem_univ _,e,b⟩)
    have no : y ∉ highSet G := fun h => (show ¬ 6 ≤ bareDegree G y by omega) (mem_filter.mp h).2
    simpa only [price,if_neg b,if_neg no,add_zero] using p

#print axioms priced_mark
end Erdos151.Order67.G11.PureAnchor.TwelveClip
