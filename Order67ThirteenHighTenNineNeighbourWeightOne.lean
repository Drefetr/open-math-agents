import Order67ThirteenHighTenNineNeighbourWeight

/-! A grade-ten root with nine high bare neighbours constrains all nine contact rows at once. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem nine_high_neighbourhood_weight {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hx10 : bareDegree G x = 10) (hx9 : bareContacts G H x = 9)
    (w : ℕ) (s : Fin 67 → ℕ) (hScore : ∀ y ∈ H.filter (Bare G x),
      w*(bareDegree G y-5)+ordinaryContacts G (lows H) y ≤ s y + purity G y) :
    let P := H.filter (Bare G x)
    let E := bareHighExcess G H (bareRow G x)
    7 ≤ E ∧ w*(14+E)+74 ≤ ∑ y ∈ P,s y := by
  intro P E
  let J := bareRow G x
  have h5 (v : Fin 67) (hv : v ∈ H) := (by decide : 5 ≤ 6).trans (hHigh v hv)
  obtain ⟨hxH,hPc,hJc,hPJ,hLc,hI,hLocal,hFloor,_,_,hRows⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P = J ∩ H at hPJ
  change P.card = 9 at hPc
  change J.card = 10 at hJc
  change (J \ H).card = 1 at hLc
  have hxOut : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,fun hx => (mem_filter.mp hx).2.1.ne rfl⟩
  have hAll (y : Fin 67) (hy : y ∈ J) : Bare G x y := (mem_filter.mp hy).2
  have hxB : bareContacts G J x = 10 := by
    change (J.filter (Bare G x)).card = 10
    rw [filter_eq_self.mpr hAll,hJc]
  have hxO : ordinaryContacts G J x = 10 := by
    change (J.filter (G.Adj x)).card = 10
    rw [filter_eq_self.mpr (fun y hy => (hAll y hy).1),hJc]
  have hxL : ordinaryContacts G (J \ H) x = 1 := by
    change ((J \ H).filter (G.Adj x)).card = 1
    rw [filter_eq_self.mpr (fun y hy => (hAll y (mem_sdiff.mp hy).1).1),hLc]
  have hxP : bareContacts G P x = 9 := by
    change (P.filter (Bare G x)).card = 9
    rw [filter_eq_self.mpr (fun y hy => (mem_filter.mp hy).2),hPc]
  have hW := (rooted_weighted_scores ctx hH h5 hI hLocal hxOut
    (show 5*J.card+13 ≤ effective G J by rw [hJc]; exact hFloor)
    hxB.ge hxO.ge hxL.ge w (fun y => w*(bareDegree G y-5)+G.degree y) s
    (fun y _ => Nat.le_add_right _ _) (fun y hy => by simpa using hScore y (show y ∈ P by rw [hPJ]; exact hy))).2
  rw [← hPJ,hxP,hPc,hJc] at hW
  change w*(13+E+(10-max 2 9))+15*9+108+1 ≤ (∑ y ∈ P,s y)+17*10 at hW
  have hxEx := single_le_sum (s := H \ J) (f := fun v => bareContacts G (J ∩ H) v-2)
    (fun _ _ => Nat.zero_le _) hxOut
  have hRoot : bareContacts G (J ∩ H) x = 9 := hPJ ▸ hxP
  rw [hRoot] at hxEx
  change 9-2 ≤ E at hxEx
  have ht : 13+E+(10-max 2 9) = 14+E := by omega
  rw [ht] at hW
  exact ⟨hxEx,by omega⟩

theorem nine_high_neighbourhood_weight_one {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hx10 : bareDegree G x = 10) (hx9 : bareContacts G H x = 9)
    (s : Fin 67 → ℕ) (hScore : ∀ y ∈ H.filter (Bare G x),
      (bareDegree G y-5)+ordinaryContacts G (lows H) y ≤ s y + purity G y) :
    let P := H.filter (Bare G x)
    let E := bareHighExcess G H (bareRow G x)
    7 ≤ E ∧ (14+E)+74 ≤ ∑ y ∈ P,s y := by
  simpa using nine_high_neighbourhood_weight ctx hH ha hHigh hx10 hx9 1 s (by
    intro y hy
    simpa using hScore y hy)

#print axioms nine_high_neighbourhood_weight
#print axioms nine_high_neighbourhood_weight_one
end Erdos151.Order67.RankTenJoint
