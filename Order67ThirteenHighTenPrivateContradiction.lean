import Order67ThirteenHighTenPrivateDegree
import Order67ThirteenHighTenPrivateFlag
import Order67ThirteenHighTenPrivateCoverage

/-! The private low correction contradicts every remaining score at widths six and seven. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem private_contradiction {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    PrivateDegreeRows G H →
    ∀ x, bareDegree G x=10 → (bareContacts G H x=6 ∨ bareContacts G H x=7) → False := by
  intro H rows x gx cases
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let J := bareRow G x
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have js : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have xj : x∉J := fun h => (mem_filter.mp h).2.1.ne rfl
  have full : bareContacts G J x=10 := by
    unfold bareContacts
    rw [filter_eq_self.mpr (show ∀ y∈J, Bare G x y from fun _ h => (mem_filter.mp h).2),js]
  obtain ⟨B,lb,score,cap,top,seven⟩ := private_degree_budget hG hc hn ha x gx cases
  have sz : (J∩H).card=bareContacts G H x := (bare_row_cut (G:=G) (H:=H) x).2
  exact private_scalar (J∩H) (bareDegree G) (bareContacts G H) (ordinaryContacts G (lows H))
    (fun v => (privateLows G H J v).card) B (by omega) lb score cap top seven
    (high_fibre_coverage c hH ha xh gx) (one_private_flag c ha ji js xj xh full score)
    (fun v hv => actual_private_row c ha ji js xj xh full score rows v hv
      (mem_filter.mp (mem_inter.mp hv).2).2 (mem_filter.mp (mem_inter.mp hv).1).2)

#print axioms private_contradiction
end Erdos151.Order67.TenSlack
