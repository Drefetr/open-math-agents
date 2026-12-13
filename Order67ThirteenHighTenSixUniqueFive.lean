import Order67ThirteenHighTenFiveSixGrade
import Order67ThirteenHighTenFiveExterior

/-! At a six-contact centre any two five-contact neighbours would overlap in three columns. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open scoped Classical

theorem six_five_others {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=6 →
    let P := H.filter (Bare G x)
    ∀ y∈P, bareDegree G y=10 → bareContacts G H y=5 →
    ∀ z∈P, z≠y → bareContacts G H z≤4 := by
  intro H x gx dx P y yp gy dy z zp zy
  have hH : H.card=13 := hc
  have ph : P⊆H := filter_subset _ _
  have pc : P.card=6 := dx
  have pi : G.IsIndepSet P := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show P⊆bareRow G x from fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
  let J := bareRow G y
  let O := (univ \ J).erase y
  have zo : z∈O := mem_erase.mpr ⟨zy,mem_sdiff.mpr ⟨mem_univ _,fun h =>
    pi yp zp zy.symm (mem_filter.mp h).2.1⟩⟩
  have eq := five_six_grade hG hc hn ha y gy dy x (bare_symm (mem_filter.mp yp).2) gx dx
  have eqJ : J∩H=H.filter (Bare G y) := by ext u; simp [J,bareRow,and_comm]
  have raw := (rank_ten_original_five_exterior hG hc hn ha y gy dy).1
  change 46+((∑ v∈O,(bareContacts G J v-2))+(∑ v∈J \ H,(5-bareDegree G v)))≤
    (∑ v∈J∩H,bareDegree G v) at raw
  rw [eqJ,eq] at raw
  have few := single_le_sum (s:=O) (f:=fun v => bareContacts G J v-2) (fun _ _ => Nat.zero_le _) zo
  have cap : bareContacts G J z≤2 := by omega
  let A := H.filter (Bare G y)
  let B := H.filter (Bare G z)
  have shared : A∩B⊆J.filter (Bare G z) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,(mem_filter.mp b).2⟩
  have out (u) (hu : u∈P) : H.filter (Bare G u)⊆H \ P := by
    intro v hv
    obtain ⟨vh,uv⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨vh,fun vp => pi hu vp uv.1.ne uv.1⟩
  have bound : (A∪B).card≤7 := by
    have a := card_le_card (union_subset (out y yp) (out z zp))
    rw [card_sdiff_of_subset ph,hH,pc] at a
    exact a
  have two := (card_le_card shared).trans cap
  have := card_union_add_card_inter A B
  change A.card=5 at dy
  change B.card≤4
  omega

#print axioms six_five_others
end Erdos151.Order67.TenSlack
