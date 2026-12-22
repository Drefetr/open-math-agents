import Order67ThirteenHighTenFiveExterior

/-! Equality at three shared high contacts uses up the whole unit of excess. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open scoped Classical

theorem five_overlap {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ z, bareDegree G z=10 → bareContacts G H z=5 →
    let B := H.filter (Bare G z)
    ∀ x, x≠z → ¬Bare G z x →
    ((H.filter (Bare G x))∩B).card+44≤∑ v∈B,bareDegree G v := by
  intro H z gz dz B x xz no
  let J := bareRow G z
  let O := (univ \ J).erase z
  have xo : x∈O := mem_erase.mpr ⟨xz,mem_sdiff.mpr ⟨mem_univ _,fun h => no (mem_filter.mp h).2⟩⟩
  have eq : J∩H=B := by ext v; simp [J,B,bareRow,and_comm]
  have raw := (rank_ten_original_five_exterior hG hc hn ha z gz dz).1
  change 46+((∑ v∈O,(bareContacts G J v-2))+(∑ v∈J \ H,(5-bareDegree G v)))≤
    (∑ v∈J∩H,bareDegree G v) at raw
  rw [eq] at raw
  have few := single_le_sum (s:=O) (f:=fun v => bareContacts G J v-2) (fun _ _ => Nat.zero_le _) xo
  have sub : (H.filter (Bare G x))∩B ⊆ J.filter (Bare G x) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2⟩,(mem_filter.mp a).2⟩
  have bound : ((H.filter (Bare G x))∩B).card≤bareContacts G J x := card_le_card sub
  omega

theorem adjacent_disjoint_high {G : Graph} {H : Finset (Fin 67)} {x y : Fin 67} (xy : Bare G x y) :
    Disjoint (H.filter (Bare G x)) (H.filter (Bare G y)) :=
  disjoint_left.mpr fun v hv hw => xy.2 ⟨v,(mem_filter.mp hv).2.1.symm,(mem_filter.mp hw).2.1.symm⟩

#print axioms five_overlap
#print axioms adjacent_disjoint_high
end Erdos151.Order67.TenSlack
