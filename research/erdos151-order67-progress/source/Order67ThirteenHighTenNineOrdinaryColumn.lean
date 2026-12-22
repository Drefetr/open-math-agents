import Order67ThirteenHighTenNineOrdinaryMates
import Order67ThirteenHighTenNineShared

/-! A third ordinary high contact would give a forbidden triple. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x u : Fin 67}

theorem NineRow.other_column (r : NineRow G H J x) (few : (∑ z∈J∩H,slotLoss G H J z)≤1)
    (pure : ∀ a∈J∩H,∀ c∈J∩H,a≠c → PureAt G a ∨ PureAt G c) (out : u∈lows H \ J) :
    ordinaryContacts G (J∩H) u≤(J.bipartiteBelow (OtherAt G H J) u).card+2*(ordinaryContacts G J u-2) := by
  let A := (J∩H).filter (G.Adj u)
  let C := J.filter (G.Adj u)
  let B := J.bipartiteBelow (OtherAt G H J) u
  change A.card≤B.card+2*(C.card-2)
  have sub : A⊆C := fun _ h =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have ac := card_le_card sub
  by_cases many : 3≤C.card
  · by_cases big : 4≤C.card
    · omega
    by_contra! fail
    have size : A.card=3 := by omega
    have eq : A=C := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨a,b,i,ab,ai,bi,t⟩ := card_eq_three.mp size
    have am : a∈A := by rw [t]; simp
    have bm : b∈A := by rw [t]; simp
    have im : i∈A := by rw [t]; simp
    obtain ⟨aj,ua⟩ := mem_filter.mp am
    obtain ⟨bj,ub⟩ := mem_filter.mp bm
    obtain ⟨ij,ui⟩ := mem_filter.mp im
    have hit (z) (zj : z∈J) (uz : G.Adj u z) : z=a ∨ z=b ∨ z=i := by
      have m : z∈C := mem_filter.mpr ⟨zj,uz⟩
      rw [←eq,t,mem_insert,mem_insert,mem_singleton] at m
      exact m
    rcases pure a aj b bj ab with pa|pb
    · exact r.no_high_triple few aj bj ij ab ai.symm bi.symm pa out ua ub ui
        (fun z zj uz => by have := hit z zj uz; tauto)
    exact r.no_high_triple few bj aj ij ab.symm bi.symm ai.symm pb out ub ua ui
      (fun z zj uz => by have := hit z zj uz; tauto)
  by_cases pos : 0<A.card
  case neg => omega
  obtain ⟨a,am⟩ := card_pos.mp pos
  obtain ⟨aj,ua⟩ := mem_filter.mp am
  have second : ∃ b∈C,b≠a := by
    by_contra! no
    exact nine_three_no_private r.ctx r.rank r.cap r.xh r.xj r.keep r.ind r.size r.width
      a aj u (mem_sdiff.mp (mem_sdiff.mp out).1).2 ⟨(mem_sdiff.mp out).2,ua,
        fun z zj za uz => za (no z (mem_filter.mpr ⟨zj,uz⟩))⟩
  obtain ⟨b,bm,ba⟩ := second
  have pair : C={b,a} := by
    have ss : ({b,a} : Finset (Fin 67))⊆C := insert_subset bm (singleton_subset_iff.mpr (sub am))
    exact (eq_of_subset_of_card_le ss (by rw [show ({b,a} : Finset (Fin 67)).card=2 by simp [ba]]; omega)).symm
  have hit (z) (zj : z∈J) (uz : G.Adj u z) : z=b ∨ z=a := by
    have m : z∈C := mem_filter.mpr ⟨zj,uz⟩
    simpa only [pair,mem_insert,mem_singleton] using m
  have bb : b∈B := (mem_bipartiteBelow (OtherAt G H J)).mpr
    ⟨(mem_filter.mp bm).1,(mem_filter.mp bm).2,a,aj,ba,ua,hit⟩
  by_cases h : b∈A
  · have aa : a∈B := (mem_bipartiteBelow (OtherAt G H J)).mpr
      ⟨(mem_inter.mp aj).1,ua,b,(mem_filter.mp h).1,ba.symm,(mem_filter.mp h).2,
        fun z zj uz => (hit z zj uz).symm⟩
    have s : ({b,a} : Finset (Fin 67))⊆B := insert_subset bb (singleton_subset_iff.mpr aa)
    have := card_le_card s
    rw [pair] at ac
    omega
  have ss : A⊆{a} := by
    intro z hz
    have m := sub hz
    rw [pair,mem_insert,mem_singleton] at m
    exact mem_singleton.mpr (m.resolve_left (fun e => h (e ▸ hz)))
  have := card_le_card ss
  rw [card_singleton] at this
  have := card_pos.mpr (show B.Nonempty from ⟨b,bb⟩)
  omega

#print axioms NineRow.other_column
end Erdos151.Order67.TenSlack
