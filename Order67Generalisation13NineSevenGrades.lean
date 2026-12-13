import Order67Generalisation13Undominated
import Order67Generalisation13OriginalDeficit

/-! At a nine-seven root the total shortfall of all nine bare neighbours is at most one. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph ElevenHighThirteen
open scoped Classical

theorem nine_seven_grade_totals {G : Graph} (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    {H : Finset (Fin 67)} (low : ∀ z∉H, bareDegree G z≤5) {v : Fin 67}
    (grade : bareDegree G v=9) (seven : spokes G H v=7) :
    let P := univ.filter (Bare G v)
    let L := (lows H).filter (Bare G v)
    let R := H.filter (Bare G v)
    R.card=2 ∧ 19≤(∑ y∈R,bareDegree G y) ∧ 34≤(∑ y∈L,bareDegree G y) ∧
      (∑ y∈R,(10-bareDegree G y))+(∑ y∈L,(5-bareDegree G y))≤1 := by
  classical
  intro P L R
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ hl hr =>
    (mem_sdiff.mp (mem_filter.mp hl).1).2 (mem_filter.mp hr).1)
  have eq : R ∪ L=P := by
    ext z
    simp [P,L,R,lows]
    tauto
  have pc : P.card=9 := grade
  have lc : L.card=7 := seven
  have rc : R.card=2 := by
    rw [←eq,card_union_of_disjoint dis.symm] at pc
    omega
  have cap (z : Fin 67) : bareDegree G z≤10 := by
    rcases ha with h|h
    · exact (bare_degree_le_independence_number G z).trans_eq h
    · exact thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hc hn h z
  have hl (z : Fin 67) (hz : z∈L) : bareDegree G z≤5 := low z (mem_sdiff.mp (mem_filter.mp hz).1).2
  have split (S : Finset (Fin 67)) (b : Nat) (bd : ∀ z∈S, bareDegree G z≤b) :
      (∑ z∈S,bareDegree G z)+(∑ z∈S,(b-bareDegree G z))=S.card*b := by
    rw [←sum_add_distrib,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun z hz => Nat.add_sub_of_le (bd z hz))
  have hi := split R 10 (fun z _ => cap z)
  have lo := split L 5 hl
  have full := split P 13 (fun z _ => (cap z).trans (by decide))
  have deficit : (∑ z∈P,(13-bareDegree G z))≤63 := original_bare_deficit hG hn v (by omega)
  have sum := sum_union dis.symm (f:=bareDegree G)
  rw [eq] at sum
  rw [lc] at lo
  rw [rc] at hi
  rw [pc] at full
  exact ⟨rc,by omega,by omega,by omega⟩

#print axioms nine_seven_grade_totals
end Erdos151.Order67.G13
