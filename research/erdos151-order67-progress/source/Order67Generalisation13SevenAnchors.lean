import Order67Generalisation13NearEquality
import Order67Generalisation13SaturatedDeficit

/-! Anchor sets and repair vertices of a nearly tight seven-spoke neighbourhood. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

def HasRepairSet (G : Graph) (v : Fin 67) (e : Nat) : Prop :=
  let S := G.neighborFinset v
  ∃ A M : Finset (Fin 67), A⊆addableOutside G v ∧ G.IsIndepSet A ∧
    A.card+G.degree v=13 ∧ Safe G (S∪A) ∧ 13*A.card≤(∑ a∈A,G.degree a)+e ∧
    M⊆outside G v ∧ G.degree v≤M.card+e ∧
    ∀ x∈M, (∀ a∈A, ¬G.Adj x a) ∧ eligibleCount G v x=1 ∧
      ∃ y∈S, Bare G y x ∧ Safe G (insert x (S.erase y))

theorem seven_spoke_repairs {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (v : Fin 67) (hv : 8≤bareDegree G v)
    (hs : 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card)
    (dom : Dominates G v) {e : Nat} (eps : e≤2)
    (close : 63≤3*bareDegree G v+35+(G.degree v-bareDegree G v)+e) : HasRepairSet G v e := by
  classical
  let P := univ.filter (Bare G v)
  let L := univ.filter fun y => Bare G v y ∧ bareDegree G y≤5
  have sub : L⊆P := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  have cap (z : Fin 67) : bareDegree G z≤10 := by
    rcases ha with h|h
    · exact (bare_degree_le_independence_number G z).trans_eq h
    · exact thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hc hn h z
  let f (y : Fin 67) := 13-bareDegree G y
  have low := sum_le_sum (s:=L) (f:=fun _ => 8) (g:=f) (fun y hy => by
    have hl := (mem_filter.mp hy).2.2
    dsimp [f]
    omega)
  have rest := sum_le_sum (s:=P \ L) (f:=fun _ => 3) (g:=f) (fun y _ => by
    have := cap y
    dsimp [f]
    omega)
  have split := sum_sdiff sub (f:=f)
  have cards := card_sdiff_add_card_eq_card sub
  simp only [sum_const,smul_eq_mul] at low rest
  have bd := marked_contact_budget hG hn v hv
  change contacts G v+(∑ y∈P,f y)+(G.degree v-P.card)≤12*G.degree v at bd
  change 7≤L.card at hs
  change 63≤3*P.card+35+(G.degree v-P.card)+e at close
  have tight : contacts G v+63≤12*G.degree v+e := by omega
  have hd : 8≤G.degree v := hv.trans ((card_le_card (show P⊆G.neighborFinset v from
    fun y hy => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1)).trans_eq (G.card_neighborFinset_eq_degree v))
  obtain ⟨A,hA,ind,cover,priv⟩ := exists_max_addable_pool_private_bound G v hG hn dom
  obtain ⟨ac,mc,deg,safe,repair⟩ := near_equality_private_pool G v hG hn hd A hA ind cover priv tight eps
  let M := ((outside G v \ addableOutside G v).filter fun x => eligibleCount G v x=1).filter fun x => ∀ a∈A, ¬G.Adj a x
  refine ⟨A,M,hA,ind,ac,safe,deg,?_,mc,?_⟩
  · exact fun x hx => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  · exact fun x hx => ⟨fun a ha h => (mem_filter.mp hx).2 a ha h.symm,
      (mem_filter.mp (mem_filter.mp hx).1).2,repair x hx⟩

theorem original_nine_seven_repairs {G : Graph} (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11)
    (v : Fin 67) (hv : bareDegree G v=9)
    (hs : 7≤(univ.filter fun y => Bare G v y ∧ bareDegree G y≤5).card) :
    HasRepairSet G v 1 :=
  seven_spoke_repairs hG hc hn ha v (by omega) hs
    (original_nine_seven_dominates hG hc hn ha v hv hs) (by decide) (by omega)

#print axioms seven_spoke_repairs
#print axioms original_nine_seven_repairs
end Erdos151.Order67.G13
