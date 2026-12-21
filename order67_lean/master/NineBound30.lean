import order67_lean.master.NineTable30
import order67_lean.master.StarCore30
import order67_lean.master.End30

/-! If a nine-link is over budget for either price system, apply the
five-start exclusion to the actual graph. The maximum-degree-ten price
is used only when the entire graph has no vertex of degree eleven or more. -/
namespace Erdos151.Order67.Master.Thirty
open Reduction Exterior41 Lower33 PathRank Price30
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
variable {G Q : Host} {x : V} {g : Group} {m t : Nat}

def Checks : Prop := book.all (covers 0 512) = true

theorem screened (check : Checks) (hg : g ∈ book) (hm : m ∈ g.masks)
    (acc : g.accept m = true) (sz : g.rows.length = 9)
    (valid : PriceSmall.valid g m = true) (ts : t &&& m = t) :
    (Price30.cost true g m t ≤ 28 ∧ Price30.cost false g m t ≤ 31+2*(bits g.rows.length t : Int)) ∨
    ((t = 0 ∨ Price30.cost true g m t ≤ 45) ∧ ∃ u, t &&& u = t ∧ test g m u = true) := by
  have a := List.all_eq_true.mp check g hg
  simp only [covers,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at a
  have main : verify g m = true := by
    have r := a m hm
    simp only [Bool.or_eq_true,decide_eq_true_eq] at r
    exact r.resolve_left (by omega)
  simp only [verify,acc,valid,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at main
  rcases main with ⟨b,c⟩ | ⟨small,all⟩
  · have := bounded true g m t
    have := bounded false g m t
    exact .inl ⟨by omega,by omega⟩
  have le : t ≤ m := ts ▸ (show t &&& m ≤ m from Nat.and_le_right)
  have row := List.all_eq_true.mp all t (List.mem_range.mpr (by omega))
  simp only [ts,bne_self_eq_false,Bool.false_or,compareAt,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,charge_eq,fast_eq,List.any_eq_true] at row
  rcases row with cheap|⟨price,u,_,sub,good⟩
  · exact .inl cheap
  exact .inr ⟨price,u,sub,good⟩

theorem nine_bound (check : Checks) (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) (e : exc Q = 22) (big : Bool) : NineBound big Q := by
  intro cap x g m t d hg hm c acc val ts mask
  rcases screened check hg hm acc (c.size.trans d) val ts with cheap|⟨p,u,cover,h⟩
  · cases big
    · exact cheap.2
    simp only [if_true]
    split <;> omega
  by_cases high : ∃ i, 11 ≤ degree Q (c.f i)
  · obtain ⟨i,hi⟩ := high
    have nz : t ≠ 0 := by
      have y := (mask i).mpr (by omega)
      rintro rfl
      simp at y
    have := p.resolve_left nz
    cases big
    · have := cap rfl (c.f i)
      omega
    simp only [if_true,if_pos (show ∃ j, 11 ≤ degree Q (c.f j) from ⟨i,hi⟩)]
    omega
  have top (i : Fin g.rows.length) : degree Q (c.f i) ≤ 9 + (u.testBit i.val).toNat := by
    have b : ¬ 11 ≤ degree Q (c.f i) := fun h => high ⟨_,h⟩
    by_cases ten : 10 ≤ degree Q (c.f i)
    · have bit := congrArg (fun j : Nat => j.testBit i.val) cover
      simp only [Nat.testBit_and,(mask i).mpr ten,Bool.true_and] at bit
      rw [bit]
      change _ ≤ 9 + 1
      omega
    omega
  have k := f.free.mono (w.1.trans (marked_sub G))
  have tot : twice Q = 262 := by unfold exc at e; omega
  obtain ⟨sz,lim,z⟩ := budget k w.2 c tot h
  apply False.elim
  refine SmallStar.many_failed30 a f w n e d (NineStart.adjacent c u) ?_ sz lim z ?_ ?_
  · rintro _ ⟨i,ok,rfl⟩
    exact NineStart.failed_start k w.2 d c top ok
  · rintro _ ⟨i,_,rfl⟩
    have : ¬ 11 ≤ degree Q (c.f i) := fun h => high ⟨_,h⟩
    omega
  intro H v y z u p
  have h := p.critical k
  have tests := p.of_nine_positions k
    ((a.paths.pivots H y z u p.xy p.yz p.xz p.path.ne h).test h)
  have lo := p.order19 k tests
  by_cases sm : order H ≤ 19
  · obtain ⟨i,si,_,win⟩ :=
      path_window path_census a.paths.words h sm p.xy p.yz p.xz p.path.ne
    have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
    exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
  omega

end Erdos151.Order67.Master.Thirty
