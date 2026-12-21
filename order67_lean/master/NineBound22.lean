import order67_lean.master.NineScan22
import order67_lean.master.StarCore22
import order67_lean.master.Order20At22

/-! Apply each adverse mask to its actual chart. A neighbour of degree
at least eleven pays the surcharge. Otherwise the closed-star bound is
available for the entire superset of possible tens in the certificate. -/
namespace Erdos151.Order67.Master.NineStart
open Reduction Exterior41 PathRank Lower33 Price22
open scoped Classical
variable {G Q : Host} {x : V} {g : Group} {m t : Nat}

private theorem rebate (g : Group) (m t : Nat) : cost g m t ≤ cost g m 0 := by
  have h (i : Fin g.rows.length) : part9 g m t i ≤ part9 g m 0 i := by
    have z : bits g.rows.length 0 = 0 := by simp [bits]
    simp only [part9,Nat.and_zero,z,fee9]
    split_ifs <;> first | omega | simp_all [Price22.fee]
  unfold cost
  induction List.finRange g.rows.length with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (h i) ih

theorem screened (hg : g ∈ book) (hm : m ∈ g.masks) (acc : g.accept m = true)
    (sz : g.rows.length = 9) (valid : PriceSmall.valid g m = true) (ts : t &&& m = t) :
    cost g m t ≤ 120 + 24*(bits g.rows.length t : Int) ∨
      ((t = 0 ∨ cost g m t ≤ 181+24*(bits g.rows.length t : Int)) ∧
        ∃ u, t &&& u = t ∧ test g m u = true) := by
  have a := List.all_eq_true.mp certified g hg
  simp only [accepts,sz] at a
  have h := List.all_eq_true.mp a m hm
  simp only [acc,valid,Bool.not_true,Bool.false_or,compareAll,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with cheap | ⟨⟨small,good⟩,cover⟩
  · have := rebate g m t
    omega
  have le : t ≤ m := ts ▸ (show t &&& m ≤ m from Nat.and_le_right)
  have e := List.all_eq_true.mp cover t (List.mem_range.mpr (by omega))
  simp only [ts,bne_self_eq_false,Bool.false_or,compareAt,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.any_eq_true] at e
  rcases e with price|⟨ok,u,hu,hits⟩
  · exact .inl price
  exact .inr ⟨ok,u,hits,List.all_eq_true.mp good u hu⟩

theorem nine_bound (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 31)
    (e : exc Q = 22) {x : V} {g : Group} {m t : Nat} (d : degree Q x = 9)
    (hg : g ∈ book) (hm : m ∈ g.masks) (c : Chart Q x g m)
    (acc : g.accept m = true) (val : PriceSmall.valid g m = true)
    (ts : t &&& m = t) (mask : ∀ i : Fin g.rows.length, t.testBit i.val = true ↔ 10 ≤ degree Q (c.f i)) :
    cost g m t ≤ 120 + 24*(bits g.rows.length t : Int) +
      (if ∃ i, 11 ≤ degree Q (c.f i) then (61 : Int) else 0) := by
  rcases screened hg hm acc (c.size.trans d) val ts with cheap|⟨p,u,cover,h⟩
  · split <;> omega
  by_cases big : ∃ i, 11 ≤ degree Q (c.f i)
  · rw [if_pos big]
    obtain ⟨i,hi⟩ := big
    have nz : t ≠ 0 := by
      have y := (mask i).mpr (by omega)
      rintro rfl
      simp at y
    have := p.resolve_left nz
    omega
  have top (i : Fin g.rows.length) : degree Q (c.f i) ≤ 9 + (u.testBit i.val).toNat := by
    have b : ¬ 11 ≤ degree Q (c.f i) := fun h => big ⟨_,h⟩
    by_cases ten : 10 ≤ degree Q (c.f i)
    · have bit := congrArg (fun j : Nat => j.testBit i.val) cover
      simp only [Nat.testBit_and,(mask i).mpr ten,Bool.true_and] at bit
      rw [bit]
      change _ ≤ 9 + 1
      omega
    omega
  have k := f.free.mono (w.1.trans (marked_sub G))
  have tot : twice Q = 270 := by unfold exc at e; omega
  obtain ⟨sz,lim,z⟩ := budget k w.2 c tot h
  apply False.elim
  refine SmallStar.many_failed22 a f w n e d (adjacent c u) ?_ sz lim z ?_ ?_
  · rintro _ ⟨i,ok,rfl⟩
    exact failed_start k w.2 d c top ok
  · rintro _ ⟨i,_,rfl⟩
    have : ¬ 11 ≤ degree Q (c.f i) := fun h => big ⟨_,h⟩
    omega
  · exact fun p => order20at22 a f w n e p

end Erdos151.Order67.Master.NineStart
