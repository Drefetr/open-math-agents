import order67_lean.master.Price29
import order67_lean.master.Ten28Tight
import order67_lean.master.Nine29
import order67_lean.master.Failed65
import order67_lean.master.Start20
import order67_lean.master.StarRemainder20
import order67_lean.master.Light20

/-! For an over-budget nine with no neighbour above ten the order-30
remainder test leaves at most 64 edges in orders 28 and 29. This contradicts
a single successful elimination. Otherwise the nine receives credit. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank SmallStar
open scoped Classical
open private PriceSmall.transfer PriceSmall.eight_chart PriceSmall.bit_eq from order67_lean.master.SmallPrice20Chart
variable {G Q : Host}

private theorem bad29 {x : V} {g : Group} {m : Nat} (a : Local) (k : K4Free Q)
    (minQ : Minimal Q) (n : order Q = 28 ∨ order Q = 29) (e : exc Q = 20)
    (d : degree Q x = 9) (hg : g ∈ book) (hm : m ∈ g.masks) (c : Chart Q x g m)
    (top : ∀ i, degree Q (c.f i) ≤ 10)
    (acc : g.accept m = true) (bad : PriceSmall.bad 30 g m = true) : False := by
  have ok := List.all_eq_true.mp screened g hg
  have sz := c.size.trans d
  simp only [screen,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ok
  have t := ok m hm
  simp only [acc,Bool.not_true,Bool.false_or,Bool.and_eq_true,bad] at t
  have h := t.1
  simp only [SmallStar.test,if_true,decide_eq_true_eq] at h
  rw [counted c] at h
  have pos : ∃ y, startsAt c y := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := startsAt c) fun y hy => no ⟨y,hy⟩
    omega
  obtain ⟨_,i,startI,rfl⟩ := pos
  have fail := failed_local k minQ d c top startI
  have min65 := failed65 a k minQ (c.adj i) (top _) fail
  have b := SmallStar.budget k minQ c
  unfold exc at e
  omega

namespace PriceSmall

private def Ready (Q : Host) : Prop :=
  ∀ v, support Q v → degree Q v ≤ 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
    Forces c → g.accept m = true

private theorem labels {v : V} {g : Group} {m : Nat} (lo : MinEight Q)
    (cov : CatalogueCover Q) (ready : Ready Q) (c : Chart Q v g m)
    (dv : degree Q v = 9) : valid g m = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [c.codegree,c.commonHeavy lo,PriceSmall.bit_eq c lo i]
  by_cases dw : degree Q (c.f i) = 8
  · obtain ⟨r,hr,l,hl,b,forces⟩ := cov (c.f i) ⟨_,Q.symm (c.adj i)⟩ (by omega)
    obtain ⟨j,eq⟩ := b.onto v (Q.symm (c.adj i))
    have ok := (PriceSmall.eight_chart hr hl (b.size.trans dw)
      (ready _ ⟨_,Q.symm (c.adj i)⟩ (by omega) r hr l hl b forces)).1
    have t := List.all_eq_true.mp ok j (List.mem_finRange j)
    rw [joint_swap Q v (c.f i),joint_swap Q v (c.f i)]
    simp only [b.codegree,b.commonHeavy lo,PriceSmall.bit_eq b lo j,eq] at t
    simpa [b.size,c.size,dw,dv] using t
  simp [c.size,dv,dw]

private theorem local29 (a : Local) (k : K4Free Q) (minQ : Minimal Q)
    (n : order Q = 28 ∨ order Q = 29) (e : exc Q = 20) (ready : Ready Q)
    (lo : MinEight Q) (cov : CatalogueCover Q) {x : V}
    (s : support Q x) (d : degree Q x ≤ 9) :
    72 ≤ 100 * ((degree Q x : Int) - 8) + adjustment Q x + credit Q x := by
  obtain ⟨g,hg,m,hm,c,forces⟩ := cov x s d
  have acc := ready x s d g hg m hm c forces
  rw [← PriceSmall.transfer c lo]
  by_cases dx : degree Q x = 8
  · have := (PriceSmall.eight_chart hg hm (c.size.trans dx) acc).2
    rw [credit_none (.inl dx)]
    omega
  have nine : degree Q x = 9 := by have := lo x s; omega
  have valid9 := labels lo cov ready c nine
  have checked9 := List.all_eq_true.mp SmallStar.priced29 g hg
  have sz := c.size.trans nine
  simp only [SmallStar.price29,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at checked9
  have t := checked9 m hm
  simp only [acc,valid9,Bool.not_true,Bool.false_or,decide_eq_true_eq] at t
  obtain ⟨nonneg,top⟩ := credit_nine nine
  by_cases enough : 18 ≤ credit Q x
  · omega
  by_cases sm : -28 ≤ charge g m
  · omega
  have bad : PriceSmall.bad 30 g m = true := by
    simp only [PriceSmall.bad,valid9,Bool.true_and,if_true,decide_eq_true_eq]
    omega
  exact (bad29 a k minQ n e nine hg hm c (fun i => top _ (c.adj i) (by omega)) acc bad).elim

private theorem point29 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28 ∨ order Q = 29) (e : exc Q = 20) (ready : Ready Q) (x : V) :
    keep (support Q x) 72 ≤ 100 * weight Q x + adjustment Q x + credit Q x := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  by_cases s : support Q x
  · simp only [weight,keep,if_pos s,Int.mul_one]
    by_cases d : degree Q x ≤ 9
    · have adm := (a.paths.words _ k w.2).admission path_census k w.2
      exact local29 a k w.2 n e ready (minimum f.free w) (adm.cover k w.2.1) s d
    by_cases ten : degree Q x = 10
    · have := ten28tight k w.2 ten
      rw [credit_none (.inr ten)]
      omega
    exact high29 (by omega)
  have off : ∀ j, ¬ Q.adj x j := fun _ h => s ⟨_,h⟩
  simp [keep,s,weight,isolated s,adjustment,credit,neighbours,off]

end PriceSmall

private theorem excludeReady (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28 ∨ order Q = 29) (e : exc Q = 20) (ready : PriceSmall.Ready Q) : False := by
  have bound := total_le (PriceSmall.point29 a f w n e ready)
  rw [total_keep,total_add,total_add,total_mul,sum_weight,
    PriceSmall.balance,PriceSmall.credit_sum] at bound
  change (order Q : Int) * 72 ≤ 100 * exc Q + 0 + 0 at bound
  omega

theorem exclude20at28or29 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28 ∨ order Q = 29) (e : exc Q = 20)
    (accept : ∀ v, support Q v → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true) : False :=
  excludeReady a f w n e (fun v s _ => accept v s)

theorem exclude20at29 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 29) (e : exc Q = 20) : False := by
  have paths := light20 a f w (by omega) (by omega) e
  exact excludeReady a f w (.inr n) e
    (fun _ _ d _ _ _ _ c forces => c.accepted d (minimum f.free w) forces paths)

end Erdos151.Order67.Master
