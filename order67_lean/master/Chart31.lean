import order67_lean.master.PathMiss22
import order67_lean.master.Chart31Rows
import order67_lean.master.NineTen24

/-! At a nine every missed light is ruled out directly. At an eight
use all the failed paths of the same chart. A large position forced by
one omission increases the number of hits needed on another path. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private PriceSmall.bit_eq from order67_lean.master.SmallPrice20Chart
variable {G Q : Host} {v x y z : V} {g : Group} {m : Nat}

namespace Missed22
private theorem hit_bits (lo : MinEight Q) (c : Chart Q v g m) (sz : g.rows.length = 8)
    (bp : BadPath Q v x y z) (i : Fin g.rows.length)
    (p : Nat) (eq : ∀ j : Fin g.rows.length, p.testBit j.val = true ↔ pathSet x y z (c.f j)) :
    bits g.rows.length (p &&& (255 ^^^ m)) + bits g.rows.length (p &&& g.rows.get i) =
      hits Q (c.f i) (pathSet x y z) := by
  have sub (j : V) (hj : pathSet x y z j) : Q.adj v j := by
    rcases hj with rfl|rfl|rfl
    · exact bp.vx
    · exact bp.vy
    exact bp.vz
  have all (j : Fin g.rows.length) : Nat.testBit 255 j.val = true :=
    (Nat.testBit_two_pow_sub_one 8 j.val).trans
      (decide_eq_true (Nat.lt_of_lt_of_eq j.isLt sz))
  have lights : bits g.rows.length (p &&& (255 ^^^ m)) =
      count (fun j => pathSet x y z j ∧ degree Q j = 8) := by
    unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
    apply List.Perm.length_eq
    apply c.perm _ _ (fun j t => sub j t.1)
    intro j
    simp [Nat.testBit_and,Nat.testBit_xor,all j,PriceSmall.bit_eq c lo j,eq j]
  have neighbours : bits g.rows.length (p &&& g.rows.get i) =
      count (fun j => pathSet x y z j ∧ Q.adj (c.f i) j) := by
    unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
    apply List.Perm.length_eq
    apply c.perm _ _ (fun j t => sub j t.1)
    intro j
    simp only [Nat.testBit_and,Bool.and_eq_true,c.row,eq j]
  rw [lights,neighbours]
  rfl


private theorem chart (lo : MinEight Q)
    (all : ∀ {x y z u}, BadPath Q v x y z → Q.adj v u → degree Q u = 8 →
      ¬ pathSet x y z u → Bounds Q v u (pathSet x y z))
    (hg : g ∈ book) (hm : m ∈ g.masks) (c : Chart Q v g m) (fc : Forces c) :
    g.accept m = true := by
  have miss {x y z : V} (p : Nat) (eq : ∀ j : Fin g.rows.length, p.testBit j.val = true ↔ pathSet x y z (c.f j))
      (i : Fin g.rows.length) (t : ¬ (p.testBit i.val = true ∨ m.testBit i.val = true)) :
      degree Q (c.f i) = 8 ∧ ¬ pathSet x y z (c.f i) := by
    have := lo _ ⟨_,Q.symm (c.adj i)⟩
    have no : ¬ 9 ≤ degree Q (c.f i) := fun h => t (.inr ((c.heavy i).mpr h))
    exact ⟨by omega,fun h => t (.inl ((eq i).mpr h))⟩
  by_cases d : degree Q v = 8
  case neg =>
    apply (g.accept_iff m).mpr
    intro p hp i
    obtain ⟨x,y,z,bp,eq⟩ := fc p hp
    rw [c.heavy,eq]
    by_cases hi : 9 ≤ degree Q (c.f i)
    · exact .inl hi
    have := lo _ ⟨_,Q.symm (c.adj i)⟩
    exact .inr (Classical.byContradiction fun out =>
      d (all bp (c.adj i) (by omega) out).root)
  have sz := c.size.trans d
  have ok := List.all_eq_true.mp checked g hg
  simp only [check,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ok
  have run : g.paths.all (permit g m) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨x,y,z,bp,eq⟩ := fc p hp
    apply List.all_eq_true.mpr
    intro i _
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases t : p.testBit i.val = true ∨ m.testBit i.val = true
    · exact .inl t
    obtain ⟨di,out⟩ := miss p eq i t
    have bound := all bp (c.adj i) di out
    rw [hit_bits lo c sz bp i p eq]
    have h := bound.total
    refine .inr ⟨?_,by omega,?_⟩
    · apply List.all_eq_true.mpr
      intro j _
      simp only [Bool.or_eq_true,beq_iff_eq]
      by_cases u : p.testBit j.val = true ∨ m.testBit j.val = true
      · exact .inl u
      obtain ⟨dj,off⟩ := miss p eq j u
      exact .inr (c.inj (bound.alone _ (c.adj j) off dj))
    by_cases rich : 3 ≤ hits Q (c.f i) (pathSet x y z)
    · exact .inl rich
    right
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨b,r,s,bq,read⟩ := fc q hq
    apply List.all_eq_true.mpr
    intro j _
    simp only [Bool.or_eq_true]
    by_cases u : q.testBit j.val = true ∨ m.testBit j.val = true
    · exact .inl u
    obtain ⟨dj,off⟩ := miss q read j u
    have other := all bq (c.adj j) dj off
    right
    apply List.all_eq_true.mpr
    intro l _
    simp only [Bool.or_eq_true,Bool.not_eq_true']
    by_cases pl : p.testBit l.val = true
    case neg => exact .inl (.inl (Bool.eq_false_iff.mpr pl))
    by_cases ql : q.testBit l.val = true
    · exact .inl (.inr ql)
    right
    cases edge : (g.rows.get j).testBit l.val
    · rfl
    have big := other.large _ (c.adj l) (fun e => ql ((read l).mpr e)) ((c.row j l).mp edge)
    have one : count (fun y => y = c.f l) ≤
        count (fun t => pathSet x y z t ∧ 10 ≤ degree Q t) :=
      count_mono (fun _ e => e.symm ▸ And.intro ((eq l).mp pl) big)
    rw [count_singleton] at one
    omega
  simpa [run] using ok m hm

end Missed22

theorem accept31_22 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 31) (e : exc Q = 22) :
    ∀ v, support Q v → degree Q v ≤ 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
  have lo := minimum f.free w
  intro v _ _ g hg m hm c fc
  refine Missed22.chart lo ?_ hg hm c fc
  intro x y z u bp vu du out
  exact Missed22.missed a f w n e bp vu du out (fun _ h => nineTen24 k lo cov h)

end Erdos151.Order67.Master
