import order67_lean.master.Drop128

/-! Among the light neighbours of a nine, every link degree is at most two.
The test uses the unfiltered seed masks. -/
namespace Erdos151.Order67.Master.Path125
open Reduction Exterior41 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private projection from order67_lean.pathrank.Light
open private Eleven.cap from order67_lean.pathrank.Eleven

private def check (g : Group) : Bool :=
  g.rows.length != 9 || g.masks.all fun m =>
    (List.finRange g.rows.length).all fun i =>
      m.testBit i.val || decide (fast 9 (g.rows.get i &&& (m ^^^ 511)) ≤ 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
private theorem checked : book.all check = true := by decide +kernel

theorem nine_cap {Q : Host} (eight : MinEight Q) (cov : CatalogueCover Q) {v : V}
    (d : degree Q v = 9) (S : Set67) (sub : ∀ i, S i → Q.adj v i)
    (light : ∀ i, S i → degree Q i = 8) :
    edges (cut Q S) ≤ (count S : Int) := by
  have sv : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨g,hg,m,hm,a,_⟩ := cov v sv (by omega)
  have sz := a.size.trans d
  have ck := List.all_eq_true.mp checked g hg
  simp only [check,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ck
  have cap := Eleven.cap Q S S 2 (by
    intro i si
    obtain ⟨t,rfl⟩ := a.onto i (sub i si)
    have b := ck m hm t (List.mem_finRange t)
    have off : m.testBit t.val = false := by
      rw [← Bool.not_eq_true,a.heavy,light _ si]
      decide
    have eq := projection a eight (Q.adj (a.f t)) (g.rows.get t) (fun j => a.row t j)
    have step : lights g.rows.length m (g.rows.get t) =
        fast 9 (g.rows.get t &&& (m ^^^ 511)) := by
      rw [fast_eq,lights_eq,sz]
      apply List.countP_congr
      intro j _
      have mask : (511 : Nat).testBit j.val = true := by
        rw [show (511 : Nat) = 2^9-1 by decide,Nat.testBit_two_pow_sub_one]
        exact decide_eq_true j.isLt
      simp [Nat.testBit_and,Nat.testBit_xor,mask]
    simp only [off,Bool.false_or,decide_eq_true_eq,← step,eq] at b
    exact Nat.le_trans (count_mono fun j e => ⟨sub j e.1,e.2,light j e.1⟩) b)
  rw [mass_eq] at cap
  omega

end Erdos151.Order67.Master.Path125
