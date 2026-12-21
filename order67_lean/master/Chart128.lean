import order67_lean.master.LateFive
import order67_lean.master.Start128

/-! Transfer the path omissions and reverse incidence labels to the
initial intervals of the finite star check. -/
namespace Erdos151.Order67.Master.Price128
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private PriceSmall.bit_eq from order67_lean.master.SmallPrice20Chart
variable {G Q : Host} {x : V} {g : Group} {m : Nat}

private theorem off_light {y z t : V} {p : Nat} (lo : MinEight Q)
    (c : Chart Q x g m)
    (eq : ∀ i : Fin g.rows.length, p.testBit i.val = true ↔ pathSet y z t (c.f i))
    (i : Fin g.rows.length) :
    (missing g m p).testBit i.val = true ↔
      ¬ pathSet y z t (c.f i) ∧ degree Q (c.f i) = 8 := by
  simp [missing,Nat.testBit_xor,all_bits g i,Nat.testBit_or,PriceSmall.bit_eq c lo i]
  intro _
  rw [← eq i]
  simp

theorem paths_ok (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 29)
    (e : exc Q ≤ 24) (c : Chart Q x g m) (fc : Forces c) : good g m = true := by
  have lo := minimum f.free w
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨y,z,t,bp,eq⟩ := fc p hp
  let S := fun i => Q.adj x i ∧ ¬ pathSet y z t i ∧ degree Q i = 8
  have card : fast g.rows.length (missing g m p) = count S := by
    rw [fast_eq,bits,List.countP_eq_length_filter, ← List.length_map (f := c.f)]
    apply List.Perm.length_eq
    apply c.perm S _ (fun _ h => h.1)
    intro i
    simpa only [S,c.adj,true_and] using off_light lo c eq i
  apply decide_eq_true
  rw [card]
  by_cases some : ∃ i, S i
  · obtain ⟨i,h⟩ := some
    rw [← count_singleton i]
    exact count_mono fun _ hi => Path128.lone a f w n e bp h.1 h.2.2 h.2.1 hi.1 hi.2.1 hi.2.2
  rw [count_empty (fun i h => some ⟨i,h⟩)]
  omega

theorem floor_at (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 29)
    (e : exc Q ≤ 24) (d : degree Q x ≤ 9) (cov : CatalogueCover Q) (c : Chart Q x g m) (fc : Forces c)
    (i : Fin g.rows.length) : 8 + base g m i ≤ degree Q (c.f i) := by
  have lo := minimum f.free w
  have k := f.free.mono (w.1.trans (marked_sub G))
  have xi := c.adj i
  have si : support Q (c.f i) := ⟨_,Q.symm xi⟩
  have min := lo _ si
  unfold base
  split
  · rename_i hi
    have t := (c.heavy i).mp hi
    split
    · rename_i test
      simp only [big,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
        decide_eq_true_eq,List.any_eq_true] at test
      rcases test with (deg|⟨eight,no⟩)|⟨p,hp,off,touch⟩
      · have b : into Q (Q.adj x) (c.f i) + 4 ≤ degree Q x :=
          (R13.root_strong k w.2 ⟨_,xi⟩).codegree k xi
        have h : pdeg g i = into Q (Q.adj x) (c.f i) := by
          rw [pdeg,fast_eq,c.codegree]
          apply congrArg count
          funext j
          exact propext ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,trivial⟩⟩
        by_cases dy : degree Q (c.f i) = 9
        · have k4 : into Q (Q.adj x) (c.f i) ≤ 4 := Joint.nineFive k w.2 xi (by omega) dy
          omega
        omega
      · by_cases dy : degree Q (c.f i) = 9
        · have dx := c.size
          have good := SmallStar.reverse_nine lo cov xi (by omega) dy
          rw [SmallStar.compatible,fast_eq,fast_eq,c.codegree,c.commonHeavy lo] at no
          exact (Bool.false_ne_true (no.symm.trans good)).elim
        omega
      obtain ⟨y,z,s,bp,eq⟩ := fc p hp
      obtain ⟨j,jt⟩ := one_bit (g := g) touch
      rw [Nat.testBit_and,Bool.and_eq_true] at jt
      obtain ⟨out,dj⟩ := (off_light lo c eq j).mp jt.2
      exact Path128.large a f w n e bp (c.adj j) dj out xi
        (fun ip => Bool.false_ne_true (off.symm.trans ((eq i).mpr ip))) (Q.symm ((c.row i j).mp jt.1))
    omega
  omega

theorem ceiling_at (lo : MinEight Q) (top : ∀ i, degree Q i ≤ 12)
    (c : Chart Q x g m) (i : Fin g.rows.length) : degree Q (c.f i) ≤ 8 + ceil g m i := by
  have := top (c.f i)
  by_cases h : m.testBit i.val = true
  · rw [ceil,if_pos h]
    omega
  rw [ceil,if_neg h]
  have no : ¬ 9 ≤ degree Q (c.f i) := fun t => h ((c.heavy i).mpr t)
  have := lo _ ⟨_,Q.symm (c.adj i)⟩
  omega

end Erdos151.Order67.Master.Price128
