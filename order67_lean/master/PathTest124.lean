import order67_lean.master.LateFive
import order67_lean.master.PathMask124
import order67_lean.master.Thirteen29

/-! Transfer the path omissions and reverse incidence labels to the
initial intervals of the finite star check. -/
namespace Erdos151.Order67.Master.Price124
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private PriceSmall.bit_eq from order67_lean.master.SmallPrice20Chart
variable {G Q : Host} {x : V} {g : Group} {m : Nat}

open private degree_partition from order67_lean.pathrank.Accounting

private theorem all_bits (g : Group) (j : Fin g.rows.length) : (full g).testBit j.val = true :=
  (Nat.testBit_two_pow_sub_one g.rows.length j.val).trans (decide_eq_true j.isLt)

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

private theorem initial {H : Host} {y b t : V} {p : Nat} (k : K4Free Q)
    (minQ : Minimal Q) (c : Chart Q x g m) (r : PathCore Q H x y b t)
    (eq : ∀ i : Fin g.rows.length, p.testBit i.val = true ↔ pathSet y b t (c.f i)) :
    sound H c (missing g m p) := by
  rintro _ ⟨i,rfl,h⟩
  have low : MinEight Q := fun _ s => WitnessCore.minimum_degree k minQ s
  obtain ⟨out,di⟩ := (off_light low c eq i).mp h
  exact ⟨⟨_,Q.symm (c.adj i)⟩,r.omitted k (c.adj i) di out⟩

def Short (Q : Host) : Prop := ∀ ⦃H : Host⦄ ⦃v y b t : V⦄,
  PathCore Q H v y b t → count (omitted Q H) ≤ 3

def Seven (Q : Host) : Prop := ∀ ⦃H : Host⦄ ⦃v y b t : V⦄,
  PathCore Q H v y b t → count (omitted Q H) = 3 →
  keptDegree Q H y ≤ 7 ∧ keptDegree Q H b ≤ 7 ∧ keptDegree Q H t ≤ 7

theorem paths_initial (k : K4Free Q) (minQ : Minimal Q) (c : Chart Q x g m)
    (fc : Forces c) (short : Short Q) : good g m = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨y,b,t,bp,eq⟩ := fc p hp
  obtain ⟨H,r⟩ := bp.core minQ
  have := under r (initial k minQ c r eq)
  have := short r
  apply decide_eq_true
  omega

theorem path_test (k : K4Free Q) (minQ : Minimal Q) (c : Chart Q x g m)
    (fc : Forces c) (short : Short Q) (seven : Seven Q)
    (l u : Vec g) (lo : ∀ i, 8 + l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8 + u i)
    (ok : badPaths g m l u = true) : False := by
  obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨y,b,t,bp,eq⟩ := fc p hp
  obtain ⟨H,r⟩ := bp.core minQ
  let z := (List.finRange g.rows.length).foldl (pathStep g u p) (missing g m p)
  have safe : sound H c z := propagate k r eq u hi _ (initial k minQ c r eq)
  have less := under r safe
  have cap := short r
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hit
  rcases hit with big|⟨two,i,_,pin,small⟩
  · change 2 < fast g.rows.length z at big
    omega
  change 2 ≤ fast g.rows.length z at two
  change fast g.rows.length (g.rows.get i &&& z) < l i at small
  obtain ⟨sy,sb,st⟩ := seven r (by omega)
  have inpath := (eq i).mp pin
  have si : support H (c.f i) ∧ keptDegree Q H (c.f i) ≤ 7 := by
    rcases inpath with iy|ib|it
    · rw [iy]
      exact ⟨⟨_,r.xy⟩,sy⟩
    · rw [ib]
      exact ⟨⟨_,r.yz⟩,sb⟩
    rw [it]
    exact ⟨⟨_,H.symm r.yz⟩,st⟩
  have actual := si.2
  rw [keptDegree,inside_degree si.1] at actual
  have := exact_row r safe cap two i
  have := degree_partition Q H (c.f i)
  have := lo i
  omega

theorem floor_at (_a : Local) (f : Facts G) (w : Witness G Q) (_n : order Q = 28)
    (_e : exc Q ≤ 24) (d : degree Q x ≤ 9) (cov : CatalogueCover Q) (c : Chart Q x g m) (_fc : Forces c)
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
        decide_eq_true_eq] at test
      rcases test with deg|⟨eight,no⟩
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

end Erdos151.Order67.Master.Price124
