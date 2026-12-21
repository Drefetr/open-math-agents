import order67_lean.master.PathProfit125

/-! The initial masks and every profitable path are certified on the
actual witness at order 28, excess at most 26. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank Price124
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private Price124.initial from order67_lean.master.PathTest124
variable {G Q : Host} {x : V} {g : Group} {m : Nat}

theorem paths_ok (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 26) (c : Chart Q x g m) (fc : Forces c) : good g m = true := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have top := twelve28 a f w n (by omega)
  have M : edges Q ≤ 125 := by
    rw [exc,twice_edges] at e
    omega
  exact paths_initial k w.2 c fc (fun _ _ _ _ _ p => Path125.short a k w.2 n M top p)

theorem path_safe (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 26) (c : Chart Q x g m) (fc : Forces c)
    (l u : Vec g) (lo : ∀ i, 8 + l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8 + u i)
    (ok : Price125.badPaths g m l u = true) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have top := twelve28 a f w n (by omega)
  have M : edges Q ≤ 125 := by
    rw [exc,twice_edges] at e
    omega
  obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨y,b,t,bp,eq⟩ := fc p hp
  obtain ⟨H,r⟩ := bp.core w.2
  let z := (List.finRange g.rows.length).foldl (pathStep g u p) (missing g m p)
  have safe : sound H c z := propagate k r eq u hi _ (Price124.initial k w.2 c r eq)
  have less := under r safe
  have cap := Path125.short a k w.2 n M top r
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with big|⟨two,underpaid⟩
  · change 2 < fast g.rows.length z at big
    omega
  change 2 ≤ fast g.rows.length z at two
  change profit g l p z < 17032 + 1524*(dropFee g l z - 26) at underpaid
  have size : count (omitted Q H) = 3 := by omega
  have := drop_price c r safe size two l lo
  have := profit_bound c r eq safe size two top l lo
  have := score_bound a k w.2 n M top r size
  omega
theorem floor_at (_a : Local) (f : Facts G) (w : Witness G Q) (_n : order Q = 28)
    (_e : exc Q ≤ 26) (d : degree Q x ≤ 9) (cov : CatalogueCover Q) (c : Chart Q x g m) (_fc : Forces c)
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

end Erdos151.Order67.Master.Price125
#print axioms Erdos151.Order67.Master.Price125.path_safe
