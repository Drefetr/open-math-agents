import order67_lean.master.StarMask125
import order67_lean.master.Thirteen29

/-! A start which loses the centre bounds the cost of every
partial closure. All eight starts cannot close simultaneously. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank Price124
open scoped Classical
open private avoids add_safe from order67_lean.master.Start124
variable {Q G : Host} {x v : V} {g : Group} {m : Nat}

theorem pick (k : K4Free Q) (m : Minimal Q) (d : degree Q x ≤ 9)
    (e : Q.adj x v) (test : degree Q x = 8 ∨ ∃ y, Q.adj x y ∧ Q.adj v y ∧ degree Q y = 8) :
    ∃ H, Sub H (minus Q v) ∧ Failure.Critical H (prescribed Q x v) ∧ ¬ support H x ∧
      ∀ i, Q.adj x i → support H i →
        9 + into Q (fun z => Q.adj x z ∧ ¬ support H z) i ≤ degree Q i := by
  have tri : NoTriangle (minus Q v) (prescribed Q x v) :=
    fun i j l a b c t => k v i j l a.1 b.1 c.1 (t.mono (cut_sub ..))
  obtain ⟨H,sub,p⟩ := Failure.minimise_fixed (k.mono (cut_sub ..)) (unrestricted m e)
    tri (failed k m e)
  have su : Sub H Q := sub.trans (cut_sub ..)
  have missing (i : V) (iv : Q.adj i v) : degree H i < degree Q i :=
    count_lt (fun _ h => su h) iv (fun h => (sub h).2.2 rfl)
  have survives (i) (xi : Q.adj x i) (si : support H i) : 8 ≤ degree H i :=
    p.eight ⟨si,fun h => h.2.2 xi⟩
  have root : ¬ support H x := by
    intro sx
    have low := p.eight (v := x) ⟨sx,fun h => h.2.1 rfl⟩
    have mx := missing x e
    rcases test with eight|touch
    · omega
    obtain ⟨y,xy,vy,dy⟩ := touch
    have off : ¬ support H y := by
      intro sy
      have := missing y (Q.symm vy)
      have := survives y xy sy
      omega
    let X := fun i => Q.adj x i ∧ i ≠ v
    have lo : degree H x < count X := count_lt (fun _ h => ⟨su h,(sub h).2.2⟩)
      ⟨xy,fun h => Q.loopless v (h ▸ vy)⟩ (fun h => off ⟨_,H.symm h⟩)
    have hi : count X < degree Q x := count_lt (fun _ h => h.1) e (fun h => h.2 rfl)
    omega
  refine ⟨H,sub,p,root,?_⟩
  intro i xi si
  have lo := survives i xi si
  let R := fun z => Q.adj i z ∧ z ≠ x
  have sm : count R < degree Q i :=
    count_lt (fun _ h => h.1) (Q.symm xi) (fun h => h.2 rfl)
  have sum : degree H i + into Q (fun z => Q.adj x z ∧ ¬ support H z) i ≤ count R := by
    apply count_disjoint_le
    · exact fun j h => ⟨su h,fun eq => root (eq ▸ (show support H j from ⟨_,H.symm h⟩))⟩
    · exact fun _ h => ⟨h.2,fun eq => Q.loopless x (eq ▸ h.1.1)⟩
    exact fun _ h a => a.1.2 ⟨_,H.symm h⟩
  omega

theorem partial_loss (a : Local) (k : K4Free Q) (mi : Minimal Q) (M : edges Q ≤ 125)
    (top : ∀ y, degree Q y ≤ 12) (small : degree Q x ≤ 9) (c : Chart Q x g m) (l u : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (i : Fin g.rows.length) (run : blocked g m l u i = true) : False := by
  have d := c.size
  have light (j : Fin g.rows.length) (hj : (full g ^^^ m).testBit j.val = true) :
      degree Q (c.f j) = 8 := by
    have low := WitnessCore.minimum_degree k mi (show support Q (c.f j) from ⟨_,Q.symm (c.adj j)⟩)
    have no : ¬ 9 ≤ degree Q (c.f j) := by
      intro t
      simp [Nat.testBit_xor,all_bits g j,(c.heavy j).mpr t] at hj
    omega
  simp only [blocked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at run
  obtain ⟨test,wrong⟩ := run
  obtain ⟨H,sub,p,root,bound⟩ := pick k mi (by omega) (c.adj i) (by
    rcases test with eight|touch
    · exact Or.inl (by omega)
    obtain ⟨j,h⟩ := one_bit (g := g) touch
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact Or.inr ⟨c.f j,c.adj j,(c.row i j).mp h.1,light j h.2⟩)
  have init : avoids c (support H) ((full g ^^^ m) ||| 2 ^ i.val) := by
    apply add_safe
    · intro j hj sj
      have := light j hj
      have := bound _ (c.adj j) sj
      omega
    rintro ⟨_,v⟩
    exact (sub v).2.1 rfl
  exact (Int.not_lt_of_ge (pay a mi M (top _) (c.adj i) sub p root c l lo _
    (grow_safe c u hi bound _ 9 init))) wrong

theorem star_safe (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 26) (small : degree Q x ≤ 9) (c : Chart Q x g m) (_fc : Forces c)
    (l u : Vec g) (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (ok : badStar g m l u = true) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
  have top := twelve28 a f w n (by omega)
  have M : edges Q ≤ 125 := by rw [exc,twice_edges] at e; omega
  simp only [badStar,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at ok
  rcases ok with ⟨i,_,run⟩|⟨eq,all⟩
  · exact partial_loss a k w.2 M top small c l u lo hi i run
  have d := c.size.symm.trans eq
  apply SmallStar.closed_star28 a k w.2 (by omega) d (SmallStar.presc_size12 w.2 top) _
    (SmallStar.budget_eight k w.2 cov d (by omega)) (SmallStar.eight_balance cov d (by omega))
  intro v xv
  obtain ⟨j,rfl⟩ := c.onto v xv
  exact closed k w.2 (by omega) c hi (List.all_eq_true.mp all j (List.mem_finRange j))

end Erdos151.Order67.Master.Price125
