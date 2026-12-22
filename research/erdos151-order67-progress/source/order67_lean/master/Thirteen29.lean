import order67_lean.master.ThirteenSlots29
import order67_lean.master.ForcedStart29
import order67_lean.master.StarCore20

/-! Excluding degree thirteen in witnesses of order at most 29 with
at most 129 edges. The exterior contact estimate permits at most two
excess units in the link. A forced start deletes this entire link,
leaving too few edges for the failed prescription. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank Lower33 SmallStar
open scoped Classical
open private SmallStar.out_sub from order67_lean.master.StarCore20
open private SmallStar.remainder_edges from order67_lean.master.StarRemainder20
variable {G Q : Host} {x : V}

namespace Thirteen
private def heavy (Q : Host) (x : V) : Set67 := fun i => Q.adj x i ∧ degree Q i ≠ 8

private theorem excess (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 13)
    (b : neighbours Q (fun i => degree Q i) x ≤ 106) :
    count (heavy Q x) ≤ 2 ∧ ∀ i, Q.adj x i → degree Q i + count (heavy Q x) ≤ 11 := by
  let B := heavy Q x
  have charge (i : V) (xi : Q.adj x i) :
      (count B : Int) + (degree Q i : Int) ≤ 11 := by
    let a : Int := max 0 ((degree Q i : Int)-9)
    have p : (count (Q.adj x) : Int)*8 + (count B : Int) +
        (count (fun j => j = i) : Int)*a ≤ neighbours Q (fun j => degree Q j) x := by
      rw [← total_keep,← indicator,← total_keep,← total_add,← total_add]
      apply total_le
      intro j
      by_cases xj : Q.adj x j
      · have lo := WitnessCore.minimum_degree k m (show support Q j from ⟨x,Q.symm xj⟩)
        by_cases e : j = i
        · subst j
          simp only [a,B,heavy,keep,if_true,if_pos xi]
          split <;> omega
        simp only [B,heavy,keep,if_neg e,if_pos xj]
        split <;> omega
      have ne : j ≠ i := fun eq => xj (eq.symm ▸ xi)
      simp [B,heavy,keep,xj,ne]
    rw [count_singleton] at p
    change count (Q.adj x) = 13 at d
    unfold a at p
    omega
  constructor
  · by_cases some : ∃ i, B i
    · obtain ⟨i,h⟩ := some
      have := charge i h.1
      have lo := WitnessCore.minimum_degree k m (show support Q i from ⟨x,Q.symm h.1⟩)
      have := h.2
      change count B ≤ 2
      omega
    change count B ≤ 2
    rw [count_empty (fun i h => some ⟨i,h⟩)]
    omega
  intro i xi
  have := charge i xi
  change degree Q i + count B ≤ 11
  omega

private theorem empty (m : Minimal Q)
    (charge : ∀ i, Q.adj x i → degree Q i + count (heavy Q x) ≤ 11) (S : Set67)
    (sub : ∀ y, S y → Q.adj x y ∧ 9 ≤ degree Q y)
    (big : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) :
    ∀ i, ¬ S i := by
  intro i si
  have xi := (sub i si).1
  have c := charge i xi
  have b := big i si
  have low : 2 ≤ into Q (Q.adj x) i := by
    obtain ⟨u,v,ne,xu,iu,xv,iv⟩ := m.two_triangles xi
    apply Classical.byContradiction
    intro no
    exact ne (Exterior41.one (A := fun z => Q.adj x z ∧ Q.adj i z)
      (by omega : into Q (Q.adj x) i ≤ 1) ⟨xu,iu⟩ ⟨xv,iv⟩)
  have split : into Q (Q.adj x) i ≤ into Q (fun z => Q.adj x z ∧ ¬ S z) i + into Q S i := by
    apply count_cover_le
    intro j h
    by_cases sj : S j
    · exact .inr ⟨sj,h.2⟩
    exact .inl ⟨⟨h.1,sj⟩,h.2⟩
  have s (j : V) (h : S j) : heavy Q x j := ⟨(sub j h).1, by have := (sub j h).2; omega⟩
  have t : into Q S i + count (fun z => z = i) ≤ count (heavy Q x) :=
    count_disjoint_le (fun _ h => s _ h.1) (fun _ h => h.symm ▸ s i si)
      (fun _ h e => Q.loopless _ (e ▸ h.2))
  rw [count_singleton] at t
  omega

private theorem small (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 13)
    (limit : twice Q ≤ 258) (top : ∀ i, Q.adj x i → degree Q i ≤ 10) :
    edges (cut Q (PathRank.residual Q x)) ≤ 64 := by
  have h := SmallStar.remainder_edges Q x
  have low : neighbours Q (fun _ => 8) x ≤ neighbours Q (fun i => degree Q i) x :=
    neighbours_le fun i e => Int.ofNat_le.mpr
      (WitnessCore.minimum_degree k m (show support Q i from ⟨x,Q.symm e⟩))
  have up : linkPairs Q x ≤ neighbours Q (fun _ => 6) x := by
    rw [link_into]
    apply neighbours_le
    intro i xi
    have a : into Q (Q.adj i) x + 4 ≤ degree Q i :=
      (R13.root_strong k m (show support Q i from ⟨x,Q.symm xi⟩)).codegree k (Q.symm xi)
    have eq : into Q (Q.adj i) x = into Q (Q.adj x) i := by
      apply congrArg count
      funext z
      exact propext And.comm
    have := top i xi
    omega
  rw [neighbours_const] at low up
  omega

theorem exclude (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q ≤ 29)
    (budget : twice Q ≤ 258) (d : degree Q x = 13) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have m := w.2
  have b := exterior_limit f w d
  obtain ⟨few,charge⟩ := excess k m d (by omega)
  have top (i) (xi : Q.adj x i) : degree Q i ≤ 10 := by
    have := charge i xi
    by_cases e : degree Q i = 8
    · omega
    have : count (fun j => j = i) ≤ count (heavy Q x) :=
      count_mono (fun _ h => h.symm ▸ (show heavy Q x i from ⟨xi,e⟩))
    rw [count_singleton] at this
    omega
  obtain ⟨v,e,absent⟩ := forced_start k m d few
  have fail := NineStart.forced k m e absent (fun S sub =>
    empty m charge S (fun i h => ⟨(sub i h).1,(sub i h).2.2⟩))
  let R := PathRank.residual Q x
  have tf : NoTriangle (cut Q R) (prescribed Q x v) :=
    fun i j l b c t tri => k v i j l b.1 c.1 t.1 (tri.mono (cut_sub ..))
  obtain ⟨K,u,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q R))
    ((unrestricted m e).mono (SmallStar.out_sub e)) tf fail
  have nine : count (prescribed Q x v) ≤ 9 := by
    have p : count (prescribed Q x v) + count (fun i => i = x) ≤ degree Q v :=
      count_disjoint_le (fun _ h => h.1) (fun _ eq => eq.symm ▸ Q.symm e)
        (fun _ h => h.2.1)
    rw [count_singleton] at p
    have := top v e
    omega
  have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle nine r.bad
  rw [twice_edges] at p
  have c := (le_edges u).trans (small k m d budget top)
  omega
end Thirteen

theorem twelve29 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 29) (e : exc Q ≤ 26) (x : V) : degree Q x ≤ 12 := by
  have := degree_mono (w.1.trans (marked_sub G)) x
  have := degree_le f.free f.cap x
  unfold exc at e
  exact Classical.byContradiction fun no => Thirteen.exclude a f w (by omega) (by omega)
    (x := x) (by omega)

theorem twelve28 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28) (e : exc Q ≤ 28) (x : V) : degree Q x ≤ 12 := by
  have := degree_mono (w.1.trans (marked_sub G)) x
  have := degree_le f.free f.cap x
  unfold exc at e
  exact Classical.byContradiction fun no => Thirteen.exclude a f w (by omega) (by omega)
    (x := x) (by omega)

end Erdos151.Order67.Master
