import Witness16.MaskChecks
import Witness16.Eliminate
import order67_lean.master.OrbitRun

/-!
Eliminate the degree-eight and degree-nine screens as assumptions of
the path-rank price tests. The existing degree-ten game is unchanged.
-/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Master Order67.Master.PairGame
open scoped Classical

variable {Q : Host} {v : V} {r : List Nat}

theorem mask_size (a : Frame Q v r) : a.mask (fun _ => False) < 2^r.length := by
  have low (L : List (Slot r)) :
      L.foldr (fun i b => (2^i.val : Nat) ||| b) 0 < 2^r.length := by
    induction L with
    | nil => exact Nat.two_pow_pos _
    | cons i L ih => exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih
  have bound (X : Set67) : a.mask X < 2^r.length :=
    low ((List.finRange r.length).filter fun i => decide (X (a.f i) ∨ 9 ≤ degree Q (a.f i)))
  exact bound _

theorem screen_at (k : K4Free Q) (m : Minimal Q) (hv : support Q v)
    {d : SpokeData} (hd : d ∈ spokeData) {c : Small.Case} (pass : passes c d = true)
    (a : Frame Q v d.entry.group.rows) :
    let mask := a.mask (fun _ => False)
    Small.hit mask c.clauses = true ∧ (covered d.entry.group mask = true →
      12 ≤ balance d.entry.group.rows mask + 23*((d.entry.group.rows.length : Int) - 8)) := by
  have pos : 0 < d.entry.group.rows.length := by
    rw [(a.chart (fun _ => False) [] []).size]
    have := WitnessCore.minimum_degree k m hv
    omega
  have sites := sites_meet (light_sites k m hd a)
  simp only [passes,Bool.and_eq_true] at pass
  have ok := List.all_eq_true.mp pass.2 _ (List.mem_range.mpr (mask_size a))
  simp only [List.all_append,sites,games_meet k m a,newClauses k m a pos,
    Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
  refine ⟨ok.1,fun h => ?_⟩
  simpa only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ok.2

theorem screen (k : K4Free Q) (m : Minimal Q) (hv : support Q v)
    {c : Small.Case} (hc : c ∈ Small.cases89) (a : Frame Q v c.rows) :
    Small.hit (a.mask (fun _ => False)) c.clauses = true := by
  obtain ⟨d,hd,h⟩ := screen_data hc
  have eq : c.rows = d.entry.group.rows := by
    have hp := h
    simp only [passes,Bool.and_eq_true,beq_iff_eq] at hp
    exact hp.1
  generalize c.rows = r at eq a
  subst r
  exact (screen_at k m hv hd h a).1

theorem screens (k : K4Free Q) (m : Minimal Q) : Small.Screens Q := by
  intro v hv _ c hc a s hs _
  let b : Frame Q v c.rows := ⟨a.f,a.inj,a.adj,a.onto,a.row⟩
  let mask := b.mask (fun _ => False)
  have hit : mask &&& s ≠ 0 := bne_iff_ne.mp (List.all_eq_true.mp (screen k m hv hc b) s hs)
  by_contra no
  apply hit
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases lt : i < c.rows.length
  · cases l : mask.testBit i <;> cases r : s.testBit i <;> try rfl
    exact (no ⟨⟨i,lt⟩,r,((b.chart (fun _ => False) [] []).heavy ⟨i,lt⟩).mp l⟩).elim
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_size b)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lt)))]
  rfl

theorem priceTests (k : K4Free Q) (m : Minimal Q) : PriceTests Q :=
  ⟨Small.nineLocal k m small_census (screens k m),
    branch_ten_test k m ten_census (ten_branch_screens k m)⟩

end Erdos151.Witness16
