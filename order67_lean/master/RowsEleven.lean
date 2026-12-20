import order67_lean.master.SelectEleven
import order67_lean.master.InsideCounts
import order67_lean.master.UseEleven

/-! Realize the inside-link column of each of the eleven vertices. -/
namespace Erdos151.Order67.Master.ElevenLP
open Reduction Exterior41 PathRank
open scoped Classical
open private Eleven.zeroEdges from order67_lean.pathrank.Eleven
variable {G Q : Host} {T : Set67} {p : Rates} {free : Bool} {lim : Int}

def lows (Q : Host) (T : Set67) : Set67 := fun j => T j ∧ degree Q j = 8
def highs (Q : Host) (T : Set67) : Set67 := fun j => T j ∧ ¬ degree Q j = 8

theorem split (Q : Host) (T : Set67) : count (lows Q T) + count (highs Q T) = count T := by
  refine Nat.le_antisymm (count_disjoint_le (fun _ a => a.1) (fun _ a => a.1)
    (fun _ a b => b.2 a.2)) (count_cover_le ?_)
  exact fun i h => (Classical.em (degree Q i = 8)).imp (fun d => ⟨h,d⟩) (fun d => ⟨h,d⟩)

private theorem low_at (Q : Host) (T : Set67) (i : V) :
    lows Q (atN Q T i) = atN Q (lows Q T) i :=
  funext fun _ => propext and_assoc

private theorem high_at (Q : Host) (T : Set67) (i : V) :
    highs Q (atN Q T i) = atN Q (highs Q T) i :=
  funext fun _ => propext and_assoc

theorem split_degree (Q : Host) (T : Set67) (i : V) (mem : T i) :
    degC Q (lows Q T) i + degC Q (highs Q T) i = (degree (cut Q T) i : Int) := by
  have sub : count (atN Q T i) = degree (cut Q T) i :=
    Nat.le_antisymm (count_mono fun _ a => ⟨a.1,mem,a.2⟩) (count_mono fun _ a => ⟨a.1,a.2.2⟩)
  have eq := split Q (atN Q T i)
  unfold degC
  rw [← sub,← eq,Int.natCast_add]
  rw [low_at,high_at]

private theorem cap_class {S : Set67} (i : V) (h : S i) :
    degC Q S i < count S := by
  have u : count (atN Q S i) < count S :=
    count_lt (fun _ t => t.2) h (fun t => Q.loopless _ t.1)
  exact Int.ofNat_lt.mpr u

private theorem cap_all {S : Set67} (i : V) :
    degC Q S i ≤ count S := by
  have u : count (atN Q S i) ≤ count S := count_mono fun _ t => t.2
  exact Int.ofNat_le.mpr u

set_option maxHeartbeats 1200000 in
theorem permitted (f : Facts G) (w : Witness G Q) (cov : CatalogueCover Q)
    (sup : ∀ i, T i → support Q i) (sz : count T = 11)
    (valid : Ready Q (lows Q T) (highs Q T) p free lim)
    (i : V) (mem : T i) :
    Permitted (count (lows Q T)) (count (highs Q T)) free (degree Q i)
      (degC Q (lows Q T) i) (degC Q (highs Q T) i)
      (edges (cut Q (atN Q (lows Q T) i))) (edges (cut Q (atN Q (highs Q T) i)))
      (tr Q (lows Q T) (highs Q T) i) := by
  let S := atN Q T i
  have sub : ∀ j, S j → Q.adj i j := fun _ h => h.1
  have l : lows Q S = atN Q (lows Q T) i := low_at Q T i
  have h : highs Q S = atN Q (highs Q T) i := high_at Q T i
  have k := f.free.mono (w.1.trans (marked_sub G))
  have eight : MinEight Q := fun _ s => WitnessCore.minimum_degree k w.2 s
  refine ⟨Int.ofNat_le.mpr (eight i (sup _ mem)),Int.natCast_nonneg _,Int.natCast_nonneg _,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [split_degree _ _ _ mem]
    exact Int.ofNat_le.mpr (degree_mono (cut_sub ..) i)
  · rw [split_degree _ _ _ mem]
    have a : degree (cut Q T) i < count T :=
      count_lt (fun _ e => e.2.2) mem (fun e => Q.loopless _ e.1)
    omega
  · by_cases d : degree Q i = 8
    · rw [if_pos (show (degree Q i : Int) = 8 by omega)]
      exact ⟨cap_class i ⟨mem,d⟩,cap_all i⟩
    rw [if_neg (show (degree Q i : Int) ≠ 8 by omega)]
    exact ⟨cap_all i,cap_class i ⟨mem,d⟩⟩
  · intro fr d
    have a : lows Q T i := ⟨mem,by omega⟩
    apply Eleven.zeroEdges
    intro j y z u adj
    exact valid.2.2 fr i j z ⟨⟨y.1,a,y.2⟩,⟨adj,y.2,u.2⟩,Q.symm u.1,u.2,a⟩
  · intro d n
    have eq : count (highs Q S) = 2 := by rw [h]; unfold degC at n;omega
    have line := pair_light k eight (cov.pair eight) (i := i) (by omega) S sub eq
    unfold degC tr
    rw [← l,← h]
    exact line
  unfold degC tr
  rw [← l,← h]
  exact inside_counts f w cov i S sub

end Erdos151.Order67.Master.ElevenLP
