import FirstBounds177
import FirstObstruction177

/-! Final integer comparisons for the projected sharp profile test.
    This screen is separate from the unconditional price obstruction. -/
namespace Erdos151.Cap21.Paired.FirstScreen
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.Adaptive.Trial (initial)
open Erdos151.PriceCheck.Paired.Live
open Layers (branches Branch)
open Fork (choices Support)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def screen (f : Support) (b : Branch) : Bool :=
  table.any fun t => decide (t.1 ≤ if f.high then 13 else 11) &&
    t.2.all fun r => decide (r.target b ≤ r.total)

/-- Check the same 203 branch decisions, retaining one common score
    across all nine tests. -/
theorem screen177 :
    (choices.all fun f => (branches 35).all fun b =>
      !Fork.region f b || (screen f b == First.region f b)) = true := by
  decide +kernel

theorem table_range (z : ℤ) (lo : -20 ≤ z) (hi : z ≤ 13) : ∃ band, (z,band) ∈ table := by
  have eq : table.map Prod.fst = (List.range 34).map (fun i : ℕ => (i:ℤ)-20) := by decide +kernel
  have hz : z ∈ table.map Prod.fst := by
    rw [eq]
    exact List.mem_map.mpr ⟨(z+20).toNat,List.mem_range.mpr (show (z+20).toNat < 34 by omega),by omega⟩
  obtain ⟨⟨_,band⟩,mem,rfl⟩ := List.mem_map.mp hz
  exact ⟨band,mem⟩

/-- The host-price hypotheses below are replayed externally. This
    theorem isolates exactly where those column bounds are needed. -/
theorem restrict177 {b : Branch} {f : Support} {D L U}
    (vb : b.valid 35) (old : Fork.region f b) (profile : jointFirst b f 177 D L U true)
    (bounds : ∀ x, firstUnit D L x → ∀ band, (initial x - 26,band) ∈ table →
      ∀ r ∈ band, ∃ charge, Bound.valid r b D L U x charge) :
    First.region f b := by
  have live : jointLive 177 D L U := profile.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have h := live.1.1.1
  obtain ⟨x,unit⟩ := (firstTest_iff h.2.1.1).mp profile.2
  obtain ⟨lo,hi⟩ := score_range h profile.1.2.1 unit
  obtain ⟨band,mem⟩ := table_range _ lo (by split at hi <;> omega)
  have good : screen f b := by
    refine List.any_eq_true.mpr ⟨_,mem,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hi,List.all_eq_true.mpr fun r hr => ?_⟩⟩
    obtain ⟨_,ok⟩ := bounds x unit band mem r hr
    exact decide_eq_true (Bound.necessary h unit ok)
  have same := List.all_eq_true.mp (List.all_eq_true.mp screen177 f (Fork.mem_choices f))
    b (Layers.mem_branches.mpr vb)
  simpa [old,good] using same

#print axioms screen177
#print axioms table_range
#print axioms restrict177
end Erdos151.Cap21.Paired.FirstScreen
