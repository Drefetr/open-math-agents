import Witness16.Balance
import Witness16.Omission

/-!
For the only residual order and excess the second price gives
12 q ≤ 23 F, impossible at (q,F) = (27,14).
-/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Lower33 Order67.Master
open scoped Classical

variable {Q : Host} {v : V}

open private cut_projection from order67_lean.master.SmallScreenWords

/-- A forced path is projected from a blocking word. This proof uses
only the cuts of the entry, with no membership in its list of masks. -/
theorem use_paths (k : K4Free Q) (m : Minimal Q) (dv : degree Q v ≤ 9)
    (paths : LightCovered Q) {d : SpokeData} (hd : d ∈ spokeData)
    (a : Frame Q v d.entry.group.rows) :
    covered d.entry.group (a.mask (fun _ => False)) = true := by
  let ch : Chart Q v d.entry.group (a.mask (fun _ => False)) :=
    a.chart (fun _ => False) d.entry.group.paths d.entry.group.masks
  have mem : d.entry ∈ quietEntries := by
    rw [← spoke_rows]
    exact List.mem_map.mpr ⟨d,hd,rfl⟩
  have ok := List.all_eq_true.mp quiet_checked _ mem
  simp only [WordEntry.ok,Bool.and_eq_true,beq_iff_eq] at ok
  have proj : Projection ch := by
    refine ⟨[],by simp,?_⟩
    intro p hp
    rw [ok.1.1.2] at hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact cut_projection ch t (List.all_eq_true.mp ok.1.2 t ht)
  have eight : MinEight Q := fun _ h => WitnessCore.minimum_degree k m h
  have all := (d.entry.group.accept_iff _).mp (ch.accepted dv eight (proj.forces k m.1) paths)
  simp only [covered,List.all_eq_true,Bool.or_eq_true]
  exact fun p hp i _ => all p hp i

theorem received_small (k : K4Free Q) (m : Minimal Q) (hv : support Q v)
    (dv : degree Q v ≤ 9) (paths : LightCovered Q) :
    12 ≤ received Q v + 23 * ((degree Q v : Int) - 8) := by
  have root := R13.root_strong k m hv
  obtain ⟨c,hc,⟨b⟩⟩ := Ten.numberBase Small.Case.rows Small.cases89 k root
    (fun _ e => m.two_triangles e) (small_census _ root.1 dv)
  obtain ⟨d,hd,h⟩ := screen_data hc
  have eq : c.rows = d.entry.group.rows := by
    have hp := h
    simp only [passes,Bool.and_eq_true,beq_iff_eq] at hp
    exact hp.1
  rw [eq] at b
  let a : Frame Q v d.entry.group.rows := ⟨b.f,b.inj,b.adj,b.onto,b.row⟩
  let ch : Chart Q v d.entry.group (a.mask (fun _ => False)) :=
    a.chart (fun _ => False) d.entry.group.paths d.entry.group.masks
  have price := (screen_at k m hv hd h a).2 (use_paths k m dv paths hd a)
  rw [transfer_chart k m ch,ch.size] at price
  exact price

theorem second_density (k : K4Free Q) (m : Minimal Q) (paths : LightCovered Q) :
    12 * (order Q : Int) ≤ 23 * exc Q := by
  have localPrice (v) : 12 * keep (support Q v) 1 ≤ received Q v + 23 * weight Q v := by
    by_cases hv : support Q v
    · simp only [weight,keep,hv,if_true,Int.mul_one]
      by_cases dv : degree Q v ≤ 9
      · exact received_small k m hv dv paths
      exact received_large (by omega)
    · have off : ∀ i, ¬ Q.adj v i := fun i e => hv ⟨i,e⟩
      simp [weight,keep,hv,isolated hv,received,Exterior41.neighbours,off]
  have sum := total_le localPrice
  rw [total_mul,indicator,total_add,cancellation,total_mul,sum_weight,Int.zero_add] at sum
  exact sum

theorem excess_sixteen (k : K4Free Q) (m : Minimal Q) (lo : 27 ≤ order Q) :
    16 ≤ exc Q := by
  by_contra fail
  obtain ⟨sz,ex,top⟩ := price_reduction k m lo (by omega)
  have := second_density k m (light_covered k m sz ex top)
  omega

end Erdos151.Witness16
