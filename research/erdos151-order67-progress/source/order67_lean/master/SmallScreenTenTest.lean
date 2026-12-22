import order67_lean.master.SmallScreenTenBranch
import order67_lean.master.SmallScreenEndpoint

/-! The price argument only needs the remaining 50 exclusions on 26
ten-position links. All other ten-position links are handled using
the heavy positions alone. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank LowerDensity
open scoped Classical

variable {Q G : Host} {v : V}

/-- The only price clauses still needing a two-star argument. -/
def BranchScreens (Q : Host) : Prop :=
  ∀ x, degree Q x = 10 → ∀ p ∈ tenBranches, ∀ a : Ten.Frame Q x p.rows,
    ∀ s ∈ p.rest, ∃ i : Fin p.rows.length, i.val ∈ s ∧ 9 ≤ degree Q (a.f i)

private theorem branch_bound (k : K4Free Q) (m : Minimal Q) (dv : degree Q v = 10)
    (screens : BranchScreens Q) {p : PriceBranch} (hp : p ∈ tenBranches)
    (a : Ten.Frame Q v p.rows) : score Q v < 3776 := by
  have checks := List.all_eq_true.mp ten_branches_checked p hp
  unfold PriceBranch.checked at checks
  rw [Bool.and_eq_true] at checks
  let frame : Frame Q v p.rows := ⟨a.f,a.inj,a.adj,a.onto,a.row⟩
  let mask := frame.mask (fun _ => False)
  let ch : Chart Q v (⟨p.rows,[]⟩ : Ten.Case).group mask := frame.chart (fun _ => False) [] []
  have all : Ten.Hits mask p.clauses := by
    intro s hs
    rcases List.mem_append.mp hs with force|test
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp force
      obtain ⟨i,_,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp checks.2 j hj)
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
      refine ⟨i.val,List.mem_singleton.mpr hit.1,(ch.heavy i).mpr ?_⟩
      rcases hit.2 with big|⟨four,w⟩
      · have ij := Q.symm (a.adj i)
        have il := (R13.root_strong k m (show support Q (a.f i) from ⟨v,ij⟩)).codegree k ij
        have eq : bits p.rows.length (p.rows.get i) = count (fun z => Q.adj (a.f i) z ∧ Q.adj v z) := by
          simpa only [joint,and_true] using! (ch.codegree i).trans (joint_swap Q v (a.f i) (fun _ => True))
        change 9 ≤ degree Q (a.f i)
        omega
      obtain ⟨d,_,ok⟩ := List.any_eq_true.mp w
      rw [Bool.and_eq_true,beq_iff_eq] at ok
      exact spoke_forces k m frame i four d ok.2 ok.1
    obtain ⟨i,hi,w⟩ := screens v dv p hp a s test
    exact ⟨i.val,hi,(ch.heavy i).mpr w⟩
  obtain ⟨u,sub,lt⟩ := Ten.branch_sound p.rows checks.1 all (by simp [Ten.Contains])
  have top : score Q v ≤ (Ten.limit p.rows u : Int) :=
    Ten.transfer (c := ⟨p.rows,[]⟩) ch (fun _ h => WitnessCore.minimum_degree k m h)
      (by omega) sub
  omega

/-- Kernel pricing using the 26-link input. -/
theorem branch_ten_test (k : K4Free Q) (m : Minimal Q) (ten : Ten.Census)
    (screens : BranchScreens Q) : TenTest Q := by
  intro v dv _
  have hv : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨c,hc,⟨a⟩⟩ := Ten.number k (R13.root_strong k m hv)
    (fun _ e => m.two_triangles e) dv ten
  have covered := List.all_eq_true.mp ten_branches_cover c hc
  rw [Bool.or_eq_true] at covered
  rcases covered with empty|some
  · let frame : Frame Q v c.rows := ⟨a.f,a.inj,a.adj,a.onto,a.row⟩
    have no : c.clauses = [] := List.isEmpty_iff.mp empty
    exact Ten.score_lt (c := c) (frame.chart (fun _ => False) [] [])
      (fun _ h => WitnessCore.minimum_degree k m h) dv (List.all_eq_true.mp Ten.checked c hc)
      (by simp [Ten.Hits,no])
  obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp some
  have f : Ten.Frame Q v p.rows := (eq_of_beq eq).symm ▸ a
  exact branch_bound k m dv screens hp f

end Erdos151.Order67.Master
