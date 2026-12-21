import order67_lean.master.StarForcing38
import order67_lean.master.ClosedStar28
import order67_lean.master.LinkHigh37
import order67_lean.floor125.Survival

/-! The only possible large link with 65 edges left outside its
closed star has degree ten and excess at most two. Then a light
position has at least four neighbours in the link. -/
namespace Erdos151.Order67.Master.LargeStar
open Reduction Exterior41 PathRank Price20 SmallStar
open scoped Classical
open private out_sub from order67_lean.master.StarCore20
variable {Q H : Host} {x v : V} {S : Set67}

theorem weight_lower (k : K4Free Q) (m : Minimal Q) (e : Q.adj x v) :
    0 ≤ weight Q v := by
  have := WitnessCore.minimum_degree k m (show support Q v from ⟨_,Q.symm e⟩)
  rw [incident_weight e]
  omega

theorem heavy_size (k : K4Free Q) (m : Minimal Q) (x : V) :
    (count (heavy Q x) : Int) ≤ excess Q x := by
  rw [← indicator]
  unfold excess neighbours
  apply total_le
  intro i
  by_cases e : Q.adj x i
  · have := weight_lower k m e
    rw [incident_weight e] at this
    simp [keep,heavy,e,incident_weight e]
    split <;> omega
  simp [keep,heavy,e]

theorem common_lower (m : Minimal Q) (e : Q.adj x v) :
    2 ≤ into Q (Q.adj x) v := by
  obtain ⟨i,j,ne,xi,vi,xj,vj⟩ := m.two_triangles e
  have h : count (fun y => y = i) + count (fun y => y = j) ≤ into Q (Q.adj x) v :=
    count_disjoint_le (fun _ a => a.symm ▸ ⟨xi,vi⟩) (fun _ a => a.symm ▸ ⟨xj,vj⟩)
      (fun _ a b => ne (a.symm.trans b))
  rwa [count_singleton,count_singleton] at h

theorem rem_large (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (d : 10 ≤ degree Q x) (r : 65 ≤ edges (cut Q (PathRank.residual Q x))) :
    degree Q x = 10 ∧ excess Q x ≤ 2 ∧ edges (cut Q (PathRank.residual Q x)) ≤ 66 ∧
      ∃ i, Q.adj x i ∧ degree Q i = 8 ∧ 4 ≤ into Q (Q.adj x) i := by
  have lim : linkPairs Q x ≤ (degree Q x:Int)*4 + excess Q x := by
    rw [link_into,← neighbours_const,excess,← neighbours_add]
    apply neighbours_le
    intro i e
    rw [incident_weight e]
    have := link_gap k m e
    omega
  have paid : edges (cut Q (PathRank.residual Q x)) =
      edges Q - 8 * degree Q x - excess Q x + edges (cut Q (Q.adj x)) :=
    Floor125.rem_edges Q x
  have pos := heavy_size k m x
  have eq : linkPairs Q x = 2 * edges (cut Q (Q.adj x)) := twice_edges _
  refine ⟨by omega,by omega,by omega,?_⟩
  by_contra bad
  have cap : linkPairs Q x ≤ (degree Q x:Int)*3 + 2*excess Q x := by
    rw [link_into,← neighbours_const,excess,← neighbours_mul,← neighbours_add]
    apply neighbours_le
    intro i e
    rw [incident_weight e]
    have := link_gap k m e
    have := WitnessCore.minimum_degree k m (show support Q i from ⟨_,Q.symm e⟩)
    have no : degree Q i = 8 → ¬ 4 ≤ into Q (Q.adj x) i := fun h hc => bad ⟨i,e,h,hc⟩
    omega
  omega

theorem no_remainder (k : K4Free Q) (m : Minimal Q) (small : excess Q x ≤ 2)
    (sub : ∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y)
    (need : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y)
    (y : V) (hy : S y) : False := by
  have val := need y hy
  have e := (sub y hy).1
  have room : (count S : Int) + (count (fun i => i = y):Int)*((degree Q y:Int)-9) ≤ excess Q x := by
    rw [← indicator,← total_keep,← total_add]
    unfold excess neighbours
    apply total_le
    intro i
    by_cases h : i = y
    · subst i
      simp [keep,hy,e,incident_weight e]
      omega
    by_cases s : S i
    · obtain ⟨xi,_,hi⟩ := sub i s
      simp [keep,h,s,xi,incident_weight xi]
      omega
    by_cases t : Q.adj x i
    · simpa [keep,h,s,t] using weight_lower k m t
    simp [keep,h,s,t]
  rw [count_singleton] at room
  let A := fun i => Q.adj x i ∧ Q.adj y i ∨ i = y
  have lo : into Q (Q.adj x) y + count (fun i => i = y) ≤ count A :=
    count_disjoint_le (fun _ a => Or.inl a) (fun _ b => Or.inr b)
      (fun _ a b => Q.loopless y (b ▸ a.2))
  have hi : count A ≤ count S + into Q (fun z => Q.adj x z ∧ ¬ S z) y := by
    apply count_cover_le
    rintro i (a|rfl)
    · exact (Classical.em (S i)).imp_right fun n => ⟨⟨a.1,n⟩,a.2⟩
    exact Or.inl hy
  rw [count_singleton] at lo
  have := common_lower m e
  omega

theorem closure_cost (a : Local) (k : K4Free Q) (m : Minimal Q)
    (e : Q.adj x v) (sz : count (prescribed Q x v) ≤ 9)
    (bad : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x v)) :
    65 ≤ edges (cut Q (PathRank.residual Q x)) ∧
      (edges (cut Q (PathRank.residual Q x)) ≤ 73 → 4 ≤ count (prescribed Q x v)) := by
  let R := PathRank.residual Q x
  have tf : NoTriangle (cut Q R) (prescribed Q x v) :=
    fun i j l b c t tri => k v i j l b.1 c.1 t.1 (tri.mono (cut_sub ..))
  obtain ⟨K,u,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q R))
    ((unrestricted m e).mono (out_sub e)) tf bad
  have price := Failure.prescription a.positions a.stars r.four r.colour r.triangle sz r.bad
  rw [twice_edges] at price
  have paid := le_edges u
  unfold R at paid
  refine ⟨by omega,fun bound => ?_⟩
  have hit := width22 k m (order20_path a k) v (u.trans (out_sub e)) r (fun _ t => t.1) (by omega)
  exact Nat.le_trans hit (count_mono fun _ t => t.2)

end Erdos151.Order67.Master.LargeStar
