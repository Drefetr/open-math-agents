import order67_lean.master.PeelCount35

/-! Peel a minimum infeasible subset of the marked exterior.
Charge its internal edges and its incidences to vertices outside
the whole current set. All edges to the remaining positions will
be paid for when those positions are peeled. -/
namespace Erdos151.Order67.Master.Peel
open Reduction Exterior41 LowerPrices
open scoped Classical
local notation "sumV" => Exterior41.total
variable {G : Host} {S T : Set67}

def rest (S T : Set67) : Set67 := fun x => S x ∧ ¬ T x

noncomputable def surplus (G : Host) (S : Set67) : Int :=
  sumV fun x => keep (S x) ((degree (marked G) x : Int) +
    into (marked G) (complement S) x - charge G x)

private theorem split_rest (sub : ∀ x, T x → S x) (x : V) :
    into G (complement S) x + into G T x = into G (complement (rest S T)) x := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => ⟨fun e => h.1 e.1,h.2⟩)
      (fun _ h => ⟨fun e => e.2 h.1,h.2⟩) (fun _ h e => h.1 (sub _ e.1))
  apply count_cover_le
  intro y h
  by_cases p : T y
  · exact .inr ⟨p,h.2⟩
  exact .inl ⟨fun s => h.1 ⟨s,p⟩,h.2⟩

private theorem peel (sub : ∀ x, T x → S x) (k : K4Free G) (cap : Cap G)
    (bad : ¬ possible G S T) (prior : ∀ x, T x → possible G S (drop T x)) :
    surplus G (rest S T) ≤ surplus G S := by
  suffices h : surplus G (rest S T) + mass (marked G) T (rest S T) ≤
      surplus G S + mass (marked G) (rest S T) T by
    rw [mass_symm] at h
    omega
  unfold surplus mass
  rw [← total_add,← total_add]
  apply Exterior41.total_le
  intro x
  by_cases t : T x
  · have a := sub x t
    have pay := vertex k cap bad a (prior x t)
    have eq : kept S T = complement (rest S T) := by
      funext y
      simp [kept,complement,rest]
    rw [eq] at pay
    have := partition_degree (marked G) (rest S T) x
    have no : ¬ rest S T x := fun h => h.2 t
    simp only [keep,if_pos a,if_pos t,if_neg no]
    omega
  by_cases a : S x
  · have hit : rest S T x := ⟨a,t⟩
    have := split_rest (G := marked G) sub x
    simp only [keep,if_pos a,if_neg t,if_pos hit]
    omega
  have no : ¬ rest S T x := fun h => a h.1
  simp [keep,no,a,t]

theorem all_sets (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (positive : ∀ x, S x → support (marked G) x) : 0 ≤ surplus G S := by
  apply Int.le_of_not_gt
  intro neg
  let fail := fun A : Set67 => (∀ x, A x → support (marked G) x) ∧ surplus G A < 0
  obtain ⟨A,⟨pos,bad⟩,least⟩ := minimise count fail S ⟨positive,neg⟩
  have existsA : ∃ x, A x := by
    apply Classical.byContradiction
    intro no
    have nil : surplus G A = 0 := by
      unfold surplus
      rw [← total_zero]
      apply total_congr
      intro v
      simp [keep,show ¬ A v from fun e => no ⟨v,e⟩]
    omega
  obtain ⟨x,hx⟩ := existsA
  let inconsistent := fun T : Set67 => (∀ i, T i → A i) ∧ ¬ possible G A T
  obtain ⟨T,⟨sub,unsat⟩,minimal⟩ := minimise count inconsistent A
    ⟨fun _ e => e,blocked stop ⟨x,hx,pos x hx⟩⟩
  have prior (v : V) (tv : T v) : possible G A (drop T v) := by
    apply Classical.byContradiction
    intro no
    exact minimal (drop T v) ⟨fun i h => sub i h.1,no⟩
      (count_lt (fun _ h => h.1) tv (fun h => h.2 rfl))
  have less := peel sub k cap unsat prior
  obtain ⟨v,tv⟩ := inhabited unsat
  exact least (rest A T) ⟨fun i h => pos i h.1,by omega⟩
    (count_lt (fun _ h => h.1) (sub _ tv) (fun h => h.2 tv))

end Erdos151.Order67.Master.Peel

namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open scoped Classical

theorem peel35 {G : Host} (k : K4Free G) (cap : Cap G) (stop : NoSigning G) :
    0 ≤ Exterior41.total (fun v => keep (exposed G v)
      ((degree (marked G) v : Int) + Selection.a G v - (if high G v then 9 else 8))) := by
  apply Int.le_trans (Peel.all_sets (S := exposed G) k cap stop fun _ h => h.2)
  apply Exterior41.total_le
  intro v
  have le : into (marked G) (complement (exposed G)) v ≤ Selection.a G v := by
    apply count_mono
    intro y e
    have on : active G y := by
      apply Classical.byContradiction
      exact fun off => e.1 ⟨off,v,(marked G).symm e.2⟩
    exact ⟨on,e.2⟩
  unfold Peel.charge keep
  split <;> omega

end Erdos151.Order67.Master
