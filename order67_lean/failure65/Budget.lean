import order67_lean.failure65.Minimal

/-! Exact contact accounting. W consists only of supported vertices outside
the prescription, while X can still contain arbitrarily many isolates. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

variable {K F : Host} {X : Set67}

theorem edge_mono (s : Sub K F) : edges K ≤ edges F := by
  have := twice_mono s
  rw [twice_edges,twice_edges] at this
  omega

theorem into_free (K : Host) (X : Set67) (v : V) :
    into K (free K X) v = into K (complement X) v := by
  apply Nat.le_antisymm
  · exact count_mono fun _ h => ⟨h.1.2,h.2⟩
  · exact count_mono fun _ h => ⟨⟨⟨v,K.symm h.2⟩,h.1⟩,h.2⟩

theorem split_degree (K : Host) (X : Set67) (v : V) :
    into K X v + into K (free K X) v = degree K v := by
  rw [into_free,partition_degree]

noncomputable def volume (K : Host) (S : Set67) :=
  total fun v => keep (S v) (degree K v : Int)

theorem internal_mass (K : Host) (S : Set67) :
    mass K S S = 2 * edges (cut K S) := by
  rw [← twice_edges,← sum_degree]
  apply total_congr
  intro v
  by_cases h : S v
  · simp [keep,h,inside_degree h]
  · have : degree (cut K S) v = 0 := count_empty fun _ e => h e.2.1
    simp [keep,h,this]

theorem volumes (K : Host) (X S : Set67) :
    volume K S = mass K S X + mass K S (free K X) := by
  unfold volume mass
  rw [← total_add]
  apply total_congr
  intro v
  by_cases h : S v <;> simp [keep,h,← split_degree K X v]

theorem degree_sum (K : Host) (X : Set67) :
    volume K X + volume K (free K X) = 2 * edges K := by
  unfold volume
  rw [← twice_edges,← sum_degree,← total_add]
  apply total_congr
  intro v
  by_cases h : support K v
  · by_cases x : X v <;> simp [keep,free,h,x]
  · simp [keep,isolated h]

theorem partition_edges (K : Host) (X : Set67) :
    edges K = edges (cut K X) + edges (cut K (free K X)) + mass K (free K X) X := by
  have h := degree_sum K X
  rw [volumes K X X,volumes K X (free K X),internal_mass,internal_mass,
    mass_symm K X (free K X)] at h
  omega

theorem inside_size (K : Host) (X : Set67) :
    (count (inside K X) : Int) ≤ volume K X := by
  rw [← indicator]
  apply total_le
  intro v
  by_cases h : inside K X v
  · simpa [keep,h,h.2] using
      (show (1 : Int) ≤ degree K v by have := WitnessCore.support_iff_degree_pos.mp h.1; omega)
  · simp [keep,h]; split <;> omega

theorem support_partition (K : Host) (X : Set67) :
    order K = count (inside K X) + count (free K X) := by
  apply Nat.le_antisymm
  · exact count_cover_le fun v hv => (Classical.em (X v)).imp (fun h => ⟨hv,h⟩) (fun h => ⟨hv,h⟩)
  · exact count_disjoint_le (fun _ h => h.1) (fun _ h => h.1) (fun _ a b => b.2 a.2)

theorem Critical.budget (m : Critical K X) :
    8 * (count (free K X) : Int) + 2 * edges (cut K X) + mass K (free K X) X ≤
      2 * edges K := by
  have h : (count (free K X) : Int) * 8 ≤ volume K (free K X) := by
    rw [← total_keep]
    apply total_le
    intro v
    by_cases hv : free K X v
    · simpa [keep,hv] using (show (8 : Int) ≤ degree K v by have := m.eight hv; omega)
    · simp [keep,hv]
  have eq := degree_sum K X
  rw [volumes K X X,internal_mass,mass_symm] at eq
  omega

end Erdos151.Order67.Failure
