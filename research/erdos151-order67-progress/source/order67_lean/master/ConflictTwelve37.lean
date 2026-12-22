import order67_lean.master.ConflictRoots37

/-! Count one conflict for each ordered pair of distinct groups. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {x i j : V}

private theorem pack (zero : ∀ u, Pure.zeros G x u → low G x u)
    (f : V → Int) (nn : ∀ u, 0 ≤ f u) :
    Exterior41.total (fun i => keep (roots G x i)
      (Exterior41.total fun u => keep (clan G x i u) (f u))) ≤
      Exterior41.total (fun u => keep (low G x u) (f u)) := by
  simp only [take_out]
  rw [transpose]
  apply total_le
  intro u
  let A := fun i => roots G x i ∧ clan G x i u
  have q : Exterior41.total (fun i => keep (roots G x i) (keep (clan G x i u) (f u))) =
      (count A : Int) * f u := by
    rw [← total_keep]
    apply total_congr
    intro i
    by_cases r : roots G x i <;> simp [A,keep,r]
  rw [q]
  have pos := nn u
  by_cases e : ∃ i, A i
  · obtain ⟨i,r,t⟩ := e
    have h : count A ≤ count (fun j => j = i) := count_mono fun _ a => clan_apart a.2 t
    rw [count_singleton] at h
    rw [keep,if_pos (clan_low zero t)]
    simpa using Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) pos
  have nil : count A = 0 := count_empty fun i r => e ⟨i,r⟩
  rw [nil,keep]
  split <;> simp [pos]

private theorem one_hit (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (a : roots G x i) (b : roots G x j) (ne : i ≠ j) :
    1 ≤ Exterior41.total fun v => keep (clan G x j v)
      (count fun u => clan G x i u ∧ pair G x u v) := by
  obtain ⟨u,hu,v,hv,e⟩ := clan_hit cap d a b ne
  rw [← show Exterior41.total (fun z => keep (z = v) 1) = 1 by
    rw [indicator,count_singleton]; rfl]
  apply total_le
  intro z
  by_cases eq : z = v
  · subst z
    have h : count (fun z => z = u) ≤ count (fun z => clan G x i z ∧ pair G x z v) :=
      count_mono (fun _ t => t.symm ▸ ⟨hu,e⟩)
    rw [count_singleton] at h
    simpa [keep,hv] using Int.ofNat_le.mpr h
  simp only [keep,if_neg eq]
  split <;> simp

private theorem row (cap : Cap G) (d : Reduction.bareDegree G x = 12)
    (zero : ∀ u, Pure.zeros G x u → low G x u)
    (a : roots G x i) :
    (count (roots G x) : Int) - 1 ≤ Exterior41.total (fun u => keep (clan G x i u)
      (count fun v => low G x v ∧ pair G x u v)) := by
  let others := fun j => roots G x j ∧ i ≠ j
  have r : count (roots G x) ≤ count others + count (fun j => j = i) := by
    refine count_cover_le fun j b => ?_
    by_cases q : i = j
    · exact .inr q.symm
    exact .inl ⟨b,q⟩
  rw [count_singleton] at r
  have h := pack zero (fun v => (count fun u => clan G x i u ∧ pair G x u v : Int))
    (fun _ => by simp)
  have sym : Exterior41.total (fun v => keep (low G x v)
      (count fun u => clan G x i u ∧ pair G x u v)) =
      Exterior41.total (fun u => keep (clan G x i u)
        (count fun v => low G x v ∧ pair G x u v)) := by
    simp only [← indicator,take_out]
    rw [transpose]
    apply total_congr
    intro u
    apply total_congr
    intro v
    by_cases l : low G x v <;> by_cases c : clan G x i u <;> simp [keep,l,c]
  rw [sym] at h
  refine Int.le_trans ?_ h
  refine Int.le_trans (b := (count others : Int)) (by omega) ?_
  rw [← indicator]
  apply total_le
  intro j
  by_cases b : roots G x j
  · rw [keep,keep,if_pos b]
    split
    · next t => exact one_hit cap d a b t.2
    rw [← total_zero]
    apply total_le
    intro v
    unfold keep
    split <;> simp
  simp [keep,others,b]

theorem twelve (cap : Cap G) (done : Complete G)
    (pure : degree G x = Reduction.bareDegree G x)
    (off : ∀ y, high G y → degree G y = Reduction.bareDegree G y)
    (d : Reduction.bareDegree G x = 12) :
    ((noContact G x:Int) + count (doubles G x))*((noContact G x:Int) + count (doubles G x) - 1) ≤
      pairs G x (low G x) (low G x) := by
  have zero := zero_low done pure off
  have p := pack zero (fun u => (count fun v => low G x v ∧ pair G x u v : Int))
    (fun _ => by simp)
  refine Int.le_trans ?_ p
  rw [← Int.natCast_add,← card_roots,← total_keep]
  apply total_le
  intro i
  by_cases a : roots G x i
  · simpa only [keep,if_pos a] using row cap d zero a
  simp [keep,a]

end Erdos151.Order67.Master.Conflict37
