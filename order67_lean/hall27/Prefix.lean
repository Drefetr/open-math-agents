import order67_lean.hall27.Loss

/-! A sorted prefix as a subset of the actual contacts. Ties may be
resolved in any way, since every included degree is required to be at
most every omitted degree. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
open scoped Classical

private noncomputable def cost (d : V → Nat) (A : Set67) : Int :=
  total (fun x => keep (A x) (d x : Int))

private theorem cost_nonneg (d : V → Nat) (A : Set67) : 0 ≤ cost d A := by
  apply Int.le_trans (Int.le_of_eq total_zero.symm)
  refine total_le fun x => ?_
  unfold keep
  split <;> omega

private theorem cost_singleton (d : V → Nat) (a : V) :
    cost d (fun x => x = a) = (d a : Int) := by
  have eq : cost d (fun x => x = a) = total (fun x => keep (x = a) (d a : Int)) := by
    apply total_congr
    intro x
    by_cases e : x = a <;> simp [keep,e]
  rw [eq,total_keep,count_singleton]
  simp

/-- Exchange any strictly more expensive selected vertex with a cheaper
omitted vertex, preserving the cardinality exactly. -/
private theorem prefix_exists (d : V → Nat) (T B : Set67) (sub : ∀ x, B x → T x) :
    ∃ U : Set67, (∀ x, U x → T x) ∧ count U = count B ∧
      (∀ x z, U x → T z → ¬ U z → d x ≤ d z) ∧ cost d U ≤ cost d B := by
  let P := fun A : Set67 => (∀ x, A x → T x) ∧ count A = count B
  obtain ⟨U,⟨u,n⟩,least⟩ := minimise (fun A => (cost d A).toNat) P B ⟨sub,rfl⟩
  have optimum (A : Set67) (a : P A) : cost d U ≤ cost d A := by
    have := least A a
    have := cost_nonneg d A
    omega
  refine ⟨U,u,n,?_,optimum B ⟨sub,rfl⟩⟩
  intro x z ux tz uz
  let A := fun v => v = z ∨ (U v ∧ v ≠ x)
  have eq (f : V → Int) :
      total (fun v => keep (A v) (f v)) + total (fun v => keep (v = x) (f v)) =
      total (fun v => keep (U v) (f v)) + total (fun v => keep (v = z) (f v)) := by
    rw [← total_add,← total_add]
    refine total_congr fun v => ?_
    by_cases e : v = x
    · have ne : x ≠ z := fun ex => uz (ex ▸ ux)
      simp [keep,A,e,ux,ne]
    · by_cases b : v = z
      · simp [keep,A,b,uz,show z ≠ x from fun ex => uz (ex.symm ▸ ux)]
      · simp [keep,A,b,e]
  have size := eq (fun _ => 1)
  rw [indicator,indicator,indicator,indicator,count_singleton,count_singleton] at size
  have bound := optimum A ⟨fun v av => av.elim (fun e => e.symm ▸ tz)
    (fun h => u v h.1),by omega⟩
  have swap : cost d A + cost d (fun v => v = x) =
      cost d U + cost d (fun v => v = z) := eq (fun v => (d v : Int))
  rw [cost_singleton,cost_singleton] at swap
  omega

theorem sorted_prefix (G : Host) (S : Set67) (y : V) :
    ∃ U : Set67, (∀ x, U x → L G S y x) ∧ count U = into (marked G) S y ∧
      (∀ x z, U x → L G S y z → ¬ U z → into G S x ≤ into G S z) ∧
      total (fun x => keep (U x) (into G S x : Int)) ≤ Jsum G S y :=
  prefix_exists (into G S) (L G S y) (L (marked G) S y) (fun _ h => ⟨h.1,h.2.1⟩)

/-- For a given threshold, the two equal-sized sets pay the same
constant term. Taking the cheapest omitted vertex as the threshold
leaves all additional terms ordered pointwise. -/
private theorem prefix_le (d : V → Nat) (T B U : Set67)
    (subB : ∀ x, B x → T x) (n : count U = count B)
    (ord : ∀ x z, U x → T z → ¬ U z → d x ≤ d z) :
    cost d U ≤ cost d B := by
  by_cases nonempty : ∃ z, T z ∧ ¬ U z
  · obtain ⟨z,tz,uz⟩ := nonempty
    obtain ⟨a,⟨ta,ua⟩,least⟩ := minimise d (fun x => T x ∧ ¬ U x) z ⟨tz,uz⟩
    suffices cost d U - total (fun v => keep (U v) (d a : Int)) ≤
        cost d B - total (fun v => keep (B v) (d a : Int)) by
      rw [total_keep,total_keep,n] at this
      omega
    unfold cost
    rw [← total_sub,← total_sub]
    refine total_le fun v => ?_
    by_cases u : U v
    · have := ord v a u ta ua
      by_cases b : B v <;> simp [keep,u,b] <;> omega
    · by_cases b : B v
      · have := least v ⟨subB v b,u⟩
        simp [keep,u,b]
        omega
      · simp [keep,u,b]
  · have incl (x) (bx : B x) : U x := Classical.byContradiction (fun ux =>
      nonempty ⟨x,subB x bx,ux⟩)
    have eq : U = B := by
      funext x
      refine propext ⟨fun ux => ?_,incl x⟩
      apply Classical.byContradiction
      intro nb
      have := count_lt incl ux nb
      omega
    rw [eq]
    exact Int.le_refl _

theorem prefix_le_marked {G : Host} {S U : Set67} {y : V}
    (n : count U = into (marked G) S y)
    (ord : ∀ x z, U x → L G S y z → ¬ U z → into G S x ≤ into G S z) :
    total (fun x => keep (U x) (into G S x : Int)) ≤ Jsum G S y :=
  prefix_le (into G S) (L G S y) (L (marked G) S y) U
    (fun _ h => ⟨h.1,h.2.1⟩) n ord

/-- The loss used by the ordinary-pattern check, with its actual
sorted prefix and its lower bound for the overlap. -/
theorem prefix_loss {G : Host} {S U : Set67} {y : V} (h : Local27 G S)
    (n : count U = into (marked G) S y)
    (ord : ∀ x z, U x → L G S y z → ¬ U z → into G S x ≤ into G S z) :
    let e := max 0 (Dsum G S y - 27 + (into G S y : Int) - into (marked G) S y)
    let jSum := total (fun x => keep (U x) (into G S x : Int))
    col G S y + 60 * e + 24 * max 0 (jSum - 2 * e) ≤ 120 * Dsum G S y := by
  intro e jSum
  have he : e ≤ overlap G S y := by
    obtain ⟨nonneg,bd⟩ := overlap_bounds h y
    unfold e
    omega
  have hj : jSum ≤ Jsum G S y := prefix_le_marked n ord
  have := loss_mono he hj
  have := loss_bound G S y
  omega

end Erdos151.Order67.LocalHall
