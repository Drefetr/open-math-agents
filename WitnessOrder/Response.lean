import WitnessOrder.Actual
import Prescription.Twelve

/-!
# The common exterior of several failed prescriptions

Keep the actual graph left by a failed prescription. In particular
a supported vertex not adjacent to the selected position is free and
must have degree at least eight in that graph.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

/-- A proper inclusion would allow colouring one star by copying
the other. Equality of two distinct neighbourhoods fails as well. -/
theorem separate_star (m : Minimal Q) (hx : x ∈ sites Q) (ne : x ≠ y) :
    ∃ v ∈ Q.neighborFinset x, ¬ Q.Adj y v := by
  by_contra! bad
  have sub (i) (t : Q.Adj x i) : Q.Adj y i := bad i ((mem_neighborFinset _ _ _).mpr t)
  obtain ⟨w,edge⟩ := mem_sites.mp hx
  let T := univ.erase x
  let f := fun z => if z = x then y else z
  have here (z) : f z ∈ T := mem_erase.mpr ⟨by unfold f; split <;> grind,mem_univ _⟩
  have adj {a b} (e : Q.Adj a b) : (restrict Q T).Adj (f a) (f b) := by
    refine ⟨?_,here _,here _⟩
    by_cases h : a = x
    · subst a
      simpa [f,e.ne.symm] using sub b e
    by_cases t : b = x
    · subst b
      simpa [f,h] using (sub a e.symm).symm
    simpa [f,h,t]
  obtain ⟨c,s,no⟩ := m.2 (restrict Q T) (fun _ _ e => e.1)
    (fun rev => notMem_erase x univ (rev edge).2.1)
  exact m.1 ⟨fun i j => c (f i) (f j),fun _ _ => s _ _,
    fun _ _ _ a b c => no _ _ _ (adj a) (adj b) (adj c)⟩

/-- One actual minimal failure, retaining the lower bound on its
unprescribed positions both inside and outside the link. -/
structure Response (Q : SimpleGraph (Fin n)) (x v : Fin n) where
  residual : SimpleGraph (Fin n)
  sub : residual ≤ Q
  off : v ∉ sites residual
  sixty : 120 ≤ twice residual
  two : ∀ y ∈ sites residual, 2 ≤ residual.degree y
  low : ∀ y ∈ sites residual, (Q.Adj x y ∨ ¬ Q.Adj v y ∨ y = x) → 8 ≤ residual.degree y
  kept : x ∈ sites residual → Nonempty (Kept Q (Q.neighborFinset x) v)

def Responds (Q : SimpleGraph (Fin n)) (x : Fin n) :=
  ∀ v ∈ Q.neighborFinset x, Nonempty (Response Q x v)

theorem Response.stable (r : Response Q x v) (absent : x ∉ sites r.residual) :
    Stable Q (Q.neighborFinset x) (Q.neighborFinset x ∩ sites r.residual) := by
  let H := Q.neighborFinset x
  have sep : Disjoint (insert x (H \ (H ∩ sites r.residual))) (sites r.residual) :=
    disjoint_insert_left.mpr ⟨absent,disjoint_left.mpr fun y hy h =>
      (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(mem_sdiff.mp hy).1,h⟩)⟩
  refine ⟨inter_subset_left,?_⟩
  intro y hy
  obtain ⟨h,t⟩ := mem_inter.mp hy
  have e := (mem_neighborFinset _ _ _).mp h
  have bound := missing_degree r.sub sep y (r.low y t (.inl e))
  rw [degIn,filter_insert,if_pos e.symm,card_insert_of_notMem
    (fun z => Q.irrefl ((mem_neighborFinset _ _ _).mp
      (mem_sdiff.mp (mem_filter.mp z).1).1)),Nat.add_comm] at bound
  exact bound

theorem Responds.outcomes (ok : Responds Q x) (k : Q.CliqueFree 4) (m : Minimal Q) :
    Outcomes Q (Q.neighborFinset x) := by
  intro v hv
  obtain ⟨r⟩ := ok v hv
  by_cases t : x ∈ sites r.residual
  · exact .inl (r.kept t)
  exact .inr (lost_of_absent k m r.sub r.sixty
    (fun y hy h => r.low y h (.inl ((mem_neighborFinset _ _ _).mp hy))) r.off t)

section
open Order67.Exterior41
open private counted from WitnessOrder.Actual

variable {R : SimpleGraph (Fin 67)}

theorem responds67 (k : R.CliqueFree 4) (m : Minimal R) (top : ∀ b ∈ sites R, R.degree b ≤ 15)
    (a : Fin 67) : Responds R a := by
  intro b hb
  have e := (mem_neighborFinset _ _ _).mp hb
  let O := toOrderGraph R
  let X := prescribed O a b
  let F := minus O b
  have k4 : Order67.Reduction.K4Free O := fun _ _ _ _ p q r t =>
    graphCliqueFour_false k p q r t.1 t.2.1 t.2.2
  have rel : Order67.Reduction.Sub F O := cut_sub O _
  have ml := minimal_iff_orderMinimal.mp m
  have tf : NoTriangle F X :=
    fun i j u ai aj au t => k4 b i j u ai.1 aj.1 au.1 (t.mono rel)
  obtain ⟨J,f,c⟩ := Order67.Failure.minimise_fixed (k4.mono rel)
    (unrestricted ml e) tf (failed k4 ml e)
  let K := ofOrderGraph J
  have sub : K ≤ R := fun _ _ t => rel (f t)
  have missing : b ∉ sites K := by
    intro h
    obtain ⟨u,t⟩ := mem_sites.mp h
    exact (f t).2.1 rfl
  have low (y) (hy : y ∈ sites K) (out : ¬ X y) : 8 ≤ K.degree y := by
    have d := c.eight ⟨mem_sites.mp hy,out⟩
    rw [← DirectBand.degree_eq]
    exact d.trans_eq (orderCount_eq_gcount (fun i => J.adj y i))
  have short : Order67.Reduction.count X ≤ 12 := by
    obtain ⟨i,j,ne,p,q,r,t⟩ := ml.two_triangles e
    have aa : a ∈ R.neighborFinset b := (mem_neighborFinset _ _ _).mpr e.symm
    have ii : i ∈ (R.neighborFinset b).erase a := mem_erase.mpr
      ⟨(show R.Adj a i from p).ne.symm,(mem_neighborFinset _ _ _).mpr q⟩
    have jj : j ∈ ((R.neighborFinset b).erase a).erase i := mem_erase.mpr
      ⟨ne.symm,mem_erase.mpr ⟨(show R.Adj a j from r).ne.symm,(mem_neighborFinset _ _ _).mpr t⟩⟩
    have inc : graphSupport X ⊆ (((R.neighborFinset b).erase a).erase i).erase j := by
      intro y hy
      obtain ⟨by',other,miss⟩ := Relabel.mem_set.mp hy
      exact mem_erase.mpr ⟨fun h => miss (h.symm ▸ r),mem_erase.mpr
        ⟨fun h => miss (h.symm ▸ p),mem_erase.mpr ⟨other,(mem_neighborFinset _ _ _).mpr by'⟩⟩⟩
    have bound := card_le_card inc
    rw [card_erase_of_mem jj,card_erase_of_mem ii,card_erase_of_mem aa,
      card_neighborFinset_eq_degree] at bound
    have := top b (member e.symm)
    rw [orderCount_eq_gcount,gcount]
    omega
  have si : 120 ≤ Erdos151.GeneralLower.twice K := by
    rw [show K = ofOrderGraph J by rfl,counted,twice_edges]
    have := Prescription.sixty_twelve c short
    omega
  refine ⟨K,sub,missing,si,?_,?_,?_⟩
  · intro y hy
    rw [← DirectBand.degree_eq]
    exact (Prescription.two_at_support c (mem_sites.mp hy)).trans_eq
      (orderCount_eq_gcount (fun i => J.adj y i))
  · intro y hy out
    exact low y hy fun t => out.elim t.2.2
      (fun h => h.elim (fun miss => miss t.1) (fun eq => t.2.1 eq))
  intro used
  have inH (y) (hy : y ∈ R.neighborFinset a) (h : y ∈ sites K) : 8 ≤ K.degree y :=
    low y h fun p => p.2.2 ((mem_neighborFinset _ _ _).mp hy)
  let Z := R.neighborFinset a \ sites K
  have lost : Disjoint Z (sites K) := sdiff_disjoint
  have out : ¬ X a := fun p => p.2.1 rfl
  refine ⟨⟨K.neighborFinset a,Z,neighbors_mono sub a,sdiff_subset,?_,
    mem_sdiff.mpr ⟨hb,missing⟩,?_,?_,?_,?_⟩⟩
  · exact Disjoint.mono_left (neighbors_in K a) lost.symm
  · rw [card_neighborFinset_eq_degree]
    exact low a used out
  · intro y hy
    obtain ⟨u,w,ne,p,q,r,t⟩ := c.two out ((mem_neighborFinset _ _ _).mp hy)
    exact two_iff.mpr ⟨_,(mem_neighborFinset _ _ _).mpr p,_,
      (mem_neighborFinset _ _ _).mpr r,ne,sub q,sub t⟩
  · rintro ⟨b,h⟩
    apply c.strong ⟨mem_sites.mp used,out⟩
    exact ⟨b,fun _ _ _ _ p q u r i j t v => h ((mem_neighborFinset _ _ _).mpr p)
      ((mem_neighborFinset _ _ _).mpr q) (sub u) r
      ((mem_neighborFinset _ _ _).mpr i) ((mem_neighborFinset _ _ _).mpr j) (sub t) v⟩
  · intro y hy z hz d adj
    exact mem_sdiff.mpr ⟨hz,fun pos => spread_eight sub lost y hy z d adj (inH z hz pos)⟩
end

end
end Erdos151.GeneralLower.Order27
