import WitnessOrder.Bridge
import WitnessOrder.Nine
import Prescription.Sixty

/-!
Obtain both deletion outcomes at an actual critical star. Padding is applied only
to a putative small support. The host and its exterior do not change labels.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

theorem from_four (k : Order67.Reduction.K4Free (toOrderGraph Q)) :
    Q.CliqueFree 4 := by
  intro S c
  let f := (equivFinOfCardEq c.card_eq).symm
  have adj (i j : Fin 4) (ne : i ≠ j) : Q.Adj (f i) (f j) :=
    c.isClique (f i).property (f j).property fun h => ne (f.injective (Subtype.ext h))
  exact k _ _ _ _ (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 0 3 (by decide))
    ⟨adj 1 2 (by decide),adj 2 3 (by decide),adj 3 1 (by decide)⟩

open Order67.Exterior41

private theorem counted (J : Host) : Erdos151.GeneralLower.twice (ofOrderGraph J) = Order67.Exterior41.twice J := by
  have degree (v : Fin 67) : Order67.Reduction.degree J v = graphDegree (ofOrderGraph J) v :=
    orderCount_eq_gcount (fun y => J.adj v y)
  rw [← sum_degree]
  unfold total Erdos151.GeneralLower.twice
  simp_rw [degree]
  have allVertices : (List.finRange 67).toFinset = (Finset.univ : Finset (Fin 67)) := by
    ext x
    simp
  rw [← allVertices, List.sum_toFinset _ (List.nodup_finRange 67)]

section
variable {R : SimpleGraph (Fin 67)} {a b : Fin 67}

private theorem short (m : Minimal R) (bound : Limits R) (e : R.Adj a b) :
    Order67.Reduction.count (prescribed (toOrderGraph R) a b) ≤ 9 := by
  obtain ⟨c,_,_,ac,bc,_⟩ := (minimal_iff_orderMinimal.mp m).two_triangles e
  have ac' : R.Adj a c := ac
  have near : a ∈ R.neighborFinset b := (mem_neighborFinset _ _ _).mpr e.symm
  have other : c ∈ (R.neighborFinset b).erase a :=
    mem_erase.mpr ⟨ac'.ne.symm,(mem_neighborFinset _ _ _).mpr bc⟩
  have sub : graphSupport (prescribed (toOrderGraph R) a b) ⊆
      ((R.neighborFinset b).erase a).erase c := by
    intro y hy
    obtain ⟨by',ne,miss⟩ := Relabel.mem_set.mp hy
    exact mem_erase.mpr ⟨fun p => miss (p.symm ▸ ac'),mem_erase.mpr ⟨ne,
      (mem_neighborFinset _ _ _).mpr by'⟩⟩
  have upper := card_le_card sub
  rw [card_erase_of_mem other,card_erase_of_mem near,card_neighborFinset_eq_degree] at upper
  have low := (bound b (member e.symm)).1
  rw [orderCount_eq_gcount,gcount]
  omega

private theorem star_outcomes (k : R.CliqueFree 4) (m : Minimal R) (bound : Limits R)
    (a : Fin 67) : Outcomes R (R.neighborFinset a) := by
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
  have inH (y) (hy : y ∈ R.neighborFinset a) (h : y ∈ sites K) : 8 ≤ K.degree y :=
    low y h fun p => p.2.2 ((mem_neighborFinset _ _ _).mp hy)
  by_cases used : a ∈ sites K
  · left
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
  · right
    apply lost_of_absent k m sub _ inH missing used
    rw [show K = ofOrderGraph J by rfl,counted]
    exact Prescription.sixty_ordered c.four c.colour c.triangle (short m bound e) c.bad

end

/-- An intrinsic obstruction independent of any exterior or cap calculation. -/
theorem order_of_limits (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q) :
    27 ≤ order Q := by
  by_contra! small
  have pos := (DirectBand.intrinsic_floors k (self_witness_of_minimal m)).1
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have free := from_four (l.free k)
  have ml := l.minimal m
  have lim := limits_copy l bound
  have result := order_from_outcomes free ml lim (fun x _ => star_outcomes free ml lim x)
  exact small.not_ge (l.order_eq.symm ▸ result)

end
end Erdos151.GeneralLower.Order27
