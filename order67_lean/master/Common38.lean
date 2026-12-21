import order67_lean.master.Wide37Geometry

/-! At order at most 29, every pair of low neighbours meets every
witness. Up to excess 32 there is also a single vertex shared by all
witnesses. For excess 30 or 32, use a vertex of degree at least ten. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
variable {G : Host}

theorem able38 (f : Facts G) (fl : WitnessCore.OrderFloor G 28)
    (hi : Reduction.highCount G = 38) :
    ∀ x, 2 ≤ Small35.low G x → Colourable (inherited G (highExterior G x)) := by
  intro x hit
  apply Classical.byContradiction
  intro no
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp no
  have sub (v) (a : support Q v) : Small35.lows G v :=
    Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap (WitnessCore.support_sub_active w a))
  have bound : order Q + Small35.low G x ≤ count (Small35.lows G) := by
    rw [Small35.low_eq]
    exact count_disjoint_le sub (fun y p => p.1) (fun y a p => (h y a).2.2 p.2.1)
  have size : count (Small35.lows G) + count (high G) ≤ count (fun _ : V => True) :=
    count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial) (fun _ p q => p q)
  rw [count_all] at size
  change count (high G) = 38 at hi
  have low : 28 ≤ order Q := fl Q w
  omega

theorem common38 (a : Local) (f : Facts G) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G ≤ 29) (ex : exc (J G) ≤ 32) :
    ∃ v, ∀ Q, Witness G Q → support Q v := by
  by_cases small : exc (J G) ≤ 28
  · obtain ⟨R,r⟩ := noncolourable_iff_witness.mp f.bad
    obtain ⟨v,hv⟩ := WitnessCore.support_nonempty r.2
    refine ⟨v,fun Q w => ?_⟩
    apply Classical.byContradiction
    intro off
    have lt : order Q < supportSize G := count_lt
      (fun _ s => WitnessCore.support_sub_active w s) (WitnessCore.support_sub_active r hv) off
    exact Nat.ne_of_lt lt (Wide37.spans a f fl (by omega) small w)
  have heavy : ∃ v, 10 ≤ degree (J G) v := by
    apply Classical.byContradiction
    intro no
    have bound : twice (J G) ≤ (order (J G) : Int) * 9 := by
      unfold order
      rw [← sum_degree,← total_keep]
      apply total_le
      intro v
      by_cases p : support (J G) v
      · have : ¬ 10 ≤ degree (J G) v := fun h => no ⟨v,h⟩
        rw [keep,if_pos p]
        omega
      have := mt WitnessCore.support_iff_degree_pos.mpr p
      rw [keep,if_neg p]
      omega
    have even := f.even
    unfold exc at even small
    rw [orderJ f.free] at even small bound
    omega
  obtain ⟨v,hv⟩ := heavy
  refine ⟨v,fun Q w => ?_⟩
  apply Classical.byContradiction
  intro off
  have out : PathRank.omitted (J G) Q v :=
    ⟨WitnessCore.support_iff_degree_pos.mpr (by omega),off⟩
  have sub := inside w
  have size := PathRank.omitted_size sub
  rw [orderJ f.free] at size
  have low : 28 ≤ order Q := fl Q w
  have card : count (PathRank.omitted (J G) Q) = 1 := by
    have := count_mono (S := fun x => x = v) (T := PathRank.omitted (J G) Q)
      (fun _ h => h.symm ▸ out)
    rw [count_singleton] at this
    omega
  have free : K4Free (J G) := f.free.mono ((cut_sub ..).trans (marked_sub G))
  have cost := PathRank.omitted_turan free Q
  rw [card] at cost
  have active : PathRank.omitted (J G) Q = (fun i => i = v) := by
    funext i
    exact propext ⟨fun h => Exterior41.one (by omega : count (PathRank.omitted (J G) Q) ≤ 1) h out,
      fun h => h.symm ▸ out⟩
  have expense : 2 ≤ PathRank.omittedExcess (J G) Q := by
    unfold PathRank.omittedExcess
    rw [active]
    have one : Exterior41.total (fun i => keep (i = v) 2) = 2 := by
      rw [total_keep,count_singleton]
      decide
    rw [← one]
    apply total_le
    intro i
    by_cases e : i = v
    · subst i
      simp only [keep,if_true,weight,out.1]
      omega
    simp [keep,e]
  have incl : Sub Q (cut (J G) (support Q)) :=
    fun i j a => ⟨sub a,⟨j,a⟩,⟨i,Q.symm a⟩⟩
  have eq : order (cut (J G) (support Q)) = order Q := by
    unfold order
    rw [PathRank.induced_support sub]
  have le : exc Q ≤ exc (J G) - PathRank.loss (J G) Q := by
    rw [PathRank.loss_exact sub]
    unfold exc
    rw [eq]
    have := twice_mono incl
    omega
  have := individual22 a f w low (by omega)
  unfold PathRank.loss at le
  omega

end Erdos151.Order67.Master
