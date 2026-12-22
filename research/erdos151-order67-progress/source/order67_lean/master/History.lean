import order67_lean.livedeletion.LiveDeletion

/-! A real maximum-weight deletion run for the reduced partition.
The critical union can lose edges whose endpoints both survive. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open WitnessCore (live Supported)
variable {G Q : Host} {P : Set67}

def unionAt (G : Host) (P : Set67) : Host where
  adj x y := ∃ Q, Witness G Q ∧ Supported Q P ∧ Q.adj x y
  symm := fun ⟨Q,w,s,e⟩ => ⟨Q,w,s,Q.symm e⟩
  loopless := fun x ⟨Q,_,_,e⟩ => Q.loopless x e

theorem support_union : support (unionAt G P) = live G P := by
  funext x
  exact propext ⟨fun ⟨y,Q,w,s,e⟩ => ⟨Q,w,s,y,e⟩,
    fun ⟨Q,w,s,y,e⟩ => ⟨y,Q,w,s,e⟩⟩

theorem union_all (G : Host) : unionAt G (fun _ => True) = critical G :=
  Graph.ext (fun _ _ ⟨Q,w,_,e⟩ => ⟨Q,w,e⟩)
    (fun _ _ ⟨Q,w,e⟩ => ⟨Q,w,fun _ _ => trivial,e⟩)

theorem eight (k : K4Free G) : MinEight (unionAt G P) := by
  intro x h
  rw [support_union] at h
  obtain ⟨Q,w,s,hx⟩ := h
  exact Nat.le_trans (minimum k w x hx)
    (degree_mono (show Sub Q (unionAt G P) from fun _ _ e => ⟨Q,w,s,e⟩) x)

/-- Charge the cut of a witness through an omitted vertex, even when Q
is only a subgraph of the old union induced on its surviving support. -/
theorem gain (k : K4Free G) (fl : WitnessCore.OrderFloor G 28)
    (sub : Sub Q (unionAt G P)) (lo : 28 ≤ order Q)
    (hi : count (live G P) ≤ 34) (miss : order Q < count (live G P)) :
    exc Q + 8 ≤ exc (unionAt G P) := by
  have out : ∃ v, live G P v ∧ ¬ support Q v := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_lt_of_ge (count_mono fun v hv =>
      Classical.byContradiction fun off => no ⟨v,hv,off⟩) miss
  obtain ⟨v,⟨R,w,s,hv⟩,off⟩ := out
  have meet : ∃ x, support R x ∧ support Q x := by
    apply Classical.byContradiction
    intro no
    have inc : ∀ x, support Q x → live G P x := by
      rw [← support_union]
      exact fun _ ⟨y,e⟩ => ⟨y,sub e⟩
    have a : count (support Q) + count (support R) ≤ count (live G P) :=
      count_disjoint_le inc (WitnessCore.supported_live w s) (fun x u t => no ⟨x,t,u⟩)
    have b : 28 ≤ order R := fl R w
    unfold order at lo b
    omega
  have edge : Sub R (unionAt G P) := fun _ _ e => ⟨R,w,s,e⟩
  have cut8 : 8 ≤ mass (unionAt G P) (support Q) (complement (support Q)) := by
    refine Int.le_trans (cut_eight (k.mono (w.1.trans (marked_sub G))) w.2 _ meet ⟨v,hv,off⟩) ?_
    apply Exterior41.total_le
    intro x
    by_cases sx : support Q x
    · simp only [keep,if_pos sx]
      exact Int.ofNat_le.mpr (count_mono fun _ e => ⟨e.1,edge e.2⟩)
    simp [keep,sx]
  have sub' : Sub Q (cut (unionAt G P) (support Q)) :=
    fun x y e => ⟨sub e,⟨y,e⟩,⟨x,Q.symm e⟩⟩
  have eq : support (cut (unionAt G P) (support Q)) = support Q := by
    funext x
    exact propext ⟨fun ⟨_,e⟩ => e.2.1,fun ⟨y,e⟩ => ⟨y,sub' e⟩⟩
  have inc : exc Q ≤ exc (cut (unionAt G P) (support Q)) := by
    unfold exc order
    rw [eq]
    exact Int.sub_le_sub_right (twice_mono sub') _
  have d := exact_drop (unionAt G P) (support Q) (fun x h _ => eq.symm ▸ h)
  have := lost_nonneg (eight (P := P) k) (support Q)
  omega

noncomputable def cost (G : Host) (P : Set67) (v : V) :=
  into G P v + into (Trim.bare G) P v

inductive History (G : Host) : Set67 → List V → Prop where
  | stop {P : Set67} : Colourable (inherited G P) → History G P []
  | step {P : Set67} {x : V} {xs : List V} : live G P x → (∀ y, live G P y → cost G P y ≤ cost G P x) →
      History G (LiveDeletion.erase P x) xs → History G P (x :: xs)

theorem greedy (k : K4Free G) (c : Cap G) (bad : ¬ Colourable (inherited G P)) :
    ∃ x, live G P x ∧ ∀ y, live G P y → cost G P y ≤ cost G P x := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  obtain ⟨x,hx,least⟩ := minimise (fun y => 26 - cost G P y) (live G P) v
    (WitnessCore.supported_live w s v hv)
  refine ⟨x,hx,fun y hy => ?_⟩
  have a : into G P y ≤ degree G y := count_mono (fun _ e => e.2)
  have b : into (Trim.bare G) P y ≤ degree G y := count_mono (fun _ e => e.2.1)
  have := degree_le k c y
  have := least y hy
  unfold cost at *
  omega

theorem history {P : Set67} (k : K4Free G) (c : Cap G) (fl : WitnessCore.OrderFloor G 28)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) (hi : count (live G P) ≤ 34) :
    ∃ xs, History G P xs ∧ 1 ≤ xs.length ∧ xs.length + 27 ≤ count (live G P) ∧
      18 + 8 * ((xs.length : Int) - 1) ≤ exc (unionAt G P) := by
  obtain ⟨x,hx,best⟩ := greedy k c bad
  let S := LiveDeletion.erase P x
  by_cases good : Colourable (inherited G S)
  · obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    have lo : 28 ≤ order Q := fl Q w
    have le : order Q ≤ count (live G P) := count_mono (WitnessCore.supported_live w s)
    have sub : Sub Q (unionAt G P) := fun _ _ e => ⟨Q,w,s,e⟩
    refine ⟨[x],.step hx best (.stop good),by simp, Nat.le_trans lo le,?_⟩
    have lb := ex Q w
    simp only [List.length_cons,List.length_nil]
    by_cases miss : order Q < count (live G P)
    · have := gain k fl sub lo hi miss
      omega
    have same : order (unionAt G P) = order Q := by
      change count (support (unionAt G P)) = _
      rw [support_union]
      omega
    have := twice_mono sub
    unfold exc at *
    omega
  have lt : count (live G S) < count (live G P) := LiveDeletion.shrink hx
  obtain ⟨xs,run,pos,n,e⟩ := history (P := S) k c fl ex good (by omega)
  have eq : order (unionAt G S) = count (live G S) := by unfold order; rw [support_union]
  have sub : Sub (unionAt G S) (unionAt G P) :=
    fun _ _ ⟨Q,w,s,t⟩ => ⟨Q,w,fun v h => (s v h).1,t⟩
  have := gain k fl sub (by omega) hi (by omega)
  refine ⟨x::xs,.step hx best run,?_,?_,?_⟩ <;> rw [List.length_cons] <;> omega
termination_by count (live G P)
decreasing_by exact lt

theorem run (k : K4Free G) (c : Cap G) (fl : WitnessCore.OrderFloor G 28)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (bad : ¬ Colourable (marked G))
    (hi : supportSize G ≤ 34) :
    ∃ xs, History G (fun _ => True) xs ∧ 1 ≤ xs.length ∧ xs.length + 27 ≤ supportSize G ∧
      18 + 8 * ((xs.length : Int) - 1) ≤ criticalExcess G := by
  have notGood : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  have h := history k c fl ex notGood (by rw [WitnessCore.live_all]; exact hi)
  rw [WitnessCore.live_all, union_all] at h
  exact h

end Erdos151.Order67.Master
