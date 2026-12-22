import Order67G11LiveChoice
import Order67G11ResidualWeight

/-! Pay for vertex removals by the actual loss in the sum of ordinary
and forbidden degrees. Only vertices of original marked degree at least
eight are ever chosen. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def initialEnergy : Nat :=
  ∑ x, (G.degree x - bareDegree G x - 7)

noncomputable def bareShortfall : Nat :=
  ∑ x, if 8 ≤ G.degree x - bareDegree G x then 5 - bareDegree G x else 0

theorem initialEnergy_ge : liveEnergy G R ≤ initialEnergy G := by
  have eq : (live G R).card = ∑ _x ∈ live G R, 1 := by simp
  unfold liveEnergy initialEnergy liveExcess
  rw [eq,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (live G R))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro x hx
  have low := live_degree hx
  have high := insideMarked_mono G (subset_univ (live G R)) x
  rw [insideMarked_univ] at high
  omega

noncomputable def residualBare (v : Fin n) : Nat := (R.filter (Bare G v)).card

theorem bare_partition (v : Fin n) :
    residualBare G R v + residualBare G Rᶜ v = bareDegree G v := by
  unfold residualBare bareDegree
  simp only [card_filter]
  exact sum_add_sum_compl R _

private theorem bare_exchange (A : Finset (Fin n)) :
    (∑ v ∈ A, residualBare G R v) = ∑ y ∈ R, residualBare G A y := by
  simp only [residualBare,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  have sym : Bare G v y ↔ Bare G y v :=
    ⟨fun h => ⟨h.1.symm,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩,
     fun h => ⟨h.1.symm,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩⟩
  rw [sym]

theorem induced_partition (x : Fin n) :
    (R.filter (G.Adj x)).card = residualBare G R x + insideMarked G R x := by
  let A := R.filter (G.Adj x)
  have bare : A.filter (Bare G x) = R.filter (Bare G x) := by
    ext y
    simp only [A,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have marks : A.filter (fun y => ¬ Bare G x y) =
      R.filter ((markedGraph (labelOriginal G)).Adj x) := by
    ext y
    simp only [A,mem_filter]
    exact and_assoc
  have h := card_filter_add_card_filter_not (s := A) (Bare G x)
  rw [bare,marks] at h
  exact h.symm

variable {G R} {Q : SimpleGraph (Fin n)}

theorem Critical.mass_positive (c : Critical G Q) : 9 ≤ markedMass G Q := by
  obtain ⟨x,hx,dx⟩ := c.large
  have ge := dx.trans (c.degree_le x)
  unfold markedMass
  have h := single_le_sum (f := fun y => if 9 ≤ G.degree y - bareDegree G y then
      G.degree y - bareDegree G y else 0) (s := active Q) (fun _ _ => Nat.zero_le _) hx
  rw [if_pos ge] at h
  exact ge.trans h

theorem live_low (hd : ∀ y, G.degree y ≤ 13) {v : Fin n} (hv : v ∈ live G R) :
    bareDegree G v ≤ 5 := by
  have h := (live_degree hv).trans (insideMarked_mono G (subset_univ _) v)
  rw [insideMarked_univ] at h
  have := hd v
  omega

/-- Maximising the current bare degree over a candidate set. All earlier
deletions together account for at most five new missing contacts per step. -/
theorem select_bare (A : Finset (Fin n)) (ha : A ⊆ live G R)
    (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5) {k : Nat} (pos : 0 < k) (size : k ≤ A.card) :
    ∃ x ∈ A, 5 - residualBare G R x ≤ (bareShortfall G + 5 * Rᶜ.card) / k := by
  obtain ⟨x,hx,top⟩ := exists_max_image A (residualBare G R) (card_pos.mp (pos.trans_le size))
  refine ⟨x,hx,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
  let loss (v : Fin n) := if 8 ≤ G.degree v - bareDegree G v then 5 - bareDegree G v else 0
  have debt : (∑ v ∈ A, residualBare G Rᶜ v) ≤ 5 * Rᶜ.card := by
    rw [bare_exchange]
    have h : 5 * Rᶜ.card = ∑ _y ∈ Rᶜ, 5 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [h]
    exact sum_le_sum fun y hy => le_trans (card_le_card (filter_subset_filter (Bare G y)
      (subset_univ A))) (low y hy)
  have pv (v : Fin n) (hv : v ∈ A) :
      5 - residualBare G R x ≤ loss v + residualBare G Rᶜ v := by
    have h := (live_degree (ha hv)).trans (insideMarked_mono G (subset_univ _) v)
    rw [insideMarked_univ] at h
    unfold loss
    rw [if_pos h]
    have := top v hv
    have := bare_partition G R v
    omega
  calc
    _ ≤ (5 - residualBare G R x) * A.card := Nat.mul_le_mul_left _ size
    _ = ∑ _v ∈ A, (5 - residualBare G R x) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ v ∈ A, (loss v + residualBare G Rᶜ v) := sum_le_sum pv
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun _ _ _ => Nat.zero_le _)) debt

/-- Total excess in the original graph, even outside the live supports. -/
noncomputable def initialExcess (G : SimpleGraph (Fin n)) : Nat :=
  ∑ x, (G.degree x - bareDegree G x - 8)

theorem liveExcess_le (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    liveExcess G R ≤ initialExcess G := by
  unfold liveExcess initialExcess
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (live G R))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro x _
  have high := insideMarked_mono G (subset_univ (live G R)) x
  rw [insideMarked_univ] at high
  omega

theorem live_card_add_le (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    (live G R).card + initialExcess G ≤ initialEnergy G := by
  have eq : (live G R).card = ∑ x, if x ∈ live G R then (1 : Nat) else 0 := by simp
  unfold initialExcess initialEnergy
  rw [eq,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · next hx =>
    have h := (live_degree hx).trans (insideMarked_mono G (subset_univ _) x)
    rw [insideMarked_univ] at h
    omega
  · omega

theorem choiceWeight_le (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    choiceWeight G R ≤ 5 * initialEnergy G - initialExcess G := by
  have := live_card_add_le G R
  have := initialEnergy_ge G R
  unfold choiceWeight
  omega

theorem liveWeight_le (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    liveWeight G R ≤ 4 * initialEnergy G + 5 * initialExcess G := by
  have one := initialEnergy_ge G R
  have two := liveExcess_le G R
  unfold liveEnergy at one
  unfold liveWeight
  omega

/-- For a candidate, half the actual loss in W. -/
noncomputable def contribution (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (x : Fin n) : Nat :=
  insideMarked G R x + 2 * residualBare G R x

theorem contribution_univ (G : SimpleGraph (Fin n)) (v : Fin n) :
    contribution G univ v = G.degree v + bareDegree G v := by
  have part := original_partition G v
  unfold contribution
  rw [insideMarked_univ,show residualBare G univ v = bareDegree G v from rfl]
  omega

theorem contribution_partition (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    contribution G S v + contribution G Sᶜ v = G.degree v + bareDegree G v := by
  have h := insideMarked_sdiff G univ (subset_univ S) v
  rw [insideMarked_univ] at h
  have eq : univ \ S = Sᶜ := by ext; simp
  rw [eq] at h
  have := original_partition G v
  have := bare_partition G S v
  unfold contribution
  omega

theorem contribution_exchange (G : SimpleGraph (Fin n)) (S A : Finset (Fin n)) :
    (∑ x ∈ A, contribution G S x) = ∑ y ∈ S, contribution G A y := by
  unfold contribution
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,insideMarked_cross,bare_exchange]

private def short (d b : Nat) := if 8 ≤ d-b then 18-(d+b) else 0

private theorem total_short (G : SimpleGraph (Fin n)) (hd : ∀ y, G.degree y ≤ 13) :
    (∑ x, short (G.degree x) (bareDegree G x)) + initialExcess G = 2 * bareShortfall G := by
  unfold initialExcess bareShortfall
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have := hd x
  unfold short
  split <;> omega

theorem contribution_deficit (hd : ∀ y, G.degree y ≤ 13)
    (A : Finset (Fin n)) (ha : A ⊆ live G R)
    (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5) {k : Nat} (pos : 0 < k) (size : k ≤ A.card)
    {x : Fin n} (best : ∀ v ∈ A, contribution G R v ≤ contribution G R x) :
    18 - contribution G R x ≤ (2 * bareShortfall G - initialExcess G + 18 * Rᶜ.card) / k := by
  have debt : (∑ v ∈ A, contribution G Rᶜ v) ≤ 18 * Rᶜ.card := by
    rw [contribution_exchange]
    have eq : 18 * Rᶜ.card = ∑ _y ∈ Rᶜ, 18 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [eq]
    refine sum_le_sum fun y hy => ?_
    have := contribution_partition G A y
    have := hd y
    have := low y hy
    omega
  let missing (v : Fin n) := short (G.degree v) (bareDegree G v)
  have paid : (∑ v ∈ A, missing v) ≤ 2 * bareShortfall G - initialExcess G := by
    have le := sum_le_sum_of_subset_of_nonneg (f := missing) (subset_univ A)
      (fun _ _ _ => Nat.zero_le _)
    have eq : (∑ v, missing v) + initialExcess G = 2 * bareShortfall G := total_short G hd
    omega
  have pv (v : Fin n) (hv : v ∈ A) :
      18 - contribution G R x ≤ missing v + contribution G Rᶜ v := by
    have h := (live_degree (ha hv)).trans (insideMarked_mono G (subset_univ _) v)
    rw [insideMarked_univ] at h
    unfold missing short
    rw [if_pos h]
    have := best v hv
    have := contribution_partition G R v
    omega
  apply (Nat.le_div_iff_mul_le pos).mpr
  calc
    _ ≤ (18 - contribution G R x) * A.card := Nat.mul_le_mul_left _ size
    _ = ∑ _v ∈ A, (18 - contribution G R x) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ v ∈ A, (missing v + contribution G Rᶜ v) := sum_le_sum pv
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add paid debt

def removalPrice (k δ E i : Nat) : Nat :=
  36 - min 20 (min (4 * ((δ + 5*i)/k)) (2 * ((2*δ - E + 18*i)/k)))

/-- The two selection rules use different potentials and different candidate
sets. The estimate for the weighted deletion itself is shared. -/
structure Selection (G : SimpleGraph (Fin n)) (P : Finset (Fin n) → Nat)
    (k m loss rate last : Nat) : Prop where
  pos : 0 < k
  minimum : ∀ R, (live G R).Nonempty → m ≤ (live G R).card ∧ last ≤ P R
  offer : ∀ R, (live G R).Nonempty →
    ∃ A, A ⊆ live G R ∧ k ≤ A.card ∧ ∀ x ∈ A,
      loss ≤ (live G R \ live G (R.erase x)).card ∧ P (R.erase x) + rate ≤ P R

variable {m : Nat}

private theorem lower_live (size : ∀ J, Critical G J → m ≤ (active J).card)
    (ne : (live G R).Nonempty) : m ≤ (live G R).card := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨J,c,sub,_⟩ := mem_live.mp hx
  exact (size J c).trans (card_le_card (c.live sub))

theorem eligible_selection {g : Nat} (h4 : G.CliqueFree 4)
    (size : ∀ J, Critical G J → m ≤ (active J).card)
    (mass : ∀ J, Critical G J → markedMass G J ≤ g) (hg : g < 7*m) :
    Selection G (choiceWeight G) (m-g/7) m 3 87 (5*m+8) := by
  refine ⟨by omega,?_,?_⟩
  · intro S ne
    have lo := lower_live size ne
    have ex := (live_minimum ne).2.1
    unfold choiceWeight liveEnergy
    omega
  intro S ne
  obtain ⟨v,hv⟩ := ne
  obtain ⟨J,c,sub,_⟩ := mem_live.mp hv
  refine ⟨eligible G J,(eligible_subset G J).trans (c.live sub),?_,fun x hx =>
    ⟨eligible_loss c sub hx,choiceWeight_drop c sub h4 hx⟩⟩
  have := mass J c
  have := size J c
  have := c.eligible_count
  omega

theorem all_selection (h4 : G.CliqueFree 4) (hm : 1 ≤ m)
    (size : ∀ J, Critical G J → m ≤ (active J).card) :
    Selection G (liveWeight G) m m 1 76 (4*m+18) := by
  refine ⟨hm,?_,?_⟩
  · intro S ne
    have lo := lower_live size ne
    have ex := (live_minimum ne).2.1
    unfold liveWeight
    omega
  intro S ne
  refine ⟨live G S,Subset.rfl,lower_live size ne,?_⟩
  intro x hx
  have no : x ∉ live G (S.erase x) := fun h => notMem_erase x S (live_subset _ _ h)
  exact ⟨card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩,liveWeight_drop h4 hx⟩

theorem Selection.select_removal {P : Finset (Fin n) → Nat} {k loss rate last : Nat}
    (rule : Selection G P k m loss rate last) (hd : ∀ y, G.degree y ≤ 13)
    (low : ∀ y ∈ Rᶜ, bareDegree G y ≤ 5) (ne : (live G R).Nonempty) :
    ∃ x ∈ live G R, loss ≤ (live G R \ live G (R.erase x)).card ∧
      P (R.erase x) + rate ≤ P R ∧
      residualW G (R.erase x) + removalPrice k (bareShortfall G) (initialExcess G) Rᶜ.card ≤ residualW G R := by
  obtain ⟨A,ha,size,drop⟩ := rule.offer R ne
  obtain ⟨z,hz,bare⟩ := select_bare A ha low rule.pos size
  obtain ⟨x,hx,best⟩ := exists_max_image A (contribution G R) ⟨z,hz⟩
  have hLive := ha hx
  refine ⟨x,hLive,(drop x hx).1,(drop x hx).2,?_⟩
  have lower := (live_degree (ha hz)).trans (insideMarked_mono G (live_subset G R) z)
  have mean := contribution_deficit hd A ha low rule.pos size best
  have le := best z hz
  rw [residualW_step G R (live_subset G R hLive),induced_partition]
  unfold removalPrice
  change _ ≤ _ + 2 * (residualBare G R x + insideMarked G R x + residualBare G R x)
  unfold contribution at le mean
  omega

#print axioms initialEnergy_ge
#print axioms live_card_add_le
#print axioms select_bare
#print axioms eligible_selection
#print axioms all_selection
#print axioms Selection.select_removal
end Erdos151.Order67.G11Core
