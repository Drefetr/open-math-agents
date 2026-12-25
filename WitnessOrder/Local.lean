import GeneralWitnessRelabel
import GeneralSafeDensity

/-!
# Local degree limits for a small witness

Only the support of the critical graph enters this calculation. The
ambient proof of the limits is separate. Weights are natural numbers
and incidences in the cut estimates are signed for subtraction.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

def sites (Q : SimpleGraph (Fin n)) := univ.filter fun v => ∃ y, Q.Adj v y

def wt (Q : SimpleGraph (Fin n)) (y : Fin n) : ℕ := Q.degree y - 8

def load (Q : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ := ∑ y ∈ A, wt Q y

def toll (d : ℕ) : ℕ := if d = 11 then 2 else if d = 10 then 6 else 12

def Limits (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ x ∈ sites Q, Q.degree x ≤ 11 ∧ load Q (Q.neighborFinset x) ≤ toll (Q.degree x)

def large (Q : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  A.filter fun x => 10 ≤ Q.degree x

def lights (Q : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  A.filter fun x => Q.degree x = 8

def degIn (Q : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) : ℕ :=
  (A.filter (Q.Adj x)).card

@[simp] theorem mem_sites : x ∈ sites Q ↔ ∃ y, Q.Adj x y := by simp [sites]

theorem sites_card (Q : SimpleGraph (Fin n)) : (sites Q).card = order Q := by
  unfold order gcount
  congr 1
  ext x
  simp [graphSupport]

theorem member (xy : Q.Adj x y) : x ∈ sites Q := mem_sites.mpr ⟨_,xy⟩

theorem neighbors_in (Q : SimpleGraph (Fin n)) (x : Fin n) : Q.neighborFinset x ⊆ sites Q :=
  fun _ h => member ((mem_neighborFinset _ _ _).mp h).symm

theorem site_neighbors (Q : SimpleGraph (Fin n)) (x : Fin n) :
    (sites Q).filter (Q.Adj x) = Q.neighborFinset x := by
  ext y
  simp only [mem_filter,mem_neighborFinset]
  exact ⟨And.right,fun h => ⟨member h.symm,h⟩⟩

theorem minimum (k : Q.CliqueFree 4) (m : Minimal Q) (hx : x ∈ sites Q) :
    8 ≤ Q.degree x := by
  obtain ⟨_,e⟩ := mem_sites.mp hx
  rw [← DirectBand.degree_eq]
  exact witnessDegree k (self_witness_of_minimal m) e

theorem valence (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) (x : Fin n) :
    into Q H x = (degIn Q H x : ℤ) := into_card Q H x

theorem deg_mono (Q : SimpleGraph (Fin n)) (sub : A ⊆ B) (x : Fin n) :
    degIn Q A x ≤ degIn Q B x := card_le_card (filter_subset_filter _ sub)

theorem deg_site (Q : SimpleGraph (Fin n)) (x : Fin n) :
    degIn Q (sites Q) x = Q.degree x := by rw [degIn,site_neighbors,card_neighborFinset_eq_degree]

theorem deg_split (Q : SimpleGraph (Fin n)) (sub : A ⊆ H) (x : Fin n) :
    degIn Q A x + degIn Q (H \ A) x = degIn Q H x := by
  rw [← Nat.cast_inj (R := ℤ),Nat.cast_add,← valence,← valence,← valence]
  unfold into
  rw [add_comm,sum_sdiff sub]

theorem sum_sites (Q : SimpleGraph (Fin n)) :
    ∑ x ∈ sites Q, Q.degree x = 2 * Q.edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  apply sum_subset (subset_univ _)
  intro x _ off
  exact Nat.eq_zero_of_not_pos fun h => off
    (mem_sites.mpr (Q.mem_support.mp ((Q.degree_pos_iff_mem_support x).mp h)))

theorem load_eq (Q : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (eight : ∀ x ∈ A, 8 ≤ Q.degree x) :
    load Q A + 8*A.card = ∑ x ∈ A, Q.degree x := by
  rw [load,mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun x hx => Nat.sub_add_cancel (eight x hx)

theorem total_load (k : Q.CliqueFree 4) (m : Minimal Q) :
    load Q (sites Q) + 8*order Q = 2 * Q.edgeFinset.card := by
  rw [← sites_card,load_eq Q _ (fun _ => minimum k m),sum_sites]

theorem load_le (Q : SimpleGraph (Fin n)) (sub : A ⊆ B) : load Q A ≤ load Q B :=
  sum_le_sum_of_subset sub

theorem reverse_load (Q : SimpleGraph (Fin n)) :
    ∑ x ∈ sites Q, load Q (Q.neighborFinset x) =
      ∑ y ∈ sites Q, Q.degree y * wt Q y := by
  simp_rw [load,← site_neighbors Q,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_neighborFinset_eq_degree,← site_neighbors,← smul_eq_mul,← sum_const,sum_filter]
  exact sum_congr rfl fun x _ => if_congr ⟨Adj.symm,Adj.symm⟩ rfl rfl

theorem expense (bound : Limits Q) :
    9*load Q (sites Q) + 8*(large Q (sites Q)).card ≤ 12 * order Q := by
  have point (x) (hx : x ∈ sites Q) :
      9*wt Q x + (if 10 ≤ Q.degree x then 8 else 0) + load Q (Q.neighborFinset x) ≤
      12 + Q.degree x * wt Q x := by
    obtain ⟨up,h⟩ := bound _ hx
    unfold toll at h
    by_cases low : Q.degree x ≤ 8
    · simp [wt,Nat.sub_eq_zero_of_le low,show ¬ 10 ≤ Q.degree x by omega]
      split_ifs at h <;> omega
    have cases : Q.degree x = 9 ∨ Q.degree x = 10 ∨ Q.degree x = 11 := by omega
    rcases cases with eq|eq|eq <;> norm_num [wt,eq] at h ⊢ <;> omega
  have a := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,
    smul_eq_mul,reverse_load,sum_add_distrib,sum_const,smul_eq_mul,sites_card] at a
  unfold load large
  omega

theorem edge_ceiling (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q)
    (small : order Q ≤ 26) (hx : x ∈ sites Q) (high : 10 ≤ Q.degree x) :
    Q.edgeFinset.card ≤ 120 := by
  have := expense bound
  have := total_load k m
  have h : 0 < (large Q (sites Q)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,high⟩⟩
  omega

theorem weight_balance (sub : A ⊆ sites Q)
    (k : Q.CliqueFree 4) (m : Minimal Q) (top : ∀ x ∈ sites Q, Q.degree x ≤ 10) :
    load Q A + (lights Q A).card = A.card + (large Q A).card := by
  have point (x) (hx : x ∈ A) :
      wt Q x + (if Q.degree x = 8 then 1 else 0) =
      1 + (if 10 ≤ Q.degree x then 1 else 0) := by
    have := top x (sub hx)
    have := minimum k m (sub hx)
    unfold wt
    split_ifs <;> omega
  have a := sum_congr rfl point
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at a
  simpa [lights,load,large] using a

theorem light_count (sub : A ⊆ sites Q) (k : Q.CliqueFree 4) (m : Minimal Q) :
    A.card ≤ (lights Q A).card + load Q A := by
  have h (x) (hx : x ∈ A) :
      1 ≤ (if Q.degree x = 8 then 1 else 0) + wt Q x := by
    have := minimum k m (sub hx)
    unfold wt
    split <;> omega
  have h' := sum_le_sum h
  rw [sum_add_distrib,← sum_filter] at h'
  simpa [lights,load] using h'

/-- Losing a ten and its entire link would leave too many lights
for the total excess required by the prescription. -/
theorem ten_loss (k : Q.CliqueFree 4) (m : Minimal Q) (bound : Limits Q)
    (small : order Q ≤ 26) (top : ∀ x ∈ sites Q, Q.degree x ≤ 10)
    (hx : x ∈ sites Q) (d : Q.degree x = 10) :
    Q.edgeFinset.card < 118 + load Q (Q.neighborFinset x) := by
  have ub := edge_ceiling k m bound small hx d.ge
  have a := expense bound
  have b := total_load k m
  have c := weight_balance (Q := Q) (Subset.refl (sites Q)) k m top
  rw [sites_card] at c
  have e := light_count (neighbors_in Q x) k m
  rw [card_neighborFinset_eq_degree,d] at e
  have f : (lights Q (Q.neighborFinset x)).card ≤ (lights Q (sites Q)).card :=
    card_le_card (filter_subset_filter _ (neighbors_in Q x))
  omega

/-- Transport of the neighbouring excess with the actual support. -/
theorem limits_copy {t : ℕ} {R : SimpleGraph (Fin t)} (l : Relabel.Labels Q R)
    (b : Limits Q) : Limits R := by
  intro x hx
  obtain ⟨y,xy⟩ := mem_sites.mp hx
  have degrees {i j} (e : R.Adj i j) : Q.degree (l.b i) = R.degree i := by
    have a := l.degrees (l.down e)
    rwa [l.right e,DirectBand.degree_eq,DirectBand.degree_eq] at a
  have same : load Q (Q.neighborFinset (l.b x)) = load R (R.neighborFinset x) := by
    unfold load
    apply sum_bij' (fun u _ => l.f u) (fun i _ => l.b i)
    · intro u hu
      have e := l.up ((mem_neighborFinset _ _ _).mp hu)
      rwa [mem_neighborFinset,← l.right xy] -- the root has an inverse on the support
    · intro i hi
      exact (mem_neighborFinset _ _ _).mpr (l.down ((mem_neighborFinset _ _ _).mp hi))
    · intro u hu
      exact l.left ((mem_neighborFinset _ _ _).mp hu).symm
    · intro i hi
      exact l.right ((mem_neighborFinset _ _ _).mp hi).symm
    · intro u hu
      have e := l.degrees ((mem_neighborFinset _ _ _).mp hu).symm
      rw [DirectBand.degree_eq,DirectBand.degree_eq] at e
      exact congrArg (· - 8) e
  rw [← same,← degrees xy]
  exact b _ (member (l.down xy))

def Firm (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop :=
  ¬ Order67.WitnessCore.Split (toOrderGraph Q) (· ∈ H)

def TwoIn (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) : Prop :=
  ∀ y ∈ H, 2 ≤ degIn Q H y

theorem Firm.mono (hard : Firm Q A) (sub : A ⊆ B) : Firm Q B := by
  rintro ⟨f,h⟩
  exact hard ⟨f,fun _ _ _ _ a b e p c d t r => h (sub a) (sub b) e p (sub c) (sub d) t r⟩

theorem hard_link (m : Minimal Q) (hx : x ∈ sites Q) : Firm Q (Q.neighborFinset x) := by
  rintro ⟨b,h⟩
  have s : Order67.WitnessCore.support (toOrderGraph Q) x := mem_sites.mp hx
  apply Order67.WitnessCore.no_split (minimal_iff_orderMinimal.mp m) s
  exact ⟨b,fun _ _ _ _ p q e r u v f t => h ((mem_neighborFinset _ _ _).mpr p)
    ((mem_neighborFinset _ _ _).mpr q) e r
    ((mem_neighborFinset _ _ _).mpr u) ((mem_neighborFinset _ _ _).mpr v) f t⟩

theorem two_iff : 2 ≤ degIn Q A x ↔
    ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ Q.Adj x y ∧ Q.Adj x z := by
  unfold degIn
  rw [show 2 = 1+1 by rfl,Nat.succ_le_iff,one_lt_card]
  simp only [mem_filter]
  grind

theorem two_link (m : Minimal Q) (x : Fin n) : TwoIn Q (Q.neighborFinset x) := by
  intro y hy
  obtain ⟨z,u,ne,xz,yz,xu,yu⟩ := (minimal_iff_orderMinimal.mp m).two_triangles
    ((mem_neighborFinset _ _ _).mp hy)
  exact two_iff.mpr ⟨_,(mem_neighborFinset _ _ _).mpr xz,_,
    (mem_neighborFinset _ _ _).mpr xu,ne,yz,yu⟩

theorem tf_link (k : Q.CliqueFree 4) (sub : H ⊆ Q.neighborFinset x) :
    Order67.WitnessCore.TriangleFreeOn (toOrderGraph Q) (· ∈ H) :=
  fun _ _ _ ha hb hc t => graphCliqueFour_false k
    ((mem_neighborFinset _ _ _).mp (sub ha)) ((mem_neighborFinset _ _ _).mp (sub hb))
    ((mem_neighborFinset _ _ _).mp (sub hc)) t.1 t.2.1 t.2.2

theorem degree_count (A : Finset (Fin n)) :
    Order67.Reduction.count (fun i => i ∈ A) = A.card := by
  rw [orderCount_eq_gcount]
  simp [gcount,graphSupport]

theorem cross_comm (Q : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    cutMass Q A B = cutMass Q B A := by
  unfold cutMass into
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    if_congr ⟨Adj.symm,Adj.symm⟩ rfl rfl

theorem volume (Q : SimpleGraph (Fin n)) (sub : A ⊆ H) :
    ∑ y ∈ A, into Q H y = mass Q A + cutMass Q A (H \ A) := by
  unfold mass cutMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [valence,valence,valence,← Nat.cast_add,deg_split Q sub]

theorem across (Q : SimpleGraph (Fin n)) (sub : A ⊆ H) :
    ∑ y ∈ H \ A, into Q H y = mass Q (H \ A) + cutMass Q A (H \ A) := by
  rw [volume Q sdiff_subset,Finset.sdiff_sdiff_eq_self sub,cross_comm]

theorem link_bound (k : Q.CliqueFree 4) (sub : H ⊆ Q.neighborFinset x) :
    2 * mass Q H ≤ (H.card : ℤ)^2 :=
  SafeDensity.link_mass (v := x) k H fun _ h => (mem_neighborFinset _ _ _).mp (sub h)

/-- A triangle-free link with no cheap split has fewer edges than
Mantel alone would allow. The proof only uses nonbipartiteness. -/
theorem firm_mass (k : Q.CliqueFree 4) (sub : H ⊆ Q.neighborFinset x)
    (hard : Firm Q H) : 8 * mass Q H ≤ (2*(H.card : ℤ) - 1)^2 := by
  have nonempty : H.Nonempty := by
    by_contra empty
    exact hard ⟨fun _ => false,fun _ _ _ _ e => (empty ⟨_,e⟩).elim⟩
  obtain ⟨z,hz,best⟩ := exists_max_image H (into Q H) nonempty
  let A := H.filter (Q.Adj z)
  let B := H \ A
  have a : A ⊆ H := filter_subset _ _
  have tf := tf_link k sub
  have independent (u v) (hu : u ∈ A) (hv : v ∈ A) (e : Q.Adj u v) : False :=
    tf _ _ _ hz (a hu) (a hv) ⟨(mem_filter.mp hu).2,e,(mem_filter.mp hv).2.symm⟩
  have zero : mass Q A = 0 := by
    apply sum_eq_zero
    intro u hu
    exact sum_eq_zero fun v hv => if_neg (independent u v hu hv)
  have edge : ∃ u ∈ B, ∃ v ∈ B, Q.Adj u v := by
    by_contra no
    apply hard
    refine ⟨fun u => decide (u ∈ A),?_⟩
    intro u v _ _ hu hv e eq
    rcases (decide_eq_decide.mp eq) with ⟨f,g⟩
    by_cases ha : u ∈ A
    · exact (independent u v ha (f ha) e).elim
    exact (no ⟨_,mem_sdiff.mpr ⟨hu,ha⟩,_,mem_sdiff.mpr ⟨hv,mt g ha⟩,e⟩).elim
  obtain ⟨u,hu,v,hv,uv⟩ := edge
  have d : into Q H z = A.card := into_card _ _ _
  have inc (y) (hy : y ∈ B) : into Q H y ≤ (A.card : ℤ) := (best y (mem_sdiff.mp hy).1).trans_eq d
  have hi : mass Q B + cutMass Q A B ≤ B.card * (A.card : ℤ) := by
    have h := sum_le_sum inc
    rw [sum_const,nsmul_eq_mul] at h
    exact (across Q a).symm.trans_le h
  have joint : into Q A u + into Q A v ≤ A.card := by
    have dis : Disjoint (A.filter (Q.Adj u)) (A.filter (Q.Adj v)) := by
      apply Finset.disjoint_left.mpr
      intro i ui vi
      exact tf _ _ _ (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 (a (mem_filter.mp ui).1)
        ⟨uv,(mem_filter.mp vi).2,(mem_filter.mp ui).2.symm⟩
    rw [into_card,into_card,← Nat.cast_add,← card_union_of_disjoint dis]
    exact_mod_cast card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have pair : ({u,v} : Finset (Fin n)) ⊆ B := insert_subset hu (singleton_subset_iff.mpr hv)
  have other (y) (_ : y ∈ B \ {u,v}) : into Q A y ≤ (A.card : ℤ) := by
    rw [into_card]
    exact_mod_cast card_filter_le _ _
  have rest := sum_le_sum other
  rw [sum_sdiff_eq_sub pair,sum_pair uv.ne,sum_const,nsmul_eq_mul,card_sdiff_of_subset pair,
    card_pair uv.ne] at rest
  have two := card_le_card pair
  rw [card_pair uv.ne] at two
  have cross : cutMass Q A B ≤ (B.card : ℤ) * A.card - A.card := by
    rw [cross_comm]
    rw [Nat.cast_sub two] at rest
    unfold cutMass
    push_cast at rest
    linarith only [joint,rest]
  have split : mass Q H = mass Q A + mass Q B + 2 * cutMass Q A B := mass_partition Q a
  have size : (H.card : ℤ) = A.card + (B.card : ℤ) := by
    unfold B
    rw [card_sdiff_of_subset a]
    have := card_le_card a
    omega
  rw [size]
  nlinarith only [split,zero,hi,cross,sq_nonneg (2*(A.card : ℤ) - 2*B.card + 1)]

end
end Erdos151.GeneralLower.Order27
