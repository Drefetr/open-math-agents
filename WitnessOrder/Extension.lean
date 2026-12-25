import WitnessOrder.Singles

/-!
Safe continuation after returning one or more anchors. The same selected
exterior positions work simultaneously for every subset of anchors.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W Y P : Finset (Fin n)} {h : ℕ}

theorem safe_shrink (s : Safe G B) (sub : A ⊆ B) : Safe G A :=
  ⟨fun _ hx _ hy _ hz => s.1 _ (sub hx) _ (sub hy) _ (sub hz),
    fun _ hx _ hy => s.2 _ (sub hx) _ (sub hy)⟩

theorem safe_link (k : G.CliqueFree 4) (sub : A ⊆ G.neighborFinset x) : Safe G A :=
  safe_shrink (Erdos151.Pack_Clique151Pivot_good_neighborhood G k x) sub

/-- Separated private sets with the joint extension property. -/
structure Family (G : SimpleGraph (Fin n)) (A W : Finset (Fin n))
    (p : Fin n → Finset (Fin n)) (h : ℕ) : Prop where
  pw : (A : Set (Fin n)).PairwiseDisjoint p
  sep : ∀ x ∈ A, Disjoint W (p x)
  ind : ∀ x ∈ A, G.IsIndepSet (p x)
  extend : ∀ K ⊆ A, CapOn G (W ∪ K.biUnion p) (h + K.card)

variable {f : Fin n → Finset (Fin n)}

def pool (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) (f : Fin n → Finset (Fin n)) :=
  blank G A Y ∪ A.biUnion f

theorem selected_contact (sub : ∀ x, f x ⊆ markedFibre G A Y x)
    (hx : x ∈ A) (hy : y ∈ pool G A Y f) (e : G.Adj x y) : y ∈ f x := by
  rcases mem_union.mp hy with b|v
  · have t := (mem_filter.mp b).2
    have pos : 0 < degIn G A y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e.symm⟩⟩
    omega
  obtain ⟨i,hi,t⟩ := mem_biUnion.mp v
  have eq := fibre_unique (mem_filter.mp (sub i t)).1 hi hx e
  exact eq ▸ t

theorem selected_family {C : ℕ} (cap : graphCap G C) (safe : Safe G A) (dis : Disjoint A Y)
    (room : A.card + h = C) (sub : ∀ x, f x ⊆ markedFibre G A Y x)
    (ind : ∀ x, G.IsIndepSet (f x)) :
    Family G A (pool G A Y f) (group G A Y) h := by
  refine ⟨disjoint_fibres (G := G) (A := A) (Y := Y) (fun _ _ => filter_subset _ _),
    ?_,fun _ _ => group_independent ..,?_⟩
  · intro x hx
    refine disjoint_left.mpr ?_
    intro y hy p
    have b : Bare G x y := (mem_filter.mp p).2
    exact (mem_filter.mp (sub _ (selected_contact sub hx hy b.1))).2 b
  intro K le T cover ok
  have fit (x) (hx : x ∈ A \ K) (y) (hy : y ∈ T) (e : G.Adj x y) : y ∈ f x := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    rcases mem_union.mp (cover hy) with h|p
    · exact selected_contact sub a h e
    obtain ⟨u,hu,t⟩ := mem_biUnion.mp p
    have eq := fibre_unique (mem_filter.mp t).1 (le hu) a e
    exact (b (eq ▸ hu)).elim
  have joined : Safe G ((A \ K) ∪ T) := by
    refine safe_union_of_no_cross_triangle (safe_shrink safe sdiff_subset) ok ?_ ?_ ?_
    · intro x hx y hy bare
      exact (mem_filter.mp (sub x (fit x hx y hy bare.1))).2 bare
    · intro x hx u hu y hy t
      have only := (mem_filter.mp (sub x (fit x hx y hy t.2.1))).1
      exact t.1.ne (fibre_unique only (mem_sdiff.mp hx).1 (mem_sdiff.mp hu).1 t.2.2)
    · intro y hy z hz x hx t
      exact ind x (fit x hx y hy t.2.1.symm) (fit x hx z hz t.2.2.symm) t.1.ne t.1
  have ext : T ⊆ Y := by
    intro y hy
    rcases mem_union.mp (cover hy) with w|p
    · rcases mem_union.mp w with b|t
      · exact (mem_filter.mp b).1
      obtain ⟨i,_,v⟩ := mem_biUnion.mp t
      exact (fibre_mem (mem_filter.mp (sub i v)).1).1
    obtain ⟨i,_,v⟩ := mem_biUnion.mp p
    exact (fibre_mem (mem_filter.mp v).1).1
  have charge := (graphCap_iff_order67Cap G C).mp cap _ joined
  rw [card_union_of_disjoint (dis.mono sdiff_subset ext)] at charge
  have := card_sdiff_add_card_eq_card le
  omega

def credit (A : Finset (Fin n)) (p : Fin n → Finset (Fin n)) :=
  ∑ x ∈ A, max 2 (p x).card

/-- Two simultaneous lower estimates for the clipped contact count. -/
theorem exterior_family (k : G.CliqueFree 4) (cap : graphCap G 14) (safe : Safe G A)
    (dis : Disjoint A Y) (room : A.card + h = 14) (few : ∀ x ∈ A, degIn G Y x ≤ 6) :
    ∃ W, Family G A W (group G A Y) h ∧
      Y.card ≤ clipped G A Y + W.card ∧
      2 * Y.card ≤ clipped G A Y + 2 * W.card + credit A (group G A Y) := by
  obtain ⟨f,sub,ind,paid⟩ := choose_marked k few
  have full : ∀ x ∈ A, f x ⊆ fibre G A Y x :=
    fun x _ => (sub x).trans (filter_subset _ _)
  have sep : Disjoint (blank G A Y) (A.biUnion f) := by
    apply (disjoint_biUnion_right ..).mpr
    intro x hx
    refine disjoint_left.mpr fun y b u => ?_
    have := (mem_filter.mp b).2
    have := (fibre_mem (full x hx u)).2.1
    omega
  refine ⟨pool G A Y f,selected_family cap safe dis room sub ind,?_⟩
  have costs := sum_le_sum paid
  rw [sum_add_distrib,← mul_sum,← single_count] at costs
  rw [pool,card_union_of_disjoint sep,card_biUnion (disjoint_fibres full),credit]
  obtain ⟨a,b⟩ := clipped_count G A Y
  omega

variable {p : Fin n → Finset (Fin n)}

theorem Family.cap (T : Family G A W p h) : CapOn G W h := by
  simpa using T.extend ∅ (empty_subset _)

theorem Family.more (T : Family G A W p h) (hx : x ∈ A) :
    CapOn G (W ∪ p x) (h+1) := by
  simpa using T.extend {x} (singleton_subset_iff.mpr hx)

theorem Family.size (T : Family G A W p h) (hx : x ∈ A) : (p x).card ≤ h+1 :=
  T.more hx _ subset_union_right (safe_of_independent (T.ind x hx))

end
end Erdos151.GeneralLower.Order27
