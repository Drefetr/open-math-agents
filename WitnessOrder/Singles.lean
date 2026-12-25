import WitnessOrder.Local

/-!
Classify exterior vertices by the number of contacts with the anchor set.
All bare labels are those of the original graph. We keep up to two
nonadjacent marked singletons for each anchor.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W Y P : Finset (Fin n)} {h : ℕ}

def blank (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) :=
  Y.filter fun y => degIn G A y = 0

def single (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) :=
  Y.filter fun y => degIn G A y = 1

def fibre (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) (x : Fin n) :=
  (single G A Y).filter (G.Adj x)

def group (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) (x : Fin n) :=
  (fibre G A Y x).filter (Bare G x)

def markedFibre (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) (x : Fin n) :=
  (fibre G A Y x).filter fun y => ¬ Bare G x y

def clipped (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) : ℕ :=
  ∑ y ∈ Y, min 2 (degIn G A y)

theorem fibre_mem (hy : y ∈ fibre G A Y x) : y ∈ Y ∧ degIn G A y = 1 ∧ G.Adj x y :=
  ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp (mem_filter.mp hy).1).2,
    (mem_filter.mp hy).2⟩

theorem fibre_unique (hy : y ∈ fibre G A Y x) (hx : x ∈ A) (hv : v ∈ A)
    (e : G.Adj v y) : x = v :=
  card_le_one_iff.mp (le_of_eq (show (A.filter (G.Adj y)).card = 1 from (fibre_mem hy).2.1))
    (mem_filter.mpr ⟨hx,(fibre_mem hy).2.2.symm⟩) (mem_filter.mpr ⟨hv,e.symm⟩)

theorem disjoint_fibres {f : Fin n → Finset (Fin n)} (inc : ∀ x ∈ A, f x ⊆ fibre G A Y x) :
    (A : Set (Fin n)).PairwiseDisjoint f := by
  intro x hx v hv ne
  exact disjoint_left.mpr fun _ a b =>
    ne (fibre_unique (inc _ hx a) hx hv (fibre_mem (inc _ hv b)).2.2)

theorem single_count (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) :
    (single G A Y).card = ∑ x ∈ A, (fibre G A Y x).card := by
  have eq : single G A Y = A.biUnion (fibre G A Y) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := card_pos.mp
        (show 0 < (A.filter (G.Adj y)).card from Nat.zero_lt_one.trans_eq (mem_filter.mp hy).2.symm)
      obtain ⟨ha,e⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨x,ha,mem_filter.mpr ⟨hy,e.symm⟩⟩
    · intro hy
      obtain ⟨x,_,h⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp h).1
  rw [eq,card_biUnion (disjoint_fibres fun _ _ => Subset.refl _)]

theorem clipped_count (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) :
    clipped G A Y + 2 * (blank G A Y).card + (single G A Y).card = 2 * Y.card ∧
    Y.card ≤ clipped G A Y + (blank G A Y).card := by
  have sum (p : Fin n → Prop) [DecidablePred p] : (Y.filter p).card = ∑ y ∈ Y, if p y then 1 else 0 := by simp
  constructor
  · rw [clipped,blank,single,sum,sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
      Nat.mul_comm 2 Y.card,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y _
    split_ifs <;> omega
  · rw [clipped,blank,sum,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ Y, 1 := by simp
      _ ≤ _ := sum_le_sum fun y _ => by split_ifs <;> omega

theorem selection (k : G.CliqueFree 4) (near : ∀ y ∈ P, G.Adj x y) :
    ∃ J ⊆ P, G.IsIndepSet J ∧
      (P.card = 0 → J.card = 0) ∧ (0 < P.card → 1 ≤ J.card) ∧ (3 ≤ P.card → 2 ≤ J.card) := by
  by_cases big : 2 < P.card
  · obtain ⟨a,ha,b,hb,c,hc,u,v,w⟩ := two_lt_card.mp big
    obtain ⟨i,hi,j,hj,ne,off⟩ : ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ ¬ G.Adj i j := by
      by_contra! all
      exact graphCliqueFour_false k (near a ha) (near b hb) (near c hc)
        (all _ ha _ hb u) (all _ hb _ hc w) (all _ hc _ ha v.symm)
    refine ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),?_,?_⟩
    · intro u hu v hv diff edge
      change u ∈ ({i,j} : Finset (Fin n)) at hu
      change v ∈ ({i,j} : Finset (Fin n)) at hv
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact diff rfl
      · exact off edge
      · exact off edge.symm
      · exact diff rfl
    · rw [card_pair ne]
      omega
  rcases P.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ⟨∅,Subset.refl _,by simp,by simp⟩
  · have := card_pos.mpr ⟨_,hi⟩
    refine ⟨{i},singleton_subset_iff.mpr hi,by simp,?_⟩
    rw [card_singleton]
    omega

theorem choose_marked (k : G.CliqueFree 4) (few : ∀ x ∈ A, degIn G Y x ≤ 6) :
    ∃ f : Fin n → Finset (Fin n), (∀ x, f x ⊆ markedFibre G A Y x) ∧
    (∀ x, G.IsIndepSet (f x)) ∧ (∀ x ∈ A,
      (fibre G A Y x).card ≤ 2 * (f x).card + max 2 (group G A Y x).card) := by
  choose f sub ind empty one two using fun x =>
    selection (x := x) (P := markedFibre G A Y x) k
      (fun _ h => (fibre_mem (mem_filter.mp h).1).2.2)
  refine ⟨f,sub,ind,?_⟩
  intro x hx
  have total : (group G A Y x).card + (markedFibre G A Y x).card =
      (fibre G A Y x).card := card_filter_add_card_filter_not ..
  have inc : fibre G A Y x ⊆ Y.filter (G.Adj x) := fun _ h =>
    mem_filter.mpr ⟨(fibre_mem h).1,(fibre_mem h).2.2⟩
  have := (card_le_card inc).trans (few x hx)
  have := one x
  have := two x
  omega

theorem group_independent (G : SimpleGraph (Fin n)) (A Y : Finset (Fin n)) (x : Fin n) :
    G.IsIndepSet (group G A Y x) := by
  intro i hi j hj _ e
  have p : Bare G x i := (mem_filter.mp hi).2
  have q : Bare G x j := (mem_filter.mp hj).2
  exact p.2 ⟨j,q.1.symm,e.symm⟩

end
end Erdos151.GeneralLower.Order27
