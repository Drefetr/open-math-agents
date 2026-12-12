import Order67Reduction

/-! Coherent disjoint triples have cardinality divisible by three. -/
namespace Erdos151.Order67.AfterIsolation
open Finset
open scoped Classical

theorem coherent_triple_fibres_card_divisible {α : Type*} [DecidableEq α]
    (Y : Finset α) (f : α → Finset α)
    (hSelf : ∀ x ∈ Y, x ∈ f x) (hSub : ∀ x ∈ Y, f x ⊆ Y)
    (hCard : ∀ x ∈ Y, (f x).card = 3)
    (hCoherent : ∀ x ∈ Y, ∀ y ∈ f x, f y = f x) : 3 ∣ Y.card := by
  let F := Y.image f
  have hFdis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    have hzaEq := hCoherent a ha z hza
    have hzbEq := hCoherent b hb z hzb
    exact hAB (hzaEq.symm.trans hzbEq)
  have hUnion : F.biUnion id = Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact hSub x hx hzA
    · intro hz
      exact mem_biUnion.mpr ⟨f z,mem_image.mpr ⟨z,hz,rfl⟩,hSelf z hz⟩
  have hEach : ∀ A ∈ F, A.card = 3 := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact hCard x hx
  have hCount : Y.card = 3 * F.card := by
    calc
      Y.card = (F.biUnion id).card := by rw [hUnion]
      _ = ∑ A ∈ F, A.card := by
        change (F.biUnion (fun x => x)).card = _
        rw [card_biUnion hFdis]
      _ = ∑ _A ∈ F, (3 : Nat) := sum_congr rfl hEach
      _ = 3 * F.card := by simp [Nat.mul_comm]
  exact ⟨F.card,hCount⟩

theorem twelve_vertices_no_one_mixed_fibre {α : Type*} [DecidableEq α]
    (Y K : Finset α) (hY : Y.card = 12) (hKsub : K ⊆ Y)
    (hK : K.card = 1 ∨ K.card = 2) (f : α → Finset α)
    (hSelf : ∀ x ∈ Y \ K, x ∈ f x) (hSub : ∀ x ∈ Y \ K, f x ⊆ Y \ K)
    (hCard : ∀ x ∈ Y \ K, (f x).card = 3)
    (hCoherent : ∀ x ∈ Y \ K, ∀ y ∈ f x, f y = f x) : False := by
  have hDiv := coherent_triple_fibres_card_divisible (Y \ K) f hSelf hSub hCard hCoherent
  obtain ⟨n,hn⟩ := hDiv
  have hPart := card_sdiff_add_card_eq_card hKsub
  rcases hK with h1 | h2 <;> omega

theorem twelve_coherent_triples_no_small_exception {α : Type*} [DecidableEq α]
    (Y K : Finset α) (hY : Y.card = 12) (hKsub : K ⊆ Y) (hK : K.card ≤ 2)
    (f : α → Finset α)
    (hSelf : ∀ x ∈ Y \ K, x ∈ f x) (hSub : ∀ x ∈ Y \ K, f x ⊆ Y \ K)
    (hCard : ∀ x ∈ Y \ K, (f x).card = 3)
    (hCoherent : ∀ x ∈ Y \ K, ∀ y ∈ f x, f y = f x) : K = ∅ := by
  apply card_eq_zero.mp
  by_contra hn
  have hCases : K.card = 1 ∨ K.card = 2 := by omega
  exact twelve_vertices_no_one_mixed_fibre Y K hY hKsub hCases f hSelf hSub hCard hCoherent

theorem twelve_coherent_triples_no_at_most_two_mixed_vertices {α : Type*} [DecidableEq α]
    (Y : Finset α) (hY : Y.card = 12) (f : α → Finset α)
    (hSelf : ∀ x ∈ Y, x ∈ f x) (hCard : ∀ x ∈ Y, (f x).card = 3)
    (hCoherent : ∀ x ∈ Y, ∀ y ∈ f x, y ∈ Y → f y = f x)
    (hMixed : (Y.filter fun x => ¬ f x ⊆ Y).card ≤ 2) :
    ∀ x ∈ Y, f x ⊆ Y := by
  let A := Y.filter fun x => ¬ f x ⊆ Y
  have hAsub : A ⊆ Y := filter_subset _ _
  have hA2 : A.card ≤ 2 := hMixed
  have hSelf' (x : α) (hx : x ∈ Y \ A) : x ∈ f x := hSelf x (mem_sdiff.mp hx).1
  have hSub' (x : α) (hx : x ∈ Y \ A) : f x ⊆ Y \ A := by
    have hxY := (mem_sdiff.mp hx).1
    have hxNot := (mem_sdiff.mp hx).2
    have hxSub : f x ⊆ Y := by
      by_contra hn
      exact hxNot (mem_filter.mpr ⟨hxY,hn⟩)
    intro y hy
    have hyY := hxSub hy
    have hEq := hCoherent x hxY y hy hyY
    refine mem_sdiff.mpr ⟨hyY,?_⟩
    intro hyA
    have hn := (mem_filter.mp hyA).2
    apply hn
    rw [hEq]
    exact hxSub
  have hCard' (x : α) (hx : x ∈ Y \ A) : (f x).card = 3 := hCard x (mem_sdiff.mp hx).1
  have hCoh' (x : α) (hx : x ∈ Y \ A) (y : α) (hy : y ∈ f x) : f y = f x :=
    hCoherent x (mem_sdiff.mp hx).1 y hy (mem_sdiff.mp (hSub' x hx hy)).1
  have hAempty := twelve_coherent_triples_no_small_exception Y A hY hAsub hA2 f hSelf' hSub' hCard' hCoh'
  intro x hx
  by_contra hn
  have hh : x ∈ A := mem_filter.mpr ⟨hx,hn⟩
  rw [hAempty] at hh
  simpa using hh

#print axioms coherent_triple_fibres_card_divisible
#print axioms twelve_vertices_no_one_mixed_fibre
#print axioms twelve_coherent_triples_no_small_exception
#print axioms twelve_coherent_triples_no_at_most_two_mixed_vertices
end Erdos151.Order67.AfterIsolation
