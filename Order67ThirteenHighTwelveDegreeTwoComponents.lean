import Order67ThirteenHighTwelveDegreeTwoPaths
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Degree-two vertices can meet the rest of a graph only at the ends of their path components. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

noncomputable def outsideNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Set V) (x : V) : Finset V :=
  open Classical in univ.filter (fun y => y ∉ A ∧ G.Adj x y)

open Classical in
theorem degree_two_component_attachments
    {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hDeg : ∀ x ∈ A, (univ.filter (G.Adj x)).card = 2)
    (C : (G.induce A).ConnectedComponent) :
    ∃ (u v : C) (p : C.toSimpleGraph.Walk u v), p.IsPath ∧
      (∀ x, x ∈ p.support) ∧
      (∀ i j, i < j → j ≤ p.length →
        (C.toSimpleGraph.Adj (p.getVert i) (p.getVert j) ↔
          j = i + 1 ∨ (i = 0 ∧ j = p.length ∧ C.toSimpleGraph.Adj u v))) ∧
      (∀ i, 0 < i → i < p.length → outsideNeighbors G A (p.getVert i).val.val = ∅) ∧
      (p.length = 0 → (outsideNeighbors G A u.val.val).card = 2) ∧
      (0 < p.length → (¬ (1 < p.length ∧ C.toSimpleGraph.Adj u v)) →
        (outsideNeighbors G A u.val.val).card = 1 ∧ (outsideNeighbors G A v.val.val).card = 1) ∧
      (1 < p.length → C.toSimpleGraph.Adj u v →
        outsideNeighbors G A u.val.val = ∅ ∧ outsideNeighbors G A v.val.val = ∅) := by
  let f : C → V := fun x => x.val.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hFAdj (x y : C) : C.toSimpleGraph.Adj x y ↔ G.Adj (f x) (f y) := Iff.rfl
  have hThree {x a b c : V} (hx : x ∈ A) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c) :
      a = b ∨ a = c ∨ b = c := by
    by_contra! hn
    have hs : ({a,b,c} : Finset V) ⊆ univ.filter (G.Adj x) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ha⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,hb⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hc⟩)))
    have h := card_le_card hs
    rw [card_insert_of_notMem (by simp [hn.1,hn.2.1]), card_pair hn.2.2, hDeg x hx] at h
    omega
  have hLocal {x a b c : C} (ha : C.toSimpleGraph.Adj x a) (hb : C.toSimpleGraph.Adj x b)
      (hc : C.toSimpleGraph.Adj x c) : a = b ∨ a = c ∨ b = c := by
    rcases hThree x.val.property ((hFAdj _ _).mp ha) ((hFAdj _ _).mp hb) ((hFAdj _ _).mp hc) with h | h | h
    · exact Or.inl (hf h)
    · exact Or.inr (Or.inl (hf h))
    · exact Or.inr (Or.inr (hf h))
  obtain ⟨u,v,p,hPath,hCover,hAdj⟩ := connected_degree_two_path C.connected_toSimpleGraph @hLocal
  have hCAdj (x : C) (y : V) (hyA : y ∈ A) (hxy : G.Adj (f x) y) :
      ∃ z : C, f z = y ∧ C.toSimpleGraph.Adj x z := by
    let yA : A := ⟨y,hyA⟩
    have hyC : yA ∈ C := C.mem_supp_of_adj_mem_supp x.property hxy
    exact ⟨⟨yA,hyC⟩, rfl, hxy⟩
  have hNoOutside (x a b : C) (ha : C.toSimpleGraph.Adj x a) (hb : C.toSimpleGraph.Adj x b)
      (hne : a ≠ b) : outsideNeighbors G A (f x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨_, hyA, hyAdj⟩ := mem_filter.mp hy
    rcases hThree x.val.property ((hFAdj _ _).mp ha) ((hFAdj _ _).mp hb) hyAdj with h | h | h
    · exact hne (hf h)
    · exact hyA (h ▸ a.val.property)
    · exact hyA (h ▸ b.val.property)
  have hNeighborParts (x : C) (S : Finset V)
      (hS : ∀ y : V, y ∈ S ↔ y ∈ A ∧ G.Adj (f x) y) :
      (outsideNeighbors G A (f x)).card + S.card = 2 := by
    let B := outsideNeighbors G A (f x)
    have hEq : B ∪ S = univ.filter (G.Adj (f x)) := by
      ext y
      simp only [B, outsideNeighbors, mem_union, mem_filter, mem_univ, true_and, hS]
      tauto
    have hd : Disjoint B S := disjoint_left.mpr fun y hy hs =>
      (mem_filter.mp hy).2.1 ((hS y).mp hs).1
    rw [← card_union_of_disjoint hd, hEq, hDeg (f x) x.val.property]
  have hVertex (i : ℕ) (hi : i ≤ p.length) (j : ℕ) (hj : j ≤ p.length) (he : i ≠ j) :
      p.getVert i ≠ p.getVert j := fun h => he (hPath.getVert_injOn hi hj h)
  refine ⟨u,v,p,hPath,hCover,hAdj,?_,?_,?_,?_⟩
  · intro i hi hil
    have ha := p.adj_getVert_succ (show i-1 < p.length by omega)
    rw [show i - 1 + 1 = i by omega] at ha
    exact hNoOutside _ _ _ ha.symm (p.adj_getVert_succ hil)
      (hVertex (i-1) (by omega) (i+1) (by omega) (by omega))
  · intro hn
    have h := hNeighborParts u ∅ (fun y => by
      constructor
      · simp
      · rintro ⟨hyA, huy⟩
        obtain ⟨z, _, huz⟩ := hCAdj u y hyA huy
        obtain ⟨i, hi, hib⟩ := Walk.mem_support_iff_exists_getVert.mp (hCover z)
        have he : i = 0 := by omega
        rw [he, Walk.getVert_zero] at hi
        rw [← hi] at huz
        exact (C.toSimpleGraph.irrefl huz).elim)
    simpa using h
  · intro hn hOpen
    have hLeft : C.toSimpleGraph.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ hn
    have hRight : C.toSimpleGraph.Adj v (p.getVert (p.length - 1)) := by
      have ha := (p.adj_getVert_succ (show p.length - 1 < p.length by omega)).symm
      rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at ha
    have hMemLeft (z : C) (hz : C.toSimpleGraph.Adj u z) : z = p.getVert 1 := by
      obtain ⟨i, hi, hib⟩ := Walk.mem_support_iff_exists_getVert.mp (hCover z)
      have hip : 0 < i := by
        by_contra! h
        have he : i = 0 := by omega
        rw [he, Walk.getVert_zero] at hi
        rw [← hi] at hz
        exact C.toSimpleGraph.irrefl hz
      have hLink : C.toSimpleGraph.Adj (p.getVert 0) (p.getVert i) := by simpa only [Walk.getVert_zero, hi] using hz
      rcases (hAdj 0 i hip hib).mp hLink with h | ⟨_, h, hc⟩
      · simpa [h] using hi.symm
      · by_cases h1 : i = 1
        · simpa [h1] using hi.symm
        · exact (hOpen ⟨by omega, hc⟩).elim
    have hMemRight (z : C) (hz : C.toSimpleGraph.Adj v z) : z = p.getVert (p.length - 1) := by
      obtain ⟨i, hi, hib⟩ := Walk.mem_support_iff_exists_getVert.mp (hCover z)
      have hip : i < p.length := by
        by_contra! h
        have he : i = p.length := by omega
        rw [he, Walk.getVert_length] at hi
        rw [← hi] at hz
        exact C.toSimpleGraph.irrefl hz
      have hLink : C.toSimpleGraph.Adj (p.getVert i) (p.getVert p.length) := by
        simpa only [Walk.getVert_length, hi] using hz.symm
      rcases (hAdj i p.length hip (Nat.le_refl _)).mp hLink with h | ⟨h, _, hc⟩
      · simpa [show i = p.length - 1 by omega] using hi.symm
      · by_cases h1 : p.length = 1
        · simpa [h, h1] using hi.symm
        · exact (hOpen ⟨by omega, hc⟩).elim
    have hCount (x z : C) (hAdj : C.toSimpleGraph.Adj x z)
        (hUnique : ∀ y : C, C.toSimpleGraph.Adj x y → y = z) : (outsideNeighbors G A (f x)).card = 1 := by
      have h := hNeighborParts x {f z} (fun y => by
        rw [mem_singleton]
        constructor
        · rintro rfl
          exact ⟨z.val.property, (hFAdj _ _).mp hAdj⟩
        · rintro ⟨hyA,hxy⟩
          obtain ⟨a, rfl, ha⟩ := hCAdj x y hyA hxy
          rw [hUnique a ha])
      rw [card_singleton] at h
      omega
    exact ⟨hCount _ _ hLeft hMemLeft, hCount _ _ hRight hMemRight⟩
  · intro hn hc
    have ha : C.toSimpleGraph.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ (show 0 < p.length by omega)
    have hb : C.toSimpleGraph.Adj v (p.getVert (p.length-1)) := by
      have hh := (p.adj_getVert_succ (show p.length - 1 < p.length by omega)).symm
      rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at hh
    have h1 : p.getVert 1 ≠ v := by
      simpa only [Walk.getVert_length] using (hVertex 1 (by omega) p.length (le_refl _) (by omega))
    have h0 : p.getVert (p.length-1) ≠ u := by
      simpa only [Walk.getVert_zero] using (hVertex (p.length-1) (by omega) 0 (by omega) (by omega))
    exact ⟨hNoOutside _ _ _ ha hc h1, hNoOutside _ _ _ hb hc.symm h0⟩

#print axioms degree_two_component_attachments
end Erdos151.Order67.RankTwelveCrossing
