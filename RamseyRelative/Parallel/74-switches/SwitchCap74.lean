import SwitchBase74

/-!
# The private cap

Count occupied switches before identifying the pattern. In a proper pattern
the reserved copies of the selected core points are all missing from the
one possible pattern fibre. No restriction on core edges is used there.
-/
namespace Price58.R6.Switches
open Finset Sum

private theorem extra_count {O P : Finset ℕ} {n : ℕ} (E : Finset (↥O × Fin n))
    (used : ∀ e ∈ E, e.1.val ∈ P) : E.card ≤ n * P.card := by
  have h : E.card ≤ ((univ : Finset (Fin n)) ×ˢ P).card := by
    refine card_le_card_of_injOn (fun e => (e.2, e.1.val)) ?_ ?_
    · exact fun e he => mem_product.mpr ⟨mem_univ _, used e he⟩
    · intro e _ f _ eq
      exact Prod.ext (Subtype.ext (congrArg Prod.snd eq)) (congrArg Prod.fst eq)
  rwa [card_product,card_univ,Fintype.card_fin] at h

/-- Either a whole shore's worth of capacity is unused, or there is
an occupied point at every bit of a single pattern. -/
private theorem shore_count {O : Finset ℕ} {n : ℕ}
    (R : Finset ((↥O × Bool) × Fin n))
    (same : ∀ r ∈ R, ∀ s ∈ R, r.1.1 = s.1.1 → r.1.2 = s.1.2) :
    R.card + n ≤ O.card * n ∨
    (R.card ≤ O.card * n ∧ ∃ P ⊆ O, ∀ i : ↥O, ∃ j, ((i,decide (i.val ∈ P)),j) ∈ R) := by
  let A := R.image (fun r => r.1.1.val)
  have sub : A ⊆ O := by
    intro i hi
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    exact r.1.1.property
  have size : R.card ≤ (A ×ˢ (univ : Finset (Fin n))).card := by
    refine card_le_card_of_injOn (fun r => (r.1.1.val,r.2)) ?_ ?_
    · exact fun r hr => mem_product.mpr ⟨mem_image_of_mem _ hr, mem_univ _⟩
    · intro r hr s hs eq
      have e : r.1.1 = s.1.1 := Subtype.ext (congrArg Prod.fst eq)
      exact Prod.ext (Prod.ext e (same r hr s hs e)) ((Prod.mk.inj eq).2)
  rw [card_product,card_univ,Fintype.card_fin] at size
  by_cases full : O ⊆ A
  · let P := O.filter (fun i => ∃ r ∈ R, r.1.1.val = i ∧ r.1.2 = true)
    refine Or.inr ⟨size.trans (Nat.mul_le_mul_right n (card_le_card sub)),P,
      filter_subset _ _,?_⟩
    intro i
    obtain ⟨r,hr,e⟩ := mem_image.mp (full i.property)
    have eq : r.1.1 = i := Subtype.ext e
    have bit : r.1.2 = decide (i.val ∈ P) := by
      by_cases hi : i.val ∈ P
      · obtain ⟨s,hs,es,ts⟩ := (mem_filter.mp hi).2
        rw [same r hr s hs (Subtype.ext (e.trans es.symm)),ts,decide_eq_true hi]
      · rw [decide_eq_false hi]
        exact Bool.eq_false_iff.mpr fun tr => hi (mem_filter.mpr ⟨i.property,r,hr,e,tr⟩)
    refine ⟨r.2,?_⟩
    rw [← bit, ← eq]
    exact hr
  · have lt := card_lt_card (show A ⊂ O from ⟨sub,full⟩)
    have b := Nat.mul_le_mul_right n (show A.card + 1 ≤ O.card from lt)
    rw [Nat.add_mul,Nat.one_mul] at b
    exact Or.inl ((Nat.add_le_add_right size n).trans b)

/-- Matching into the reserved first summand of the one possible fibre. -/
private theorem fibre_count {X I : Type} [Fintype X] {d : I → ℕ} (p : I)
    (S : Finset X) (F : Finset (Σ i, X ⊕ Fin (d i)))
    (only : ∀ z ∈ F, z.1 = p) (apart : ∀ x ∈ S, (⟨p,inl x⟩ : Σ i, X ⊕ Fin (d i)) ∉ F) :
    S.card + F.card ≤ Fintype.card X + d p := by
  classical
  let f : X ⊕ Fin (d p) → (Σ i, X ⊕ Fin (d i)) := fun x => ⟨p,x⟩
  let g : X → (Σ i, X ⊕ Fin (d i)) := fun x => f (inl x)
  have inj : Function.Injective g := by
    intro x y eq
    exact inl.inj (eq_of_heq (Sigma.mk.inj eq).2)
  have dis : Disjoint (S.image g) F := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact apart x hx
  have sub : S.image g ∪ F ⊆ univ.image f := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨inl x,mem_univ _,rfl⟩
    · rcases z with ⟨i,t⟩
      have e : i = p := only _ h
      subst i
      exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rwa [card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,
    Fintype.card_sum,Fintype.card_fin] at h

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
    {Q : Graph (M ⊕ Fin 3)} (K : Input Q T)

/-- The count outside the switches once every coordinate is occupied. -/
private theorem selected_count (S : Finset (M ⊕ Fin 3)) (A : Finset T)
    (E : Finset (Extra K)) (F : Finset (Z K))
    (miss : Leaves.Misses Q S) (free : K.H.Free A)
    (markers : ∀ x ∈ S, K.marker x ∉ A)
    (apart : ∀ p : Pat K, ∀ x ∈ S, (⟨p,inl x⟩ : Z K) ∉ F)
    (P : Finset ℕ) (sub : P ⊆ K.O) (avail : A ⊆ P.biUnion K.part)
    (used : ∀ e ∈ E, e.1.val ∈ P) (matchP : ∀ z ∈ F, z.1.val = P) :
    S.card + A.card + E.card + F.card ≤ c K := by
  have ex := extra_count E used
  by_cases h : K.O ⊆ P
  · have eq := Subset.antisymm sub h
    subst P
    have none : F = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      z.1.property.2 (by rw [matchP z hz])
    have core := K.cap S A miss free markers
    rw [none,card_empty,c]
    omega
  · let p : Pat K := ⟨P,sub,h⟩
    have only : ∀ z ∈ F, z.1 = p := fun z hz => Subtype.ext (matchP z hz)
    have fibre := fibre_count p S F only (apart p)
    have original := pick_max K P A avail free
    have size := fiber_size K p
    change b K * P.card + (pick K P).card + (Fintype.card (M ⊕ Fin 3) + surplus K p) =
      c K at size
    omega

/-- The local upper bound. Only core triangles and incidences at private
points are needed, so ambient safety suffices when those incidences stay bare. -/
theorem cap (S : Finset (M ⊕ Fin 3)) (B : Finset (Y K)) (miss : Leaves.Misses Q S)
    (free : (graph K).Free B) (apart : ∀ x ∈ S, ∀ y ∈ B, ¬ contact K y x) :
    S.card + B.card ≤ k K := by
  let A := B.toLeft
  let E := B.toRight.toLeft
  let F := B.toRight.toRight.toLeft
  let R := B.toRight.toRight.toRight
  have a (u : T) (hu : u ∈ A) : inl u ∈ B := mem_toLeft.mp hu
  have e (u : Extra K) (hu : u ∈ E) : inr (inl u) ∈ B :=
    mem_toRight.mp (mem_toLeft.mp hu)
  have z (u : Z K) (hu : u ∈ F) : inr (inr (inl u)) ∈ B :=
    mem_toRight.mp (mem_toRight.mp (mem_toLeft.mp hu))
  have r (u : Shore K) (hu : u ∈ R) : inr (inr (inr u)) ∈ B :=
    mem_toRight.mp (mem_toRight.mp (mem_toRight.mp hu))
  have count : B.card = A.card + (E.card + (F.card + R.card)) := by
    dsimp only [A,E,F,R]
    rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight, card_toLeft_add_card_toRight]
  have same : ∀ u ∈ R, ∀ v ∈ R, u.1.1 = v.1.1 → u.1.2 = v.1.2 := by
    intro u hu v hv eq
    by_contra ne
    exact free _ (r u hu) _ (r v hv) ⟨congrArg Subtype.val eq,ne⟩
  rw [k,count]
  rcases shore_count R same with empty | ⟨bound,P,sub,hit⟩
  · have non := l_large K
    have ss := S.card_le_univ
    have sa := A.card_le_univ
    have se := E.card_le_univ
    have sf := F.card_le_univ
    omega
  have avail : A ⊆ P.biUnion K.part := by
    intro u hu
    obtain ⟨i,hi,mem⟩ := K.cover u
    obtain ⟨j,hj⟩ := hit ⟨i,hi⟩
    refine mem_biUnion.mpr ⟨i,?_,mem⟩
    by_contra out
    exact free _ (a u hu) _ (r _ hj) ⟨mem,decide_eq_false out⟩
  have used : ∀ u ∈ E, u.1.val ∈ P := by
    intro u hu
    by_contra out
    obtain ⟨j,hj⟩ := hit u.1
    exact free _ (e u hu) _ (r _ hj) ⟨rfl,decide_eq_false out⟩
  have matchP : ∀ u ∈ F, u.1.val = P := by
    intro u hu
    ext i
    by_cases hi : i ∈ K.O
    · obtain ⟨j,hj⟩ := hit ⟨i,hi⟩
      have sameBit : bit P i = bit u.1.val i := by
        by_contra ne
        exact free _ (z u hu) _ (r _ hj) ne
      exact ⟨fun h => of_decide_eq_true (sameBit.trans (decide_eq_true h)),
        fun h => of_decide_eq_true (sameBit.symm.trans (decide_eq_true h))⟩
    · exact ⟨fun h => False.elim (hi (u.1.property.1 h)),fun h => False.elim (hi (sub h))⟩
  have left := selected_count K S A E F miss
    (fun u hu v hv => free _ (a u hu) _ (a v hv))
    (fun x hx h => apart x hx _ (a _ h) rfl)
    (fun _ x hx h => apart x hx _ (z _ h) rfl)
    P sub avail used matchP
  omega

/-- One contact for the marker and one for each proper pattern. -/
private def reserved (x : M ⊕ Fin 3) : Unit ⊕ Pat K → Y K
  | inl _ => inl (K.marker x)
  | inr p => inr (inr (inl ⟨p,inl x⟩))

private theorem reserved_inj (x : M ⊕ Fin 3) : Function.Injective (reserved K x) := by
  rintro (u|p) (v|q) eq
  · rfl
  · cases eq
  · cases eq
  · exact congrArg inr (Sigma.mk.inj (inl.inj (inr.inj (inr.inj eq)))).1

/-- The empty pattern alone already leaves space for a full round of
surplus contacts at the required margin at each of the three roots. -/
private theorem room :
    ∃ p : Pat K, 3 * (4 * (Fintype.card (M ⊕ Fin 3) - 1) + 1) ≤ surplus K p := by
  let p : Pat K := ⟨∅, empty_subset _, fun h => notMem_empty _ (h K.last_mem)⟩
  refine ⟨p,?_⟩
  have low := Nat.mul_le_mul_left (b K) K.two
  rw [Nat.mul_two] at low
  have hb : b K = Fintype.card T + 15 * Fintype.card (M ⊕ Fin 3) + 11 := rfl
  have small := card_le_univ (pick K p.val)
  have size := fiber_size K p
  rw [show p.val = ∅ from rfl, card_empty, Nat.mul_zero, c] at size
  change (pick K ∅).card ≤ Fintype.card T at small
  omega

open Classical in
/-- Every nonroot contact is reserved. At root a we count the same
reserved positions and the extra indices 3i+a in just the empty pattern. -/
theorem strict_dominance (a : Fin 3) (x : M) :
    (univ.filter (fun u => contact K u (inl x))).card + 4 * (Fintype.card (M ⊕ Fin 3) - 1) <
      (univ.filter (fun u => contact K u (inr a))).card := by
  have left : univ.filter (fun u => contact K u (inl x)) ⊆
      univ.image (reserved K (inl x)) := by
    intro y hy
    have h := (mem_filter.mp hy).2
    rcases y with t|e|⟨p,u|j⟩|s
    · exact mem_image.mpr ⟨inl (),mem_univ _,congrArg inl (Eq.symm h)⟩
    · exact False.elim h
    · change u = inl x at h
      subst u
      exact mem_image.mpr ⟨inr p,mem_univ _,rfl⟩
    · cases h
    · exact False.elim h
  have right : univ.image (reserved K (inr a)) ⊆
      univ.filter (fun u => contact K u (inr a)) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,by cases i <;> rfl⟩
  let n := 4 * (Fintype.card (M ⊕ Fin 3) - 1) + 1
  obtain ⟨p,space⟩ := room K
  change 3 * n ≤ surplus K p at space
  let idx : Fin n → Fin (surplus K p) := fun i => ⟨3 * i.val + a.val,by omega⟩
  let extra : Fin n → Y K := fun i => inr (inr (inl ⟨p,inr (idx i)⟩))
  have inj : Function.Injective extra := by
    intro i j eq
    have e : idx i = idx j := inr.inj
      (eq_of_heq (Sigma.mk.inj (inl.inj (inr.inj (inr.inj eq)))).2)
    have h : 3 * i.val + a.val = 3 * j.val + a.val := congrArg Fin.val e
    exact Fin.ext (by omega)
  have dis : Disjoint (univ.image (reserved K (inr a))) (univ.image extra) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,eq⟩ := mem_image.mp hv
    cases i <;> cases eq
  have ext : univ.image extra ⊆ univ.filter (fun u => contact K u (inr a)) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (inr (⟨(3 * i.val + a.val) % 3, _⟩ : Fin 3) : M ⊕ Fin 3) = inr a
    exact congrArg inr (Fin.ext (by dsimp; omega))
  have h := card_le_card left
  have g := card_le_card (union_subset right ext)
  rw [card_image_of_injective _ (reserved_inj K _)] at h
  rw [card_union_of_disjoint dis,card_image_of_injective _ (reserved_inj K _),
    card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_fin] at g
  rw [card_univ] at h
  omega

open Classical in
theorem dominance (a : Fin 3) (x : M) :
    (univ.filter (fun u => contact K u (inl x))).card ≤
      (univ.filter (fun u => contact K u (inr a))).card :=
  (Nat.le_add_right _ _).trans (strict_dominance K a x).le

end Price58.R6.Switches
