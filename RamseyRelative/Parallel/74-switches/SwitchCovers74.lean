import SwitchBase74

/-!
The independent private sets. Each switch contributes a whole shore, even when
the selector part is empty. Only proper patterns use pattern points.
-/

namespace Price58.R6.Switches
open Finset Sum
open scoped Classical

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
  {Q : Graph (M ⊕ Fin 3)} (K : Input Q T)

private noncomputable def extras (P : Finset ℕ) : Finset (Extra K) :=
  (P.subtype (· ∈ K.O)) ×ˢ univ

private theorem extras_mem (P : Finset ℕ) (e : Extra K) :
    e ∈ extras K P ↔ e.1.val ∈ P := by
  simp only [extras, mem_product, mem_subtype, mem_univ, and_true]

private theorem extras_size (P : Finset ℕ) (sub : P ⊆ K.O) :
    (extras K P).card = b K * P.card := by
  rw [extras, card_product, card_subtype, filter_true_of_mem (fun _ h => sub h),
    card_univ, Fintype.card_fin, Nat.mul_comm]

private noncomputable def chosen (P : Finset ℕ) : Finset (Shore K) :=
  univ.filter fun s => s.1.2 = bit P s.1.1.val

private theorem chosen_mem (P : Finset ℕ) (s : Shore K) :
    s ∈ chosen K P ↔ s.1.2 = bit P s.1.1.val := by
  simp only [chosen, mem_filter, mem_univ, true_and]

private theorem chosen_size (P : Finset ℕ) :
    (chosen K P).card = K.O.card * l K := by
  have eq : (chosen K P).card = (K.O.attach ×ˢ (univ : Finset (Fin (l K)))).card := by
    apply card_bij (fun s _ => (s.1.1,s.2))
    · intro s _
      exact mem_product.mpr ⟨mem_attach _ _,mem_univ _⟩
    · rintro ⟨⟨i,d⟩,a⟩ h ⟨⟨j,d'⟩,a'⟩ h' eq
      change (i,a) = (j,a') at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have same : d = d' := ((chosen_mem K P _).mp h).trans ((chosen_mem K P _).mp h').symm
      rw [same]
    · rintro ⟨i,a⟩ _
      exact ⟨((i,bit P i.val),a),(chosen_mem K P _).mpr rfl,rfl⟩
  rw [eq, card_product, card_attach, card_univ, Fintype.card_fin]

private noncomputable def fiber (p : Pat K) : Finset (Z K) :=
  univ.filter fun z => z.1 = p

private theorem fiber_card (p : Pat K) :
    (fiber K p).card = Fintype.card (M ⊕ Fin 3) + surplus K p := by
  have eq : (univ : Finset ((M ⊕ Fin 3) ⊕ Fin (surplus K p))).card = (fiber K p).card := by
    apply card_bij (fun u _ => ⟨p,u⟩)
    · intro _ _
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    · intro u _ v _ eq
      exact eq_of_heq (Sigma.mk.inj eq).2
    · rintro ⟨q,u⟩ h
      have e : q = p := (mem_filter.mp h).2
      subst q
      exact ⟨u,mem_univ _,rfl⟩
  rw [← eq, card_univ, Fintype.card_sum, Fintype.card_fin]

/-- All private copies of the points assigned at one proper pattern. -/
noncomputable def points (p : Pat K) : Finset (Y K) :=
  disjSum ∅ (disjSum ∅ ((fiber K p).disjSum ∅))

theorem points_size (p : Pat K) :
    (points K p).card = c K - b K * p.val.card - (pick K p.val).card := by
  simp only [points,card_disjSum,card_empty,zero_add,add_zero,fiber_card]
  have h := fiber_size K p
  omega

theorem mem_points (p : Pat K) (z : Z K) :
    inr (inr (inl z)) ∈ points K p ↔ z.1 = p := by
  simp only [points, inr_mem_disjSum, inl_mem_disjSum, fiber, mem_filter, mem_univ, true_and]

theorem of_points (p : Pat K) (u : Y K) (hu : u ∈ points K p) :
    ∃ z : Z K, z.1 = p ∧ u = inr (inr (inl z)) := by
  rcases u with t|e|z|s <;>
    simp only [points, inr_mem_disjSum, inl_mem_disjSum, notMem_empty] at hu
  exact ⟨z,(mem_filter.mp hu).2,rfl⟩

private noncomputable def pack (P : Finset ℕ) (B : Finset T) (J : Finset (Z K)) :
    Finset (Y K) :=
  B.disjSum ((extras K P).disjSum (J.disjSum (chosen K P)))

private theorem pack_size (P : Finset ℕ) (sub : P ⊆ K.O) (B : Finset T) (J : Finset (Z K)) :
    (pack K P B J).card = B.card + (b K * P.card + (J.card + K.O.card * l K)) := by
  rw [pack,card_disjSum,card_disjSum,card_disjSum,extras_size K P sub,chosen_size]

/-- The proper cover takes a maximizer on precisely the available parts. -/
noncomputable def proper (p : Pat K) : Finset (Y K) :=
  pack K p.val (pick K p.val) (fiber K p)

theorem points_subset (p : Pat K) : points K p ⊆ proper K p :=
  disjSum_mono (empty_subset _) (disjSum_mono (empty_subset _)
    (disjSum_mono (Subset.refl _) (empty_subset _)))

theorem proper_size (p : Pat K) : (proper K p).card = k K := by
  rw [proper, pack_size K _ p.property.1, fiber_card, k, ← fiber_size K p]
  omega

private theorem part_in {P : Finset ℕ} {t : T} {i : ℕ}
    (sel : t ∈ P.biUnion K.part) (hi : t ∈ K.part i) : i ∈ P := by
  obtain ⟨j,hj,ht⟩ := mem_biUnion.mp sel
  have e : i = j := by
    by_contra ne
    exact disjoint_left.mp (K.apart i j ne) hi ht
  exact e.symm ▸ hj

theorem proper_avoids (p : Pat K) : Disjoint (proper K p) (group K (first K p)) := by
  refine disjoint_left.mpr ?_
  intro u hu hv
  rw [mem_group] at hv
  rcases u with t|e|z|s <;>
    simp only [proper, pack, inl_mem_disjSum, inr_mem_disjSum, extras_mem, inGroup] at hu hv
  · exact omitted K p (part_in K (pick_sub K _ hu) hv)
  · exact omitted K p (hv ▸ hu)

theorem proper_shape (p : Pat K) (x : Y K) (hx : x ∈ proper K p) :
    x ∈ points K p ∨ ∃ i ∈ K.O,
      (i ∈ p.val ∧ (x ∈ group K i ∨ x ∈ one K i)) ∨
      (i ∉ p.val ∧ x ∈ zero K i) := by
  rcases x with t|e|z|s <;>
    simp only [proper, pack, inl_mem_disjSum, inr_mem_disjSum, extras_mem, chosen_mem] at hx
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp (pick_sub K _ hx)
    exact Or.inr ⟨i,p.property.1 hi,Or.inl ⟨hi,Or.inl ((mem_group K _ _).mpr h)⟩⟩
  · exact Or.inr ⟨e.1.val,e.1.property,Or.inl ⟨hx,Or.inl ((mem_group K _ _).mpr rfl)⟩⟩
  · exact Or.inl ((mem_points K p z).mpr (mem_filter.mp hx).2)
  · refine Or.inr ⟨s.1.1.val,s.1.1.property,?_⟩
    by_cases h : s.1.1.val ∈ p.val
    · refine Or.inl ⟨h,Or.inr ((mem_one K _ _).mpr ⟨rfl,?_⟩)⟩
      simpa only [bit,h,decide_true] using hx
    · refine Or.inr ⟨h,(mem_zero K _ _).mpr ⟨rfl,?_⟩⟩
      simpa only [bit,h,decide_false] using hx

theorem proper_core (p : Pat K) (u : Y K) (hu : u ∈ proper K p) (v : M ⊕ Fin 3)
    (e : contact K u v) : u = inl (K.marker v) ∨ (u ∈ points K p ∧ assign K u = v) := by
  rcases u with t|a|z|s <;> simp only [contact] at e
  · exact Or.inl (congrArg inl e)
  · simp only [proper, pack, inl_mem_disjSum, inr_mem_disjSum] at hu
    exact Or.inr ⟨(mem_points K _ _).mpr (mem_filter.mp hu).2,e⟩

private theorem all_shape (B : Finset T) (u : Y K) (hu : u ∈ pack K K.O B ∅) :
    ∃ i ∈ K.O, u ∈ group K i ∪ one K i := by
  rcases u with t|e|z|s <;>
    simp only [pack, inl_mem_disjSum, inr_mem_disjSum, extras_mem, chosen_mem, notMem_empty] at hu
  · obtain ⟨i,hi,h⟩ := K.cover t
    exact ⟨i,hi,mem_union_left _ ((mem_group K _ _).mpr h)⟩
  · exact ⟨e.1.val,hu,mem_union_left _ ((mem_group K _ _).mpr rfl)⟩
  · have h : s.1.2 = true := hu.trans (decide_eq_true s.1.1.property)
    exact ⟨s.1.1.val,s.1.1.property,mem_union_right _ ((mem_one K _ _).mpr ⟨rfl,h⟩)⟩

private theorem all_size (B : Finset T) :
    (pack K K.O B ∅).card = B.card + (b K * K.O.card + K.O.card * l K) := by
  rw [pack_size K _ (Subset.refl _),card_empty,zero_add]

private theorem singleton_pick (i : ℕ) : pick K {i} = K.part i := by
  have h := pick_sub K {i}
  rw [singleton_biUnion] at h
  exact eq_of_subset_of_card_le h (pick_max K {i} (K.part i) (by rw [singleton_biUnion]) (K.free i))

private theorem singleton_pattern (i : ℕ) (hi : i ∈ K.O) : ({i} : Finset ℕ) ⊂ K.O := by
  refine ⟨singleton_subset_iff.mpr hi,fun rev => ?_⟩
  have le := card_le_card rev
  rw [card_singleton] at le
  exact (Nat.not_succ_le_self 1) (K.two.trans le)

private theorem empty_pattern : (∅ : Finset ℕ) ⊂ K.O :=
  ⟨empty_subset _,fun rev => notMem_empty _ (rev K.last_mem)⟩

private theorem proper_touch (p : Pat K) (x : M ⊕ Fin 3) :
    ∃ z ∈ proper K p, contact K z x :=
  ⟨inr (inr (inl ⟨p,inl x⟩)),points_subset K p ((mem_points K p _).mpr rfl),rfl⟩

private theorem pack_free (P : Finset ℕ) (B : Finset T) (J : Finset (Z K))
    (sub : B ⊆ P.biUnion K.part) (free : K.H.Free B) (only : ∀ z ∈ J, z.1.val = P) :
    (graph K).Free (pack K P B J) := by
  have out (z : Z K) (hz : z ∈ J) : first K z.1 ∉ P := (only z hz) ▸ omitted K z.1
  have off (s : Shore K) (hs : s.1.2 = bit P s.1.1.val)
      (hs' : s.1.2 = false) : s.1.1.val ∉ P := by
    intro hi
    exact Bool.false_ne_true (hs'.symm.trans (hs.trans (decide_eq_true hi)))
  rintro (t|e|z|s) hx (u|d|w|r) hy h <;>
    simp only [pack, inl_mem_disjSum, inr_mem_disjSum, extras_mem, chosen_mem, graph, edge] at hx hy h
  · exact free t hx u hy h
  · exact out w hy (part_in K (sub hx) h.1)
  · exact off r hy h.2 (part_in K (sub hx) h.1)
  · exact out w hy (h ▸ hx)
  · exact off r hy h.2 (h.1 ▸ hx)
  · exact out z hx (part_in K (sub hy) h.1)
  · exact out z hx (h ▸ hy)
  · exact h (by rw [only z hx]; exact hy)
  · exact off s hx h.2 (part_in K (sub hy) h.1)
  · exact off s hx h.2 (h.1 ▸ hy)
  · exact h (by rw [only w hy]; exact hx)
  · exact h.2 (hx.trans ((congrArg (bit P) h.1).trans hy.symm))

theorem proper_free (p : Pat K) : (graph K).Free (proper K p) :=
  pack_free K _ _ _ (pick_sub K _) (pick_free K _) fun _ hz =>
    congrArg Subtype.val (mem_filter.mp hz).2

private theorem all_free (B : Finset T) (h : K.H.Free B) :
    (graph K).Free (pack K K.O B ∅) :=
  pack_free K _ _ _ (by rw [K.parts]; exact subset_univ _) h (by simp)

/-- The full cover uses all markers, all extras and every one-shore. -/
noncomputable def full : Finset (Y K) := pack K K.O K.full ∅

theorem full_size : (full K).card = k K := by
  rw [full,all_size,K.full_size,k,c]
  omega

theorem full_free : (graph K).Free (full K) := all_free K K.full K.full_free

theorem full_touch (x : M ⊕ Fin 3) : ∃ z ∈ full K, contact K z x :=
  ⟨inl (K.marker x),inl_mem_disjSum.mpr (K.full_mark x),rfl⟩

/-- Every private point is covered. The empty pattern includes all zero-shores.
Singleton patterns include the entire original part by independence. -/
theorem covers (y : Y K) : ∃ B : Finset (Y K), y ∈ B ∧ B.card = k K ∧
    (graph K).Free B ∧ ∀ x, ∃ z ∈ B, contact K z x := by
  have choice : y ∈ full K ∨ ∃ p : Pat K, y ∈ proper K p := by
    rcases y with t|e|z|s
    · obtain ⟨i,hi,ht⟩ := K.cover t
      refine Or.inr ⟨⟨{i},singleton_pattern K i hi⟩,inl_mem_disjSum.mpr ?_⟩
      exact (singleton_pick K i).symm ▸ ht
    · exact Or.inl (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
        ((extras_mem K K.O e).mpr e.1.property)))
    · exact Or.inr ⟨z.1,points_subset K z.1 ((mem_points K _ _).mpr rfl)⟩
    · by_cases h : s.1.2 = true
      · exact Or.inl (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr
          ((chosen_mem K K.O s).mpr (h.trans (decide_eq_true s.1.1.property).symm)))))
      · refine Or.inr ⟨⟨∅,empty_pattern K⟩,inr_mem_disjSum.mpr (inr_mem_disjSum.mpr
          (inr_mem_disjSum.mpr ((chosen_mem K ∅ s).mpr ?_)))⟩
        exact (Bool.eq_false_iff.mpr h).trans (decide_eq_false (notMem_empty _)).symm
  rcases choice with member | ⟨p,member⟩
  · exact ⟨full K,member,full_size K,full_free K,full_touch K⟩
  · exact ⟨proper K p,member,proper_size K p,proper_free K p,proper_touch K p⟩

/-- Replace the original part of the full cover by a triangle witness. -/
theorem full_witness (A : Finset (M ⊕ Fin 3)) (hA : Leaves.IsTri Q A) :
    ∃ B : Finset (Y K), B.card + 2 = k K ∧ (graph K).Free B ∧
      (∀ x ∈ A, ∀ z ∈ B, ¬ contact K z x) ∧
      ∀ z ∈ B, ∃ i ∈ K.O, z ∈ group K i ∪ one K i := by
  obtain ⟨B,free,size,markers⟩ := K.witness A hA
  refine ⟨pack K K.O B ∅,?_,all_free K B free,?_,all_shape K B⟩
  · rw [all_size,k,c]
    omega
  · rintro x hx (t|e|z|s) hz touch <;>
      simp only [pack, inl_mem_disjSum, inr_mem_disjSum, notMem_empty, contact] at hz touch
    exact (markers x).mp (touch ▸ hz) hx

end Price58.R6.Switches
