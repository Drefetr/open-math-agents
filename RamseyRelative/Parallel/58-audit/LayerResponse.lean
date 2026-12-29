import GroupBase

/-!
A local private-layer response from fixed unedited selector data.
All hypotheses on covers, assignments and link leaves refer to H.
Only the conclusion quantifies over the edited graph K and its rows.
Roots are indexed by Fin 3 outside the terminal label type U.
-/

namespace Price58

open Finset
variable {U : Type} [DecidableEq U]

/-- A spoke is true precisely on the chosen side. A present rim
forbids two true spokes and an absent rim forbids two false spokes. -/
def Inconsistent (H : Graph U) (rim : U → U → Prop) : Prop :=
  ¬ ∃ c : U → Prop, ∀ x y, rim x y →
    (H.adj x y → ¬ (c x ∧ c y)) ∧ (¬ H.adj x y → c x ∨ c y)

/-- The selected private points at one proper pattern. The first
omission only needs its ordering property at the last coordinate.
No injectivity is assumed for assignments to roots. -/
structure ProperPattern (H : Graph U) (M Y : Finset U) (k : ℕ)
    (O P : Finset ℕ) (last : ℕ) (zero one group : ℕ → Finset U)
    (marker : U ⊕ Fin 3 → U) where
  first : ℕ
  valid : first ∈ O
  omitted : first ∉ P
  last_only : first = last → ∀ i ∈ O, i ≠ last → i ∈ P
  B : Finset U
  Z : Finset U
  assign : U → U ⊕ Fin 3
  subset : B ⊆ Y
  pattern : Z ⊆ B
  size : B.card = k
  free : H.Free B
  avoids : Disjoint B (group first)
  shape : ∀ x ∈ B, x ∈ Z ∨ ∃ i ∈ O,
    (i ∈ P ∧ (x ∈ group i ∨ x ∈ one i)) ∨ (i ∉ P ∧ x ∈ zero i)
  sees_one : ∀ z ∈ Z, ∀ i ∈ O, i ∉ P → ∀ y ∈ one i, H.adj z y
  sees_group : ∀ z ∈ Z, ∀ y ∈ group first, y ≠ marker (assign z) → H.adj z y
  distinct : ∀ z ∈ Z, ∀ w ∈ Z, marker (assign z) = marker (assign w) → assign z = assign w
  nonroot : ∀ z ∈ Z, ∀ v, assign z = .inl v → v ∈ M ∧ H.adj z v
  once : ∀ z ∈ Z, ∀ w ∈ Z, ∀ v, assign z = .inl v → assign w = .inl v → z = w
  core_edges : ∀ u ∈ B, ∀ v ∈ M, H.adj u v →
    u = marker (.inl v) ∨ (u ∈ Z ∧ assign u = .inl v)

/-- One layer with fixed proper-pattern covers and one fixed leaf
choice per cone triangle at a missing link edge. -/
structure Selector (H : Graph U) (M Y : Finset U) (link : U → U → Prop) (k : ℕ) where
  separate : Disjoint M Y
  O : Finset ℕ
  last : ℕ
  zero : ℕ → Finset U
  one : ℕ → Finset U
  group : ℕ → Finset U
  marker : U ⊕ Fin 3 → U
  grouped : ∀ i ∈ O, ∀ a, marker (.inr a) ∈ group i → i = last
  private_points : ∀ i ∈ O, zero i ∪ (group i ∪ one i) ⊆ Y
  switches : ∀ i ∈ O, ∀ x ∈ zero i, ∀ y ∈ group i ∪ one i, H.adj x y
  proper : ∀ P : Finset ℕ, P ⊂ O →
    ProperPattern H M Y k O P last zero one group marker
  rim : Fin 3 → U → U → Prop
  links : ∀ a x y, rim a x y → link x y ∧ x ∈ M ∧ y ∈ M
  inconsistent : ∀ a, Inconsistent H (rim a)
  leaf : ∀ a x y, rim a x y → ¬ H.adj x y →
    ∃ B : Finset U, B ⊆ Y ∧ (B ∪ {x,y}).card = k ∧ H.Free B ∧
      (∀ u ∈ B, ¬ H.adj u x ∧ ¬ H.adj u y) ∧ marker (.inr a) ∉ B ∧
      ∀ u ∈ B, ∃ i ∈ O, u ∈ group i ∪ one i

namespace Selector

variable {H K : Graph U} {M Y : Finset U} {link : U → U → Prop} {k : ℕ}
    (S : Selector H M Y link k) {R : Finset U}

theorem missed (preserve : ∀ x y, link x y → (H.adj x y ↔ K.adj x y))
    (row : K.Free R) (a : Fin 3) :
    ∃ x y, S.rim a x y ∧ ¬ H.adj x y ∧ x ∉ R ∧ y ∉ R := by
  by_contra all
  apply S.inconsistent a
  refine ⟨fun x => x ∈ R, ?_⟩
  intro x y rim
  constructor
  · intro e both
    exact row x both.1 y both.2 ((preserve x y (S.links a x y rim).1).mp e)
  · intro opposite
    by_contra neither
    exact all ⟨x,y,rim,opposite,fun p => neither (.inl p),fun q => neither (.inr q)⟩

/-- Full pattern, including its use after a conflict at a root marker. -/
theorem full (intact : ∀ x ∈ Y, ∀ y ∈ M ∪ Y, H.adj x y ↔ K.adj x y)
    (preserve : ∀ x y, link x y → (H.adj x y ↔ K.adj x y))
    (row : K.Free R) (a : Fin 3)
    (safe : ∀ i ∈ S.O, ∀ u ∈ S.group i ∪ S.one i, u ∈ R → u = S.marker (.inr a)) :
    ∃ B ⊆ M ∪ Y, B.card = k ∧ K.Free B ∧ Disjoint R B := by
  obtain ⟨x,y,rim,opp,mx,my⟩ := S.missed preserve row a
  obtain ⟨le,hx,hy⟩ := S.links a x y rim
  obtain ⟨B,sub,sz,free,cross,out,shape⟩ := S.leaf a x y rim opp
  have spine : ({x,y} : Finset U) ⊆ M := insert_subset hx (singleton_subset_iff.mpr hy)
  have no : ¬ K.adj x y := fun e => opp ((preserve _ _ le).mpr e)
  have two : K.Free {x,y} := by
    intro u hu v hv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact K.loop _
    · exact no
    · exact fun e => no (K.symm e)
    · exact K.loop _
  have fb : K.Free B := by
    intro u hu v hv e
    exact free u hu v hv ((intact u (sub hu) v (mem_union_right _ (sub hv))).mpr e)
  refine ⟨B ∪ {x,y},union_subset (sub.trans subset_union_right)
    (spine.trans subset_union_left),sz,fb.union two ?_,disjoint_left.mpr ?_⟩
  · intro u hu v hv e
    have old := (intact u (sub hu) v (mem_union_left _ (spine hv))).mpr e
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact (cross u hu).1 old
    · exact (cross u hu).2 old
  · intro u hr hit
    rcases mem_union.mp hit with h|h
    · obtain ⟨i,hi,mem⟩ := shape u h
      exact out ((safe i hi u mem hr) ▸ h)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact mx hr
      · exact my hr

include S in
/-- Pick bit one exactly when both the one shore and group are missed.
When this fails, the complete incidences to shore zero force a miss there.
A conflict in the pattern set forces the first omitted group to have
a unique row point, namely the individual marker of the assignment. -/
theorem respond (intact : ∀ x ∈ Y, ∀ y ∈ M ∪ Y, H.adj x y ↔ K.adj x y)
    (preserve : ∀ x y, link x y → (H.adj x y ↔ K.adj x y))
    (row : K.Free R) :
    ∃ B ⊆ M ∪ Y, B.card = k ∧ K.Free B ∧ Disjoint R B := by
  classical
  let P := S.O.filter fun i => Disjoint R (S.group i ∪ S.one i)
  have chosen (i : ℕ) (hi : i ∈ P) : Disjoint R (S.group i ∪ S.one i) :=
    (mem_filter.mp hi).2
  have skipped (i : ℕ) (hi : i ∈ S.O) (no : i ∉ P) :
      ∃ u ∈ R, u ∈ S.group i ∪ S.one i := by
    by_contra nohit
    exact no (mem_filter.mpr ⟨hi,disjoint_left.mpr fun u hu hh => nohit ⟨u,hu,hh⟩⟩)
  have fresh (i : ℕ) (hi : i ∈ S.O) (no : i ∉ P) : Disjoint R (S.zero i) := by
    obtain ⟨u,hu,hit⟩ := skipped i hi no
    refine disjoint_left.mpr ?_
    intro x hx h0
    have xp := S.private_points i hi (mem_union_left _ h0)
    have up := S.private_points i hi (mem_union_right _ hit)
    exact row x hx u hu
      ((intact x xp u (mem_union_right _ up)).mp (S.switches i hi x h0 u hit))
  by_cases all : S.O ⊆ P
  · exact S.full intact preserve row 0 (fun i hi u hu hr =>
      False.elim (disjoint_left.mp (chosen i (all hi)) hr hu))
  let Q := S.proper P ⟨filter_subset _ _,all⟩
  have fb : K.Free Q.B := by
    intro u hu v hv e
    exact Q.free u hu v hv ((intact u (Q.subset hu) v
      (mem_union_right _ (Q.subset hv))).mpr e)
  have conflict (x : U) (hx : x ∈ Q.B) (hr : x ∈ R) : x ∈ Q.Z := by
    rcases Q.shape x hx with h|⟨i,hi,⟨p,g⟩|⟨np,f⟩⟩
    · exact h
    · exact False.elim (disjoint_left.mp (chosen i p) hr (mem_union.mpr g))
    · exact False.elim (disjoint_left.mp (fresh i hi np) hr f)
  by_cases apart : Disjoint R Q.B
  · exact ⟨Q.B,Q.subset.trans subset_union_right,Q.size,fb,apart⟩
  obtain ⟨z,hz,hit⟩ : ∃ z ∈ R, z ∈ Q.B := by
    by_contra none
    exact apart (disjoint_left.mpr fun u hu hh => none ⟨u,hu,hh⟩)
  have zpat := conflict z hit hz
  have forced (w : U) (hw : w ∈ Q.Z) (wr : w ∈ R)
      (y : U) (hy : y ∈ S.group Q.first ∪ S.one Q.first) (yr : y ∈ R) :
      y ∈ S.group Q.first ∧ y = S.marker (Q.assign w) := by
    have yp := S.private_points Q.first Q.valid (mem_union_right _ hy)
    have no : ¬ H.adj w y := fun e => row w wr y yr
      ((intact w (Q.subset (Q.pattern hw)) y (mem_union_right _ yp)).mp e)
    rcases mem_union.mp hy with g|o
    · refine ⟨g,?_⟩
      by_contra ne
      exact no (Q.sees_group w hw y g ne)
    · exact False.elim (no (Q.sees_one w hw Q.first Q.valid Q.omitted y o))
  obtain ⟨y,yr,hy⟩ := skipped Q.first Q.valid Q.omitted
  obtain ⟨gy,eq⟩ := forced z zpat hz y hy yr
  have placed : S.marker (Q.assign z) ∈ S.group Q.first := eq ▸ gy
  cases az : Q.assign z with
  | inr a =>
    -- There may be many conflicting points assigned to this root.
    -- Replace the entire pattern by the full choice at the same root.
    have last := S.grouped Q.first Q.valid a (az ▸ placed)
    apply S.full intact preserve row a
    intro i hi u hu hr
    by_cases il : i = S.last
    · have hit' : u ∈ S.group Q.first ∪ S.one Q.first :=
        (il.trans last.symm) ▸ hu
      rw [(forced z zpat hz u hit' hr).2,az]
    · exact False.elim (disjoint_left.mp (chosen i (Q.last_only last i hi il)) hr hu)
  | inl v =>
    -- Only nonroots permit a single-point exchange. Other conflicts
    -- would have the same individual marker, hence the same assignment.
    obtain ⟨vm,vz⟩ := Q.nonroot z zpat v az
    have vr : v ∉ R := fun hr => row z hz v hr
      ((intact z (Q.subset hit) v (mem_union_left _ vm)).mp vz)
    have vb : v ∉ Q.B := fun hv => disjoint_left.mp S.separate vm (Q.subset hv)
    have outside : S.marker (.inl v) ∈ S.group Q.first := az ▸ placed
    have unique (w : U) (hw : w ∈ Q.B) (wr : w ∈ R) : z = w := by
      have pat := conflict w hw wr
      have same := Q.distinct z zpat w pat (eq.symm.trans (forced w pat wr y hy yr).2)
      exact Q.once z zpat w pat v az (same.symm.trans az)
    have joined : K.Free (insert v (Q.B.erase z)) := by
      have cross (w : U) (hw : w ∈ Q.B.erase z) : ¬ K.adj w v := by
        obtain ⟨ne,wb⟩ := mem_erase.mp hw
        intro e
        have old := (intact w (Q.subset wb) v (mem_union_left _ vm)).mpr e
        rcases Q.core_edges w wb v vm old with marker | ⟨pat,assign⟩
        · exact disjoint_left.mp Q.avoids wb (marker.symm ▸ outside)
        · exact ne (Q.once w pat z zpat v assign az)
      intro u hu w hw
      rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hw with rfl|b
      · exact K.loop _
      · exact fun e => cross w b (K.symm e)
      · exact cross u a
      · exact fb u (mem_of_mem_erase a) w (mem_of_mem_erase b)
    refine ⟨insert v (Q.B.erase z),insert_subset (mem_union_left _ vm)
      ((erase_subset _ _).trans (Q.subset.trans subset_union_right)),?_,joined,disjoint_left.mpr ?_⟩
    · have := card_pos.mpr ⟨_,hit⟩
      rw [card_insert_of_notMem (fun h => vb (mem_of_mem_erase h)),card_erase_of_mem hit]
      have := Q.size
      omega
    · intro w hw mem
      rcases mem_insert.mp mem with rfl|b
      · exact vr hw
      · exact (mem_erase.mp b).1 (unique w (mem_of_mem_erase b) hw).symm

end Selector

/-- Supply the response field directly from an independently specified
selector on each private layer. The proof does not use triangle-freeness
of K or require the row to lie entirely in the layer and core. -/
theorem layer_response {V : Type} (S : Finset V) (H : Graph U) (M : Finset U)
    (layer : V → Finset U) (link : U → U → Prop) (k : ℕ)
    (spec : ∀ i ∈ S, Selector H M (layer i) link k) :
    ∀ i ∈ S, ∀ K : Graph U, K.TriangleFree →
      (∀ x ∈ layer i, ∀ y ∈ M ∪ layer i, H.adj x y ↔ K.adj x y) →
      (∀ x y, link x y → (H.adj x y ↔ K.adj x y)) →
      ∀ R : Finset U, R ⊆ M ∪ layer i → K.Free R →
        ∃ B : Finset U, B ⊆ M ∪ layer i ∧ B.card = k ∧ K.Free B ∧ Disjoint R B :=
  fun i hi _ _ intact preserve _ _ row => (spec i hi).respond intact preserve row

end Price58

namespace Price58

/-- A five-cycle with the two edges at its hub carrying the same
side status, and the three intervening edges alternating. -/
def AlternatingFive {U : Type} (H : Graph U) (rim : U → U → Prop)
    (a : U) (side : Prop) : Prop :=
  ∃ b c d e, rim a b ∧ rim b c ∧ rim c d ∧ rim d e ∧ rim e a ∧
    (H.adj a b ↔ side) ∧ (H.adj b c ↔ ¬ side) ∧
    (H.adj c d ↔ side) ∧ (H.adj d e ↔ ¬ side) ∧ (H.adj e a ↔ side)

/-- This supplies the inconsistency field for either orientation
of the two prescribed pentagons. -/
theorem alternating_inconsistent {U : Type} (H : Graph U) (rim : U → U → Prop)
    (a : U) (p : AlternatingFive H rim a True) (q : AlternatingFive H rim a False) :
    Inconsistent H rim := by
  rintro ⟨s,valid⟩
  by_cases hub : s a
  · obtain ⟨b,c,d,e,ab,bc,cd,de,ea,h1,h2,h3,h4,h5⟩ := p
    have nb : ¬ s b := fun sb => (valid _ _ ab).1 (h1.mpr trivial) ⟨hub,sb⟩
    have sc := ((valid _ _ bc).2 (fun hb => h2.mp hb trivial)).resolve_left nb
    have nd : ¬ s d := fun sd => (valid _ _ cd).1 (h3.mpr trivial) ⟨sc,sd⟩
    have se := ((valid _ _ de).2 (fun he => h4.mp he trivial)).resolve_left nd
    exact (valid _ _ ea).1 (h5.mpr trivial) ⟨se,hub⟩
  · obtain ⟨b,c,d,e,ab,bc,cd,de,ea,h1,h2,h3,h4,h5⟩ := q
    have sb := ((valid _ _ ab).2 h1.mp).resolve_left hub
    have nc : ¬ s c := fun sc => (valid _ _ bc).1 (h2.mpr id) ⟨sb,sc⟩
    have sd := ((valid _ _ cd).2 h3.mp).resolve_left nc
    have ne : ¬ s e := fun se => (valid _ _ de).1 (h4.mpr id) ⟨sd,se⟩
    exact hub (((valid _ _ ea).2 h5.mp).resolve_left ne)

end Price58
