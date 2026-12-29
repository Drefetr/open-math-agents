import HostPrice

/-!
# A private selector on a comb

The private graph and the core contact map are separate, so that a larger
construction can use the local cap with just the exclusions it preserves.
There are n+1 leaves and n pairs, including n = 0.
-/

namespace Price58.R6
open Finset Sum

namespace Leaves

variable {X : Type} {n : ℕ}

/-- Markers, leaves, left ends and right ends, in that order. -/
abbrev Point (X : Type) (n : ℕ) := X ⊕ (Fin (n+1) ⊕ (Fin n ⊕ Fin n))

def marker (X : Type) (n : ℕ) : X ↪ Point X n := .inl

def leaf (X : Type) {n : ℕ} (j : Fin (n+1)) : Point X n := inr (inl j)

/-- At fork i the left end sees leaf i, the right end sees all later leaves. -/
def edge (A : Fin (n+1) → Finset X) : Point X n → Point X n → Prop
  | inl x, inr (inl j) | inr (inl j), inl x => x ∈ A j
  | inr (inl j), inr (inr (inl i)) | inr (inr (inl i)), inr (inl j) => i.castSucc = j
  | inr (inl j), inr (inr (inr i)) | inr (inr (inr i)), inr (inl j) => i.val < j.val
  | inr (inr (inl i)), inr (inr (inr k)) | inr (inr (inr k)), inr (inr (inl i)) => i = k
  | _, _ => False

def graph (A : Fin (n+1) → Finset X) : Graph (Point X n) where
  adj := edge A
  symm := by
    rintro (x|j|i|k) (y|l|m|p) h <;> exact h
  loop := by rintro (x|j|i|k) h <;> exact h

theorem triangleFree (A : Fin (n+1) → Finset X) : (graph A).TriangleFree := by
  rintro (x|j|i|k) (y|l|m|p) (z|d|r|s) h g f <;>
    simp only [graph, edge] at h g f <;> subst_vars <;>
    first | exact (Nat.lt_irrefl _) h | exact (Nat.lt_irrefl _) g | exact (Nat.lt_irrefl _) f

theorem marker_free (A : Fin (n+1) → Finset X) (x y : X) :
    ¬ (graph A).adj (marker X n x) (marker X n y) := id

/-- The selector induced on four specified sets of labels. -/
def pack (B : Finset X) (J : Finset (Fin (n+1))) (L R : Finset (Fin n)) : Finset (Point X n) :=
  B.disjSum (J.disjSum (L.disjSum R))

theorem pack_free (A : Fin (n+1) → Finset X) (B : Finset X) (J : Finset (Fin (n+1)))
    (L R : Finset (Fin n))
    (excl : ∀ j ∈ J, ∀ x ∈ B, x ∉ A j)
    (apart : Disjoint L R)
    (left : ∀ i ∈ L, i.castSucc ∉ J)
    (right : ∀ i ∈ R, ∀ j ∈ J, ¬ i.val < j.val) :
    (graph A).Free (pack B J L R) := by
  rintro (x|j|i|k) hx (y|l|m|p) hy e <;>
    simp only [pack, inl_mem_disjSum, inr_mem_disjSum, graph, edge] at hx hy e
  · exact excl l hy x hx e
  · exact excl j hx y hy e
  · exact left m hy (e.symm ▸ hx)
  · exact right p hy j hx e
  · exact left i hx (e.symm ▸ hy)
  · exact disjoint_left.mp apart hx (e.symm ▸ hy)
  · exact right k hx l hy e
  · exact disjoint_left.mp apart hy (e.symm ▸ hx)

variable [Fintype X]

def full (X : Type) [Fintype X] (n : ℕ) : Finset (Point X n) :=
  pack (n := n) univ ∅ univ ∅

theorem full_spec (A : Fin (n+1) → Finset X) :
    (graph A).Free (full X n) ∧ (full X n).card = Fintype.card X + n ∧
    ∀ x, marker X n x ∈ full X n := by
  refine ⟨pack_free A _ _ _ _ (by simp) (by simp) (by simp) (by simp), ?_, ?_⟩
  · simp [full, pack]
  · simp [full, pack, marker]

variable [DecidableEq X]

/-- Choose the right end at the fork of j (if it exists), left elsewhere. -/
def witness (A : Fin (n+1) → Finset X) (j : Fin (n+1)) : Finset (Point X n) :=
  let R := univ.filter fun i : Fin n => i.castSucc = j
  pack (univ \ A j) {j} (univ \ R) R

theorem witness_spec (A : Fin (n+1) → Finset X) (j : Fin (n+1)) (size : (A j).card = 3) :
    (graph A).Free (witness A j) ∧ (witness A j).card + 2 = Fintype.card X + n ∧
    leaf X j ∈ witness A j ∧ ∀ x, marker X n x ∈ witness A j ↔ x ∉ A j := by
  let R := univ.filter fun i : Fin n => i.castSucc = j
  refine ⟨pack_free A _ _ _ _ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · simp
  · exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  · intro i hi h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,mem_singleton.mp h⟩)
  · intro i hi l hl
    rw [mem_singleton.mp hl, ← (mem_filter.mp hi).2]
    exact Nat.lt_irrefl _
  · have h := card_le_univ (A j)
    have r := card_le_univ R
    change (pack (univ \ A j) {j} (univ \ R) R).card + 2 = _
    rw [pack, card_disjSum, card_disjSum, card_disjSum, card_singleton,
      card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, card_univ, Fintype.card_fin]
    rw [Fintype.card_fin] at r
    omega
  · simp [leaf, witness, pack]
  · simp [marker, witness, pack]

/-- Every selected leaf except the greatest occupies an index at which
neither end of the internal pair can be selected. -/
theorem comb_count {n : ℕ} (J : Finset (Fin (n+1))) (L R : Finset (Fin n))
    (apart : Disjoint L R) (left : ∀ i ∈ L, i.castSucc ∉ J)
    (right : ∀ i ∈ R, ∀ j ∈ J, ¬ i.val < j.val) :
    J.card + (L.card + R.card) ≤ n + (if J.Nonempty then 1 else 0) := by
  rw [← card_union_of_disjoint apart]
  by_cases h : J.Nonempty
  · rw [if_pos h]
    have dis : Disjoint (J.erase (J.max' h)) ((L ∪ R).image Fin.castSucc) := by
      refine disjoint_left.mpr ?_
      intro j hj hit
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hit
      rcases mem_union.mp hi with hl | hr
      · exact left i hl (mem_of_mem_erase hj)
      · exact right i hr _ (J.max'_mem h) (J.lt_max'_of_mem_erase_max' h hj)
    have out : Fin.last n ∉ J.erase (J.max' h) ∪ (L ∪ R).image Fin.castSucc := by
      intro hit
      rcases mem_union.mp hit with hj | hi
      · exact (Fin.le_last _).not_gt (J.lt_max'_of_mem_erase_max' h hj)
      · obtain ⟨i, _, eq⟩ := mem_image.mp hi
        exact (Fin.castSucc_lt_last i).ne eq
    have inj : Function.Injective (Fin.castSucc : Fin n → Fin (n+1)) :=
      fun _ _ e => Fin.castSucc_inj.mp e
    have bound := card_lt_univ_of_notMem out
    rw [Fintype.card_fin, card_union_of_disjoint dis, card_erase_of_mem (J.max'_mem h),
      card_image_of_injective _ inj] at bound
    omega
  · rw [if_neg h, not_nonempty_iff_eq_empty.mp h, card_empty, zero_add, add_zero]
    simpa only [Fintype.card_fin] using (L ∪ R).card_le_univ

/-- Only three local exclusions are used. No restrictions on other core pairs
or any exterior neighbours enter the count. -/
theorem local_cap (A : Fin (n+1) → Finset X) (S : Finset X) (P : Finset (Point X n))
    (tri : ∀ j, ¬ A j ⊆ S)
    (free : (graph A).Free P)
    (cross : ∀ x ∈ S, marker X n x ∉ P) :
    S.card + P.card ≤ Fintype.card X + n := by
  let B := P.toLeft
  let J := P.toRight.toLeft
  let L := P.toRight.toRight.toLeft
  let R := P.toRight.toRight.toRight
  have b (x : X) (h : x ∈ B) : inl x ∈ P := mem_toLeft.mp h
  have j (i : Fin (n+1)) (h : i ∈ J) : inr (inl i) ∈ P :=
    mem_toRight.mp (mem_toLeft.mp h)
  have l (i : Fin n) (h : i ∈ L) : inr (inr (inl i)) ∈ P :=
    mem_toRight.mp (mem_toRight.mp (mem_toLeft.mp h))
  have r (i : Fin n) (h : i ∈ R) : inr (inr (inr i)) ∈ P :=
    mem_toRight.mp (mem_toRight.mp (mem_toRight.mp h))
  have comb := comb_count J L R
    (disjoint_left.mpr fun i hi hi' => free _ (l i hi) _ (r i hi') (show i = i from rfl))
    (fun i hi h => free _ (l i hi) _ (j _ h) (show i.castSucc = i.castSucc from rfl))
    (fun i hi k hk => free _ (r i hi) _ (j k hk))
  have split : B.card + (J.card + (L.card + R.card)) = P.card := by
    dsimp only [B,J,L,R]
    rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight,
      card_toLeft_add_card_toRight]
  have dis : Disjoint S B := disjoint_left.mpr fun x hx h => cross x hx (b x h)
  have eq := card_union_of_disjoint dis
  by_cases hit : J.Nonempty
  · rw [if_pos hit] at comb
    obtain ⟨i,hi⟩ := hit
    obtain ⟨x,hx,miss⟩ := not_subset.mp (tri i)
    have out : x ∉ S ∪ B := by
      intro h
      exact free _ (b x ((mem_union.mp h).resolve_left miss)) _ (j i hi) hx
    have := card_lt_univ_of_notMem out
    omega
  · rw [if_neg hit] at comb
    have := card_le_univ (S ∪ B)
    omega

/-! Group the three root markers at a new greatest coordinate. Other
coordinates come from a numbering of the full private type. Taking its
modified image for O discards the three unused numbers. -/
namespace Coord

variable {Y : Type} [Fintype Y] (f : Fin 3 ↪ Y)

def last (Y : Type) [Fintype Y] : ℕ := Fintype.card Y

noncomputable def coord (u : Y) : ℕ := by
  classical
  exact if u ∈ univ.map f then last Y else (Fintype.equivFin Y u).val

noncomputable def O := univ.image (coord f)

noncomputable def part (i : ℕ) := univ.filter fun u => coord f u = i

theorem mem (u : Y) (i : ℕ) : u ∈ part f i ↔ coord f u = i :=
  ⟨fun h => (mem_filter.mp h).2, fun e => mem_filter.mpr ⟨mem_univ _, e⟩⟩

theorem valid (u : Y) : coord f u ∈ O f := mem_image_of_mem _ (mem_univ u)

theorem nonempty {i : ℕ} : (part f i).Nonempty ↔ i ∈ O f := by
  constructor
  · rintro ⟨u,hu⟩
    exact mem_image.mpr ⟨u,mem_univ _,(mem f u i).mp hu⟩
  · intro hi
    obtain ⟨u,_,hu⟩ := mem_image.mp hi
    exact ⟨u,(mem f u i).mpr hu⟩

theorem outside {i : ℕ} (hi : i ∉ O f) : part f i = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun u hu => hi ((nonempty f).mp ⟨u,hu⟩)

theorem apart {i j : ℕ} (ne : i ≠ j) : Disjoint (part f i) (part f j) :=
  disjoint_left.mpr fun u hi hj => ne (((mem f u i).mp hi).symm.trans ((mem f u j).mp hj))

theorem covers (u : Y) : ∃ i ∈ O f, u ∈ part f i :=
  ⟨_,valid f u,(mem f u _).mpr rfl⟩

theorem cover [DecidableEq Y] : (O f).biUnion (part f) = univ :=
  eq_univ_of_forall fun u => mem_biUnion.mpr (covers f u)

theorem final_part : part f (last Y) = univ.map f := by
  ext u
  rw [mem, coord]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (Nat.ne_of_lt (Fintype.equivFin Y u).isLt) ‹_›

theorem root (a : Fin 3) : coord f (f a) = last Y :=
  (mem f _ _).mp (by rw [final_part]; exact mem_map_of_mem f (mem_univ _))

theorem last_mem : last Y ∈ O f := (root f 0) ▸ valid f (f 0)

theorem greatest (i : ℕ) (hi : i ∈ O f) : i ≤ last Y := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  rw [coord]
  split
  · exact le_rfl
  · exact (Fintype.equivFin Y u).isLt.le

theorem two (w : Y) (hw : ∀ a, w ≠ f a) : 2 ≤ (O f).card := by
  refine one_lt_card.mpr ⟨coord f w,valid f w,last Y,last_mem f,?_⟩
  intro eq
  have h := (mem f w _).mpr eq
  rw [final_part] at h
  obtain ⟨a,_,ha⟩ := mem_map.mp h
  exact hw a ha.symm

private theorem unique {i : ℕ} (ne : i ≠ last Y) (u : Y) (hu : u ∈ part f i) :
    (Fintype.equivFin Y u).val = i := by
  have e := (mem f u i).mp hu
  rw [coord] at e
  split at e
  · exact False.elim (ne e.symm)
  · exact e

theorem singleton (i : ℕ) (hi : i ∈ O f) (ne : i ≠ last Y) : ∃ u, part f i = {u} := by
  obtain ⟨u,hu⟩ := (nonempty f).mpr hi
  refine ⟨u,eq_singleton_iff_unique_mem.mpr ⟨hu,?_⟩⟩
  intro v hv
  exact (Fintype.equivFin Y).injective (Fin.ext ((unique f ne v hv).trans (unique f ne u hu).symm))

theorem free (H : Graph Y) (roots : ∀ a b, ¬ H.adj (f a) (f b)) (i : ℕ) :
    H.Free (part f i) := by
  intro u hu v hv
  by_cases eq : i = last Y
  · rw [eq,final_part] at hu hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := mem_map.mp hv
    exact roots a b
  have uv := (Fintype.equivFin Y).injective (Fin.ext ((unique f eq u hu).trans
    (unique f eq v hv).symm))
  exact uv ▸ H.loop _

end Coord
end Leaves

namespace Leaves

variable {X T : Type} (Q : Graph X) (H : Graph T) (p : X ↪ T)

/-- The only edges between the summands are the marker contacts. -/
def joinedEdge : X ⊕ T → X ⊕ T → Prop
  | inl x, inl y => Q.adj x y
  | inl x, inr t | inr t, inl x => t = p x
  | inr s, inr t => H.adj s t

def join : Graph (X ⊕ T) where
  adj := joinedEdge Q H p
  symm := by
    rintro (x|s) (y|t) h
    · exact Q.symm h
    · exact h
    · exact h
    · exact H.symm h
  loop := by
    rintro (x|s)
    · exact Q.loop _
    · exact H.loop _

theorem core_marked (x y : X) :
    Walk.Marked (join Q H p) (inl x) (inl y) ↔ Walk.Marked Q x y := by
  constructor
  · rintro ⟨e,z|u,h,g⟩
    · exact ⟨e,z,h,g⟩
    · change u = p x at h
      change u = p y at g
      have eq := p.injective (h.symm.trans g)
      subst y
      exact False.elim (Q.loop _ e)
  · rintro ⟨e,z,h,g⟩
    exact ⟨e,inl z,h,g⟩

/-- Even a previously marked core edge has no new centre. -/
theorem core_centre (x y : X) (e : Q.adj x y) (w : X ⊕ T)
    (a : (join Q H p).adj w (inl x)) (b : (join Q H p).adj w (inl y)) :
    ∃ z, w = inl z ∧ Q.adj z x ∧ Q.adj z y := by
  cases w with
  | inl z => exact ⟨z,rfl,a,b⟩
  | inr t =>
    change t = p x at a
    change t = p y at b
    have eq := p.injective (a.symm.trans b)
    subst y
    exact False.elim (Q.loop _ e)

theorem bare_contact (x : X) : Walk.Bare (join Q H p) (inl x) (inr (p x)) := by
  refine ⟨show p x = p x from rfl,?_⟩
  rintro ⟨y|u,h,g⟩
  · change p x = p y at g
    have eq := p.injective g
    subst y
    exact Q.loop _ h
  · change u = p x at h
    subst u
    exact H.loop _ g

theorem bare_inside (tf : H.TriangleFree) {u v : T} (e : H.adj u v) :
    Walk.Bare (join Q H p) (inr u) (inr v) := by
  refine ⟨e,?_⟩
  rintro ⟨x|w,h,g⟩
  · change u = p x at h
    change v = p x at g
    subst u
    subst v
    exact H.loop _ e
  · exact tf (x := w) h g e

variable [DecidableEq X]

/-- Triangles are unordered. The existential presentation lets the same
witness serve all six enumerations of a three-set. -/
def IsTri (Q : Graph X) (A : Finset X) : Prop :=
  ∃ x y z, Q.adj x y ∧ Q.adj x z ∧ Q.adj y z ∧ A = {x,y,z}

theorem tri_size {A : Finset X} (h : IsTri Q A) : A.card = 3 := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := h
  have ne {a b : X} (e : Q.adj a b) : a ≠ b := fun eq => Q.loop b (eq ▸ e)
  rw [card_insert_of_notMem (by simp [ne xy,ne xz]), card_pair (ne yz)]

def Misses (Q : Graph X) (S : Finset X) : Prop := ∀ A, IsTri Q A → ¬ A ⊆ S

variable [Fintype X]

noncomputable def triangles (Q : Graph X) : Finset (Finset X) := by
  classical
  exact univ.filter (IsTri Q)

theorem mem_triangles (A : Finset X) : A ∈ triangles Q ↔ IsTri Q A := by
  classical
  simp [triangles]

/-- A list of unordered triangles without repetitions and without omissions. -/
structure Listing (Q : Graph X) (n : ℕ) where
  A : Fin (n+1) → Finset X
  injective : Function.Injective A
  exact_tri : ∀ B, IsTri Q B ↔ ∃ j, A j = B

variable {n : ℕ}

omit [Fintype X] in
theorem Listing.valid (d : Listing Q n) (j : Fin (n+1)) : IsTri Q (d.A j) :=
  (d.exact_tri _).mpr ⟨j,rfl⟩

theorem Listing.count (d : Listing Q n) : (triangles Q).card = n+1 := by
  have eq : triangles Q = univ.image d.A := by
    ext B
    simp [mem_triangles,d.exact_tri]
  rw [eq, card_image_of_injective _ d.injective, card_univ, Fintype.card_fin]

noncomputable def enumerate (h : (triangles Q).card = n+1) : Listing Q n := by
  let e := (Fintype.equivFinOfCardEq (α := ↥(triangles Q)) (by simpa using h :
    Fintype.card ↥(triangles Q) = n+1)).symm
  refine ⟨fun j => (e j).val, fun i j h => e.injective (Subtype.ext h),?_⟩
  intro B
  rw [← mem_triangles]
  constructor
  · intro hB
    exact ⟨e.symm ⟨B,hB⟩,by simp⟩
  · rintro ⟨j,rfl⟩
    exact (e j).property

end Leaves

open Leaves

variable {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]

/-- Local data for the switch construction. T consists of private points only.
In the joined graph a private point sees x in the core iff it is marker x. -/
structure LeafKit (Q : Graph (M ⊕ Fin 3)) (T : Type) [Fintype T] [DecidableEq T] where
  H : Graph T
  marker : (M ⊕ Fin 3) ↪ T
  tf : H.TriangleFree
  markers : ∀ x y, ¬ H.adj (marker x) (marker y)
  c : ℕ
  size : c = Fintype.card (M ⊕ Fin 3) + (triangles Q).card - 1
  cap : ∀ S P, Misses Q S → H.Free P → (∀ x ∈ S, marker x ∉ P) → S.card + P.card ≤ c
  full : Finset T
  full_size : full.card = c
  full_free : H.Free full
  full_mark : ∀ x, marker x ∈ full
  witness : ∀ A, IsTri Q A → ∃ B : Finset T,
    H.Free B ∧ B.card + 2 = c ∧ ∀ x, marker x ∈ B ↔ x ∉ A
  O : Finset ℕ
  last : ℕ
  part : ℕ → Finset T
  last_mem : last ∈ O
  greatest : ∀ i ∈ O, i ≤ last
  two : 2 ≤ O.card
  nonempty : ∀ i, (part i).Nonempty ↔ i ∈ O
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cover : ∀ u, ∃ i ∈ O, u ∈ part i
  final_part : ∀ u, u ∈ part last ↔ ∃ a, marker (inr a) = u
  singleton : ∀ i ∈ O, i ≠ last → ∃ u, part i = {u}
  free : ∀ i, H.Free (part i)

variable {Q : Graph (M ⊕ Fin 3)} {n : ℕ}

/-- Build directly from any supplied enumeration. Nothing else about Q
is required. -/
noncomputable def leavesOfListing (d : Listing Q n) :
    LeafKit Q (Point (M ⊕ Fin 3) n) := by
  let f : Fin 3 ↪ Point (M ⊕ Fin 3) n :=
    (Function.Embedding.inr : Fin 3 ↪ M ⊕ Fin 3).trans (marker _ n)
  refine {
    H := graph d.A
    marker := marker _ n
    tf := triangleFree d.A
    markers := marker_free d.A
    c := Fintype.card (M ⊕ Fin 3) + n
    size := by rw [Listing.count Q d]; omega
    cap := fun S P miss => local_cap d.A S P (fun j => miss _ (Listing.valid Q d j))
    full := full _ n
    full_size := (full_spec d.A).2.1
    full_free := (full_spec d.A).1
    full_mark := (full_spec d.A).2.2
    witness := ?_
    O := Coord.O f
    last := Coord.last _
    part := Coord.part f
    last_mem := Coord.last_mem f
    greatest := Coord.greatest f
    two := Coord.two f (leaf _ 0) (by intro a h; cases h)
    nonempty := fun _ => Coord.nonempty f
    apart := fun _ _ => Coord.apart f
    cover := Coord.covers f
    final_part := ?_
    singleton := Coord.singleton f
    free := Coord.free f _ (fun a b => marker_free d.A (inr a) (inr b))
  }
  · intro A hA
    obtain ⟨j,rfl⟩ := (d.exact_tri A).mp hA
    obtain ⟨free,sz,_,which⟩ := witness_spec d.A j (tri_size Q hA)
    exact ⟨_,free,sz,which⟩
  · intro u
    rw [Coord.final_part, mem_map]
    simp only [mem_univ, true_and]
    rfl

/-- The private type for the canonical enumeration. -/
noncomputable abbrev LeafType (Q : Graph (M ⊕ Fin 3)) :=
  Point (M ⊕ Fin 3) ((triangles Q).card - 1)

noncomputable def leafKit (Q : Graph (M ⊕ Fin 3)) (h : 0 < (triangles Q).card) :
    LeafKit Q (LeafType Q) :=
  leavesOfListing (enumerate Q (Nat.sub_add_cancel h).symm)

theorem hasLeafKit (Q : Graph (M ⊕ Fin 3)) (h : ∃ x y z, Q.adj x y ∧ Q.adj x z ∧ Q.adj y z) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T), Nonempty (LeafKit Q T) := by
  obtain ⟨x,y,z,xy,xz,yz⟩ := h
  have pos : 0 < (triangles Q).card :=
    card_pos.mpr ⟨_,(mem_triangles Q _).mpr ⟨x,y,z,xy,xz,yz,rfl⟩⟩
  exact ⟨LeafType Q,inferInstance,inferInstance,⟨leafKit Q pos⟩⟩

namespace LeafKit

variable (K : LeafKit Q T)

/-- The actual enlarged graph on the disjoint sum. -/
def enlarged := Leaves.join Q K.H K.marker

theorem grouped (i : ℕ) (a : Fin 3) (h : K.marker (inr a) ∈ K.part i) : i = K.last := by
  by_contra ne
  exact disjoint_left.mp (K.apart _ _ ne) h ((K.final_part _).mpr ⟨a,rfl⟩)

theorem parts : K.O.biUnion K.part = univ :=
  eq_univ_of_forall fun u => mem_biUnion.mpr (K.cover u)

theorem bare (u : T) (v : (M ⊕ Fin 3) ⊕ T) (e : K.enlarged.adj (inr u) v) :
    Walk.Bare K.enlarged (inr u) v := by
  cases v with
  | inl x =>
    change u = K.marker x at e
    subst u
    exact ⟨rfl,fun ⟨w,h,g⟩ => (bare_contact Q K.H K.marker x).2 ⟨w,g,h⟩⟩
  | inr v => exact bare_inside Q K.H K.marker K.tf e

/-- Local transfer into any larger graph. Only the indicated edges have to
survive. It is enough that the private edges and matching remain bare.
Even disjointness of the two embeddings is unnecessary for this inequality. -/
theorem embedded_cap {U : Type} (G : Graph U) (f : (M ⊕ Fin 3) ↪ U) (g : T ↪ U)
    (core : ∀ x y, Q.adj x y → G.adj (f x) (f y))
    (inside : ∀ u v, K.H.adj u v → Walk.Bare G (g u) (g v))
    (contacts : ∀ x, Walk.Bare G (f x) (g (K.marker x)))
    {s : Finset U} (safe : Walk.Safe G s)
    (S : Finset (M ⊕ Fin 3)) (P : Finset T)
    (sS : S.map f ⊆ s) (sP : P.map g ⊆ s) : S.card + P.card ≤ K.c := by
  have sc x (hx : x ∈ S) := sS (mem_map_of_mem f hx)
  have sp u (hu : u ∈ P) := sP (mem_map_of_mem g hu)
  refine K.cap S P ?_ (fun u hu v hv e => safe.1 _ (sp u hu) _ (sp v hv) (inside u v e))
    (fun x hx h => safe.1 _ (sc x hx) _ (sp _ h) (contacts x))
  rintro _ ⟨x,y,z,xy,xz,yz,rfl⟩ sub
  exact safe.2 _ (sc x (sub (by simp))) _ (sc y (sub (by simp))) _ (sc z (sub (by simp)))
    (core _ _ xy) (core _ _ yz) (G.symm (core _ _ xz))

theorem safe_cap (s : Finset ((M ⊕ Fin 3) ⊕ T)) (safe : Walk.Safe K.enlarged s) :
    s.card ≤ K.c := by
  rw [← card_toLeft_add_card_toRight]
  exact K.embedded_cap K.enlarged .inl .inr (fun _ _ e => e)
    (fun _ _ e => bare_inside Q K.H K.marker K.tf e)
    (bare_contact Q K.H K.marker) safe _ _
    (map_inl_subset_iff_subset_toLeft.mpr Subset.rfl)
    (map_inr_subset_iff_subset_toRight.mpr Subset.rfl)

theorem tight :
    ∃ s : Finset ((M ⊕ Fin 3) ⊕ T), K.enlarged.Free s ∧ Walk.Safe K.enlarged s ∧
      s.card = K.c := by
  have f : K.enlarged.Free (K.full.map .inr) := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact K.full_free x hx y hy
  exact ⟨_,f,⟨fun _ hx _ hy e => f _ hx _ hy e.1,
    fun _ hx _ hy _ _ e => False.elim (f _ hx _ hy e)⟩, by rw [card_map,K.full_size]⟩

/-- A single function of the unordered set. Reordering a triangle does not
reselect the private witness. -/
noncomputable def D (A : Finset (M ⊕ Fin 3)) : Finset T := by
  classical
  exact if h : IsTri Q A then (K.witness A h).choose else ∅

theorem D_spec {A : Finset (M ⊕ Fin 3)} (h : IsTri Q A) :
    K.H.Free (K.D A) ∧ (K.D A).card + 2 = K.c ∧
    ∀ x, K.marker x ∈ K.D A ↔ x ∉ A := by
  rw [D, dif_pos h]
  exact (K.witness A h).choose_spec

theorem triangleLeaf {A : Finset (M ⊕ Fin 3)} (h : IsTri Q A) :
    (K.D A).card = Fintype.card (M ⊕ Fin 3) + (triangles Q).card - 3 ∧
    (A.disjSum (K.D A)).card = K.c + 1 ∧
    (∀ x ∈ A, K.marker x ∉ K.D A) ∧
    ∀ u ∈ K.D A, ∀ v ∈ A.disjSum (K.D A), ¬ K.enlarged.adj (inr u) v := by
  obtain ⟨free,sz,marks⟩ := K.D_spec h
  have excluded : ∀ x ∈ A, K.marker x ∉ K.D A := fun x hx m => (marks x).mp m hx
  refine ⟨by have := K.size; omega, ?_, excluded, ?_⟩
  · rw [card_disjSum, tri_size Q h]
    omega
  · rintro u hu (x|v) hv e
    · change u = K.marker x at e
      exact excluded _ (inl_mem_disjSum.mp hv) (e ▸ hu)
    · exact free u hu v (inr_mem_disjSum.mp hv) e

/-- Private part for the full pattern on an actual rim of the same Q. -/
noncomputable def rimWitness (a : Fin 3) (x y : M) : Finset T :=
  K.D {inr a,inl x,inl y}

theorem rimLeaf (a : Fin 3) (x y : M) (r : Walk.rim Q a x y) :
    K.H.Free (K.rimWitness a x y) ∧ (K.rimWitness a x y).card + 2 = K.c ∧
    K.marker (inr a) ∉ K.rimWitness a x y ∧
    K.marker (inl x) ∉ K.rimWitness a x y ∧ K.marker (inl y) ∉ K.rimWitness a x y ∧
    ∀ u ∈ K.rimWitness a x y, ∃ i ∈ K.O, u ∈ K.part i := by
  have tri : IsTri Q {inr a,inl x,inl y} := ⟨_,_,_,r.1,r.2.1,r.2.2,rfl⟩
  obtain ⟨f,sz,mark⟩ := K.D_spec tri
  exact ⟨f,sz,fun h => (mark _).mp h (by simp),fun h => (mark _).mp h (by simp),
    fun h => (mark _).mp h (by simp),fun u _ => K.cover u⟩

section Transport

variable {U : Type} [DecidableEq U] (G : Graph U) (f : M ↪ U) (g : T ↪ U)
    (dis : ∀ u x, g u ≠ f x)
    (back : ∀ u v, G.adj (g u) (g v) → K.H.adj u v)
    (contact : ∀ u x, G.adj (g u) (f x) → u = K.marker (inl x))

omit [DecidableEq U] in
private theorem map_free {B : Finset T} (h : K.H.Free B)
    (same : ∀ u v, G.adj (g u) (g v) → K.H.adj u v) : G.Free (B.map g) := by
  intro s hs t ht e
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hs
  obtain ⟨v,hv,rfl⟩ := mem_map.mp ht
  exact h _ hu _ hv (same _ _ e)

include dis back contact in
/-- Put just x,y back on old labels. No assumption on the edge between
their images is made here. -/
theorem map_rim (a : Fin 3) (x y : M) (r : Walk.rim Q a x y) :
    let B := (K.rimWitness a x y).map g
    (B ∪ {f x,f y}).card = K.c ∧ G.Free B ∧
    (∀ u ∈ B, ¬ G.adj u (f x) ∧ ¬ G.adj u (f y)) ∧ g (K.marker (inr a)) ∉ B ∧
    ∀ u ∈ B, ∃ i ∈ K.O, u ∈ (K.part i).map g := by
  obtain ⟨free,sz,ma,mx,my,cov⟩ := K.rimLeaf a x y r
  have apart : Disjoint ((K.rimWitness a x y).map g) {f x,f y} := by
    refine disjoint_left.mpr ?_
    intro v hv h
    obtain ⟨u,_,rfl⟩ := mem_map.mp hv
    exact (mem_insert.mp h).elim (dis u x) (fun eq => dis u y (mem_singleton.mp eq))
  have ne : f x ≠ f y := fun e => Q.oldPart.loop y (f.injective e ▸ r.2.2)
  refine ⟨?_,K.map_free G g free back,?_,?_,?_⟩
  · rw [card_union_of_disjoint apart, card_map, card_pair ne]
    exact sz
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact ⟨fun e => mx (contact u x e ▸ hu),fun e => my (contact u y e ▸ hu)⟩
  · intro h
    obtain ⟨u,hu,eq⟩ := mem_map.mp h
    exact ma (g.injective eq ▸ hu)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    obtain ⟨i,hi,mem⟩ := cov u hu
    exact ⟨i,hi,mem_map_of_mem g mem⟩

include dis back contact in
/-- The old-label version for a triangle of nonroots, including every link
edge with a common centre. Only adjacencies incident to private points
are tested in the target graph. -/
theorem map_triangle (x y z : M) (xy : Q.oldPart.adj x y) (xz : Q.oldPart.adj x z)
    (yz : Q.oldPart.adj y z) :
    let B := (K.D {inl x,inl y,inl z}).map g
    (B ∪ {f x,f y,f z}).card = K.c + 1 ∧
    ∀ u ∈ B, ∀ v ∈ B ∪ {f x,f y,f z}, ¬ G.adj u v := by
  have tri : IsTri Q {inl x,inl y,inl z} := ⟨_,_,_,xy,xz,yz,rfl⟩
  obtain ⟨free,sz,marks⟩ := K.D_spec tri
  let B := (K.D {inl x,inl y,inl z}).map g
  have apart : Disjoint B {f x,f y,f z} := by
    refine disjoint_left.mpr ?_
    intro v hv h
    obtain ⟨u,_,rfl⟩ := mem_map.mp hv
    simp [dis u] at h
  have ne {a b : M} (e : Q.oldPart.adj a b) : f a ≠ f b :=
    fun eq => Q.oldPart.loop b (f.injective eq ▸ e)
  refine ⟨?_,?_⟩
  · rw [card_union_of_disjoint apart, card_map,
      card_insert_of_notMem (by simp [ne xy,ne xz]),card_pair (ne yz)]
    omega
  · intro u hu v hv e
    rcases mem_union.mp hv with h|h
    · exact K.map_free G g free back u hu v h e
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hu
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (marks _).mp (contact t x e ▸ ht) (by simp)
    · exact (marks _).mp (contact t y e ▸ ht) (by simp)
    · exact (marks _).mp (contact t z e ▸ ht) (by simp)

end Transport
end LeafKit

namespace Leaves

/-- Locate A in the enumeration by its unordered set of labels. -/
noncomputable def index (d : Listing Q n) {A : Finset (M ⊕ Fin 3)} (h : IsTri Q A) :
    Fin (n+1) := ((d.exact_tri A).mp h).choose

omit [Fintype M] in
theorem index_spec (d : Listing Q n) {A : Finset (M ⊕ Fin 3)} (h : IsTri Q A) (j : Fin (n+1)) :
    d.A j = A ↔ j = index d h := by
  have eq : d.A (index d h) = A := ((d.exact_tri A).mp h).choose_spec
  exact ⟨fun e => d.injective (e.trans eq.symm),fun e => e.symm ▸ eq⟩

/-- The specific comb choice, with its exact pair and leaf occupancies.
The abstract kit exposes just the independence, marker and size data. -/
theorem precise (d : Listing Q n) {A : Finset (M ⊕ Fin 3)} (h : IsTri Q A) :
    let j := index d h
    let B := witness d.A j
    let K := leavesOfListing d
    K.H.Free B ∧ B.card = Fintype.card (M ⊕ Fin 3) + (triangles Q).card - 3 ∧
    (∀ x, K.marker x ∈ B ↔ x ∉ A) ∧
    (∀ l, leaf _ l ∈ B ↔ l = j) ∧
    (∀ i, inr (inr (inl i)) ∈ B ↔ i.castSucc ≠ j) ∧
    (∀ i, inr (inr (inr i)) ∈ B ↔ i.castSucc = j) ∧
    ∀ x ∈ A, ∀ u ∈ B, ¬ K.enlarged.adj (inr u) (inl x) := by
  let j := index d h
  have eq : d.A j = A := (index_spec d h j).mpr rfl
  obtain ⟨free,sz,_,marks⟩ := witness_spec d.A j (tri_size Q (Listing.valid Q d j))
  rw [eq] at marks
  refine ⟨free,?_,marks,?_,?_,?_,?_⟩
  · rw [Listing.count Q d]
    change (witness d.A j).card = Fintype.card (M ⊕ Fin 3) + (n+1) - 3
    omega
  · simp [leaf,witness,pack]
  · simp [witness,pack]
  · simp [witness,pack]
  · intro x hx u hu e
    change u = marker _ n x at e
    exact (marks x).mp (e ▸ hu) hx

end Leaves

end Price58.R6
