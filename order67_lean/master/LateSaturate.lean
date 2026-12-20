import order67_lean.master.LateUpper

/-! A bare-free core embeds into an edge-maximal K₄-free graph of
the same order and ordinary triangle-free cap. This reduction applies
equally to each of the four projections in the two-bare case. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

structure Indexing (n : Nat) (D : Set67) where
  f : Fin n → V
  inj : ∀ i j, f i = f j → i = j
  ran : ∀ v, D v ↔ ∃ i, f i = v

variable {n : Nat} {G : Host} {D : Set67}

theorem indexing (d : count D = n) : Nonempty (Indexing n D) := by
  subst n
  let l := (List.finRange 67).filter (fun x => decide (D x))
  have nd : l.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange 67)
  refine ⟨⟨l.get,fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩⟩
  intro v
  change D v ↔ ∃ i : Fin l.length, l.get i = v
  rw [← List.mem_iff_get]
  simp only [l,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

def OrdinaryCap (X : Graph (Fin n)) :=
  ∀ S : Fin n → Prop, (∀ i j k, S i → S j → S k → ¬ Tri X i j k) → count S ≤ 7

def Saturated (X : Graph (Fin n)) :=
  K4Free X ∧ ∀ Y, K4Free Y → Sub X Y → Sub Y X

theorem saturate {X : Graph (Fin n)} (k : K4Free X) :
    ∃ Y, Sub X Y ∧ Saturated Y := by
  obtain ⟨Y,⟨p,h⟩,best⟩ := minimise
    (fun Y : Graph (Fin n) => pairs fun i j => ¬ Y.adj i j)
    (fun Y => Sub X Y ∧ K4Free Y) X ⟨fun _ _ e => e,k⟩
  refine ⟨Y,p,h,?_⟩
  intro Z f s i j e
  apply Classical.byContradiction
  intro no
  exact best Z ⟨p.trans s,f⟩ (pairs_lt (fun _ _ miss z => miss (s z)) no (fun g => g e))

theorem upward {X Y : Graph (Fin n)} (sub : Sub X Y) (c : OrdinaryCap X) :
    OrdinaryCap Y :=
  fun S tf => c S fun i j k a b d t => tf i j k a b d (t.mono sub)

namespace Indexing

variable (a : Indexing n D)

def graph (G : Host) : Graph (Fin n) :=
  ⟨fun i j => G.adj (a.f i) (a.f j),fun e => G.symm e,fun _ => G.loopless _⟩

theorem k4 (k : K4Free G) : K4Free (a.graph G) :=
  fun i j l m ij il im tri => k (a.f i) (a.f j) (a.f l) (a.f m) ij il im tri

def image (S : Fin n → Prop) : Set67 := fun v => ∃ i, S i ∧ a.f i = v

theorem image_count (S : Fin n → Prop) : count (a.image S) = count S := by
  unfold count
  rw [← List.length_map (f := a.f) (as := (List.finRange n).filter fun i => decide (S i))]
  apply List.Perm.length_eq
  have nd := List.Nodup.sublist
    (List.filter_sublist (p := fun i => decide (S i))) (List.nodup_finRange n)
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange 67)) (List.Pairwise.map a.f
      (fun i j ne e => ne (a.inj i j e)) nd)).mpr
  intro v
  simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq];rfl

theorem ordinary (b : BareFree G D) (c : SafeCap G D 7) : OrdinaryCap (a.graph G) := by
  intro S tf
  have sub (v) (h : a.image S v) : D v := by
    obtain ⟨i,_,rfl⟩ := h
    exact (a.ran _).mpr ⟨i,rfl⟩
  rw [← a.image_count]
  refine c _ sub ⟨?_,fun i x j y => b i j (sub i x) (sub j y)⟩
  rintro _ ⟨i,x,rfl⟩ _ ⟨j,y,rfl⟩ _ ⟨k,z,rfl⟩
  exact tf i j k x y z

theorem embed (k : K4Free G) (b : BareFree G D) (c : SafeCap G D 7) :
    ∃ X, Sub (a.graph G) X ∧ Saturated X ∧ OrdinaryCap X := by
  obtain ⟨X,s,h⟩ := saturate (a.k4 k)
  exact ⟨X,s,h,upward s (a.ordinary b c)⟩

end Indexing

structure Label (X : Graph (Fin n)) (r : Rows) where
  f : Fin n → Fin n
  inj : ∀ i j, f i = f j → i = j
  onto : ∀ j, ∃ i, f i = j
  adj : ∀ i j, X.adj (f i) (f j) → (row r i.val).testBit j.val = true

def Census (n : Nat) (M : List Rows) :=
  ∀ X : Graph (Fin n), Saturated X → OrdinaryCap X → ∃ r ∈ M, Nonempty (Label X r)

theorem labelled (M : List Rows) (h : Census n M) (k : K4Free G) (d : count D = n)
    (b : BareFree G D) (c : SafeCap G D 7) :
    ∃ r ∈ M, ∃ a : Indexing n D, ∀ i j, G.adj (a.f i) (a.f j) →
      (row r i.val).testBit j.val = true := by
  obtain ⟨a⟩ := indexing d
  obtain ⟨X,s,sat,cap⟩ := a.embed k b c
  obtain ⟨r,m,⟨z⟩⟩ := h X sat cap
  have ran (v) : D v ↔ ∃ i, a.f (z.f i) = v := by
    rw [a.ran]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := z.onto i
      exact ⟨j,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  exact ⟨r,m,⟨fun i => a.f (z.f i),fun _ _ e => z.inj _ _ (a.inj _ _ e),ran⟩,
    fun i j e => z.adj i j (s e)⟩

end Erdos151.Order67.Master.Region14
