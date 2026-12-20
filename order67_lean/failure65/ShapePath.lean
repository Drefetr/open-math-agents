import order67_lean.failure65.Shapes
import order67_lean.failure65.Leaf

/-! Classifying the four-edge prescription by finding two nonleaves
with a common neighbour. All degrees and edges are internal to X. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

variable {K : Host} {X : Set67} {a b c d e : V}

private theorem second (xy : (cut K X).adj a b) (na : ¬ Leaf K X a) :
    ∃ z, (cut K X).adj a z ∧ z ≠ b := by
  apply Classical.byContradiction
  intro none
  exact na ⟨xy.2.1,b,xy.2.2,xy.1,fun z xz az =>
    Classical.byContradiction (fun ne => none ⟨z,⟨az,xy.2.1,xz⟩,ne⟩)⟩

private theorem leaf_degree (ha : Leaf K X a) : degree (cut K X) a ≤ 1 := by
  obtain ⟨_,y,_,_,unique⟩ := ha
  have h := count_mono (S := (cut K X).adj a) (T := fun t => t = y)
    (fun t e => unique t e.2.2 e.1)
  rw [count_singleton] at h
  exact h

/-- Otherwise every nonleaf has at most one nonleaf neighbour. Every
supported nonleaf then has at least one leaf neighbour, so its degree
is at most twice the number of its leaf neighbours. -/
private theorem middle_three (four : edges (cut K X) = 4) (leaves : count (Leaf K X) ≤ 2) :
    ∃ b c d, (cut K X).adj b c ∧ (cut K X).adj c d ∧ b ≠ d ∧
      ¬ Leaf K X b ∧ ¬ Leaf K X d := by
  apply Classical.byContradiction
  intro none
  let G := cut K X
  let L := Leaf K X
  have point (v) (nv : ¬ L v) : degree G v ≤ 2 * into G L v := by
    by_cases meet : ∃ w, G.adj v w ∧ ¬ L w
    · obtain ⟨w,vw,nw⟩ := meet
      have unique (t) (vt : G.adj v t) (nt : ¬ L t) : t = w :=
        Classical.byContradiction fun ne => none ⟨t,v,w,G.symm vt,vw,ne,nt,nw⟩
      obtain ⟨z,vz,ne⟩ := second vw nv
      have lz : L z := Classical.byContradiction fun nz => ne (unique z vz nz)
      have pos : count (fun t => t = z) ≤ into G L v :=
        count_mono fun t eq => ⟨eq.symm ▸ lz,eq.symm ▸ vz⟩
      have cover : degree G v ≤ into G L v + count (fun t => t = w) := by
        apply count_cover_le
        intro t vt
        by_cases lt : L t
        · exact .inl ⟨lt,vt⟩
        · exact .inr (unique t vt lt)
      rw [count_singleton] at pos cover
      omega
    · have h : degree G v ≤ into G L v := count_mono fun t vt =>
        ⟨Classical.byContradiction fun nt => meet ⟨t,vt,nt⟩,vt⟩
      omega
  have bound : twice G ≤ (count L : Int) + 2 * mass G (fun _ => True) L := by
    unfold mass
    rw [← sum_degree,← indicator,← total_mul,← total_add]
    apply total_le
    intro v
    by_cases lv : L v
    · have h : degree G v ≤ 1 := leaf_degree lv
      simp only [keep,lv,if_true]
      omega
    · have h := point v lv
      simp only [keep,lv,if_true,if_false]
      omega
  have upper : mass G L (fun _ => True) ≤ (count L : Int) := by
    unfold mass
    rw [← indicator]
    apply total_le
    intro v
    by_cases lv : L v
    · have h : into G (fun _ => True) v ≤ degree G v := count_mono (fun _ e => e.2)
      have u : degree G v ≤ 1 := leaf_degree lv
      simp only [keep,lv,if_true]
      omega
    · simp [keep,lv]
  rw [twice_edges, mass_symm] at bound
  change edges G = 4 at four
  change count L ≤ 2 at leaves
  omega

private theorem peel {G : Host} {i j} (ij : G.adj i j) :
    edges (withoutEdge G i j) < edges G := by
  have h : Sub (withoutEdge G i j) G := fun _ _ e => e.1
  have lt : twice (withoutEdge G i j) < twice G :=
    Int.ofNat_lt.mpr (h.proper_iff.mp (fun rev => (rev ij).2 (.inl ⟨rfl,rfl⟩)))
  rw [twice_edges,twice_edges] at lt
  omega

/-- Remove the four different edges of a walk. A further edge would
permit a fifth strict decrease in a nonnegative count starting at four. -/
private theorem walk_cover {G : Host} (four : edges G = 4)
    (ab : G.adj a b) (bc : G.adj b c) (cd : G.adj c d) (de : G.adj d e)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (ce : c ≠ e) (i j) (ij : G.adj i j) :
    PairEdge a b i j ∨ PairEdge b c i j ∨ PairEdge c d i j ∨ PairEdge d e i j := by
  have nab : a ≠ b := fun h => G.loopless _ (h ▸ ab)
  have nbc : b ≠ c := fun h => G.loopless _ (h ▸ bc)
  have ncd : c ≠ d := fun h => G.loopless _ (h ▸ cd)
  let H := withoutEdge G a b
  let J := withoutEdge H b c
  let R := withoutEdge J c d
  let S := withoutEdge R d e
  have one : H.adj b c :=
    ⟨bc,fun h => h.elim (fun t => nab t.1.symm) (fun t => ac t.2.symm)⟩
  have two : J.adj c d :=
    ⟨⟨cd,fun h => h.elim (fun t => ac t.1.symm) (fun t => nbc t.1.symm)⟩,
      fun h => h.elim (fun t => nbc t.1.symm) (fun t => bd t.2.symm)⟩
  have three : R.adj d e :=
    ⟨⟨⟨de,fun h => h.elim (fun t => ad t.1.symm) (fun t => bd t.1.symm)⟩,
      fun h => h.elim (fun t => bd t.1.symm) (fun t => ncd t.1.symm)⟩,
      fun h => h.elim (fun t => ncd t.1.symm) (fun t => ce t.2.symm)⟩
  apply Classical.byContradiction
  intro miss
  have last : S.adj i j :=
    ⟨⟨⟨⟨ij,fun h => miss (.inl h)⟩,fun h => miss (.inr (.inl h))⟩,
      fun h => miss (.inr (.inr (.inl h)))⟩,fun h => miss (.inr (.inr (.inr h)))⟩
  have h1 : edges H < edges G := peel ab
  have h2 : edges J < edges H := peel one
  have h3 : edges R < edges J := peel two
  have h4 : edges S < edges R := peel three
  have h5 := peel last
  have pos : 0 ≤ edges (withoutEdge S i j) := Int.natCast_nonneg _
  omega

private theorem path_leaves (s : Shape K X a b c d e) (ae : a ≠ e)
    (ad : a ≠ d) (be : b ≠ e) : 2 ≤ count (Leaf K X) := by
  have ab : a ≠ b := fun h => K.loopless _ (h ▸ s.ab)
  have ed : e ≠ d := fun h => K.loopless _ (h ▸ s.de)
  have la : Leaf K X a := by
    refine ⟨s.xa,b,s.xb,s.ab,?_⟩
    intro j xj aj
    have h := s.cover a j s.xa xj aj
    simpa [PairEdge,ab,s.ac,ad,ae] using h
  have le : Leaf K X e := by
    refine ⟨s.xe,d,s.xd,K.symm s.de,?_⟩
    intro j xj ej
    have h := s.cover e j s.xe xj ej
    simpa [PairEdge,Ne.symm ae,Ne.symm be,Ne.symm s.ce,ed] using h
  have h := count_disjoint_le (U := Leaf K X) (S := fun t => t = a) (T := fun t => t = e)
    (fun _ eq => eq.symm ▸ la) (fun _ eq => eq.symm ▸ le)
    (fun _ l r => ae (l.symm.trans r))
  rw [count_singleton,count_singleton] at h
  exact h

/-- The middle three vertices extend at both ends. Triangle-freeness
prevents closing a triangle. Closing a square is the only repetition
possible, and otherwise both endpoints are leaves. -/
theorem four_shape (tf : NoTriangle K X) (four : edges (cut K X) = 4)
    (leaves : count (Leaf K X) ≤ 2) :
    (∃ a b c d, Shape K X a b c d a) ∨
    ∃ a b c d e, Shape K X a b c d e ∧ a ≠ e ∧ ¬ K.adj b d ∧
      ¬ Leaf K X b ∧ ¬ Leaf K X d ∧ 2 ≤ count (Leaf K X) := by
  obtain ⟨b,c,d,bc,cd,bd,nb,nd⟩ := middle_three four leaves
  obtain ⟨a,ba,ac⟩ := second bc nb
  obtain ⟨e,de,ec⟩ := second ((cut K X).symm cd) nd
  have miss : ¬ K.adj b d := fun h =>
    tf b c d bc.2.1 bc.2.2 cd.2.2 ⟨bc.1,cd.1,K.symm h⟩
  have ad : a ≠ d := fun h => miss (h ▸ ba.1)
  have be : b ≠ e := fun h => miss (h.symm ▸ K.symm de.1)
  have s : Shape K X a b c d e :=
    ⟨ba.2.2,bc.2.1,bc.2.2,cd.2.2,de.2.2,K.symm ba.1,bc.1,cd.1,de.1,ac,bd,Ne.symm ec,
      fun i j xi xj ij => walk_cover four ((cut K X).symm ba) bc cd de ac ad bd (Ne.symm ec)
        i j ⟨ij,xi,xj⟩⟩
  by_cases ae : a = e
  · exact .inl ⟨a,b,c,d,ae.symm ▸ s⟩
  · exact .inr ⟨a,b,c,d,e,s,ae,miss,nb,nd,path_leaves s ae ad be⟩

end Erdos151.Order67.Failure
