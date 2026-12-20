import order67_lean.failure65.Budget
import order67_lean.failure65.Interchange

/-! The first minimisation fixes X. The second minimises the number of
supported outsiders, interleaving moves with fresh edge minimisations. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

variable {F K J : Host} {X Y : Set67} {v : V}

theorem Critical.initial (m : Critical K X) (size : count X ≤ 9) (few : edges K ≤ 64) :
    count (free K X) ≤ 15 ∧
    (count (free K X) = 15 → 2 * edges (cut K X) + mass K (free K X) X ≤ 8 ∧
      count (inside K X) ≤ 8) ∧ order K ≤ 23 := by
  have := m.budget
  have := m.prescribed_two
  have := m.crossing
  have h := inside_size K X
  rw [volumes K X X,internal_mass,mass_symm] at h
  have := support_partition K X
  have small : count (inside K X) ≤ count X := count_mono fun _ t => t.2
  refine ⟨by omega,fun _ => ⟨by omega,by omega⟩,?_⟩
  by_cases eq : count (free K X) = 15 <;> omega

def Sees (K : Host) (X : Set67) (v : V) : Prop :=
  ∃ i j, X i ∧ X j ∧ K.adj i j ∧ K.adj v i ∧ K.adj v j

def Closed (K : Host) (X : Set67) : Prop := ∀ v, support K v → ¬ X v → Sees K X v

def enlarge (X : Set67) (v : V) : Set67 := fun y => X y ∨ y = v

theorem can_move (tf : NoTriangle K X) (no : ¬ Sees K X v) :
    NoTriangle K (enlarge X v) := by
  rintro i j k (a|rfl) (b|rfl) (c|rfl) t
  · exact tf i j k a b c t
  · exact no ⟨i,j,a,b,t.1,t.2.2,K.symm t.2.1⟩
  · exact no ⟨k,i,c,a,t.2.2,t.2.1,K.symm t.1⟩
  · exact K.loopless _ t.2.1
  · exact no ⟨j,k,b,c,t.2.1,t.1,K.symm t.2.2⟩
  · exact K.loopless _ t.2.2
  · exact K.loopless _ t.1
  · exact K.loopless _ t.1

/-- A move can remove additional edges, including prescribed ones. The
strict decrease only needs the old outsider v, even if v becomes isolated. -/
theorem Critical.move (m : Critical K X) (hv : free K X v) (no : ¬ Sees K X v) :
    ∃ J, Sub J K ∧ Critical J (enlarge X v) ∧
      count (free J (enlarge X v)) < count (free K X) := by
  obtain ⟨J,sub,r⟩ := minimise_fixed m.four m.colour (can_move m.triangle no)
    (fun ok => m.bad (weaken_blue (fun _ h => .inl h) ok))
  refine ⟨J,sub,r,count_lt ?_ hv (fun h => h.2 (.inr rfl))⟩
  rintro u ⟨⟨y,e⟩,h⟩
  exact ⟨⟨y,sub e⟩,fun a => h (.inl a)⟩

structure Small (K : Host) (X : Set67) : Prop extends Critical K X where
  few : edges K ≤ 64
  small : order K ≤ 23
  size : count X ≤ 13
  live : ∀ v, X v → support K v

theorem Small.move_size (r : Small K X) (many : 11 ≤ count (free K X)) (v : V) :
    count (enlarge X v) ≤ 13 := by
  have a : count X + count (free K X) ≤ order K :=
    count_disjoint_le r.live (fun _ h => h.1) (fun _ h t => t.2 h)
  have b := count_cover_le (U := enlarge X v) (S := X) (T := fun i => i = v)
    (fun _ h => h)
  rw [count_singleton] at b
  have := r.small
  omega

theorem reduce_small (r : Small K X) :
    ∃ J Y, Sub J K ∧ Small J Y ∧ (count (free J Y) ≤ 10 ∨ Closed J Y) := by
  obtain ⟨⟨J,Y⟩,⟨le,s⟩,least⟩ := minimise
    (fun p : Host × Set67 => count (free p.1 p.2))
    (fun p => Sub p.1 K ∧ Small p.1 p.2) (K,X) ⟨fun _ _ e => e,r⟩
  change Small J Y at s
  refine ⟨J,Y,le,s,?_⟩
  by_cases h : count (free J Y) ≤ 10
  · exact .inl h
  right
  intro v sv nv
  apply Classical.byContradiction
  intro no
  obtain ⟨L,sub,m,lt⟩ := s.toCritical.move ⟨sv,nv⟩ no
  apply least (L,inside L (enlarge Y v))
  · refine ⟨sub.trans le,m.trim,Int.le_trans (edge_mono sub) s.few,
      Nat.le_trans ?_ s.small,Nat.le_trans ?_ (s.move_size (by omega) v),fun _ a => a.1⟩
    · exact count_mono fun _ ⟨_,e⟩ => ⟨_,sub e⟩
    · exact count_mono fun _ t => t.2
  · change count (free L (inside L (enlarge Y v))) < count (free J Y)
    rwa [free_trim]

theorem reduce_fixed (four : K4Free F) (ok : Colourable F) (tf : NoTriangle F X)
    (bad : ¬ Blue F X) (size : count X ≤ 9) (few : edges F ≤ 64) :
    ∃ J Y, Sub J F ∧ Small J Y ∧ (count (free J Y) ≤ 10 ∨ Closed J Y) := by
  obtain ⟨K,sub,m⟩ := minimise_fixed four ok tf bad
  have cost := Int.le_trans (edge_mono sub) few
  have t : count (inside K X) ≤ count X := count_mono fun _ a => a.2
  obtain ⟨J,Y,le,s,finish⟩ := reduce_small (K := K) (X := inside K X)
    ⟨m.trim,cost,(m.initial size cost).2.2,by omega,fun _ a => a.1⟩
  exact ⟨J,Y,le.trans sub,s,finish⟩

end Erdos151.Order67.Failure
