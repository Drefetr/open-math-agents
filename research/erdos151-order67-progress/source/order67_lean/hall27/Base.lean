import order67_lean.exterior41.Exterior41

/-! The 27-set and its complement always use the labels of G.
The score, payment and credit use units of one fifth of a point. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41
open scoped Classical

def L (G : Host) (S : Set67) (x : V) : Set67 := fun z => S z ∧ G.adj x z

noncomputable def bareCount (G : Host) (S : Set67) (x : V) : Nat :=
  count fun z => S z ∧ Bare G x z

noncomputable def point (G : Host) (A : Set67) (y : V) : Int :=
  let n := into G A y
  60 * keep (0 < n) 1 + 60 * min 2 (n : Int) -
    24 * keep (n = 1 ∧ 0 < into (marked G) A y) 1

noncomputable def score (G : Host) (S A : Set67) : Int :=
  total fun y => keep (complement S y) (point G A y)

def floorAt : Nat → Int
  | 8 => 576
  | 9 => 696
  | 10 => 828
  | 11 => 936
  | 12 => 1080
  | 13 => 1284
  | _ => 0

def price : Nat → Int
  | 8 => 7
  | 9 => 22
  | 10 => 27
  | 11 => 27
  | 12 => -65
  | _ => 0

def pay5 (d p : Nat) : Int :=
  max 0 (5 * (floorAt (d+1) - floorAt d) - 120 * (13 - (p : Int))) / (13 - (d : Int))

noncomputable def credit (G : Host) (S : Set67) (x : V) : Int :=
  let d := into G S x
  (score G S (L G S x) - 5 * floorAt d) / (13 - (d : Int)) +
    15 * (bareCount G S x : Int)

def Floors (G : Host) (S : Set67) : Prop :=
  ∀ A : Set67, (∀ x, A x → S x) → Safe G A → 8 ≤ count A →
    5 * floorAt (count A) ≤ score G S A

def Pays (G : Host) (S : Set67) : Prop :=
  ∀ v x, S v → S x → ¬ G.adj v x → Safe G (fun z => z = x ∨ L G S v z) →
    pay5 (into G S v) (into G S x) + 15 * (bareCount G S v : Int) ≤ credit G S v

noncomputable def col (G : Host) (S : Set67) (y : V) : Int :=
  total fun x => keep (S x) (point G (L G S x) y)

noncomputable def Dsum (G : Host) (S : Set67) (y : V) : Int :=
  total fun x => keep (L G S y x) (into G S x : Int)

noncomputable def Jsum (G : Host) (S : Set67) (y : V) : Int :=
  total fun x => keep (L (marked G) S y x) (into G S x : Int)

noncomputable def overlap (G : Host) (S : Set67) (y : V) : Int :=
  Dsum G S y - (count (fun x => S x ∧ 0 < into G (L G S x) y) : Int)

variable {G : Host} {S : Set67} {x y : V}

theorem degree_range (h : Local27 G S) (sx : S x) :
    8 ≤ into G S x ∧ into G S x ≤ 13 := by
  have sub : Sub (inherited G S) (cut G S) := fun _ _ e => ⟨e.1.1,e.2⟩
  have m := Nat.le_trans (h.minimum x sx) (degree_mono sub x)
  rw [inside_degree sx] at m
  have := partition_degree G S x
  have := degree_le h.four h.cap x
  omega

theorem contact_range (h : Local27 G S) (sx : S x) (out : ¬ S y) (e : G.adj y x) :
    8 ≤ into G S x ∧ into G S x ≤ 12 := by
  have m := degree_range h sx
  have a : count (fun z => z = y) ≤ into G (complement S) x :=
    count_mono fun _ eq => eq.symm ▸ (show complement S y ∧ G.adj x y from ⟨out,G.symm e⟩)
  rw [count_singleton] at a
  have := partition_degree G S x
  have := degree_le h.four h.cap x
  omega

theorem L_safe (h : Local27 G S) (x : V) : Safe G (L G S x) := by
  have n := safe_neighbourhood h.four x
  exact ⟨fun i a j b k c => n.1 i a.2 j b.2 k c.2,
    fun i a j b => n.2 i a.2 j b.2⟩

end Erdos151.Order67.LocalHall
