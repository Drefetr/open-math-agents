import order67_lean.master.Span125
import order67_lean.master.PathTest125

/-! Each certificate either splits a degree interval, verifies the
required charge, or supplies a forbidden star or path. In a narrowed
leaf, use the degree bounds implied by insufficient total charge. -/
namespace Erdos151.Order67.Master.Price125
open PathRank
open Price124 (Vec base ceil good)

def confirm (g : Group) (m : Nat) (l u : Vec g) (n : Nat) : Bool :=
  if n = 1 then badPaths g m l u
  else if n = 2 then badStar g m l u
  else if n = 3 then rare g m u
  else if h : n-4 < g.rows.length then blocked g m l u ⟨n-4,h⟩ else false

inductive Tree where
  | paid
  | raw (n : Nat)
  | net (n : Nat)
  | fork (i t : Nat) (a b : Tree)

noncomputable def test (g : Group) (m : Nat) (l u : Vec g) : Tree → Bool
  | .paid => decide (gap g m l u ≤ 0)
  | .raw n => confirm g m l u n
  | .net n => confirm g m l (narrow g m l u) n
  | .fork j t a b =>
    test g m l (fun i => if i.val = j then min (u i) t else u i) a &&
    test g m (fun i => if i.val = j then max (l i) (t+1) else l i) u b

noncomputable def run (g : Group) : List Nat → List Tree → Bool
  | [], _ => true
  | m::ms, ts => if good g m then
      match ts with
      | [] => false
      | t::rest => test g m (base g m) (ceil g m) t && run g ms rest
    else run g ms ts

noncomputable def batch : List Group → List (List Tree) → Bool
  | [], _ => true
  | _::_, [] => false
  | g::gs, t::ts => run g g.masks t && batch gs ts

def Valid (g : Group) : Prop :=
  ∀ m ∈ g.masks, good g m = true → ∃ t, test g m (base g m) (ceil g m) t = true

end Erdos151.Order67.Master.Price125
