import Init.Data.List.FinRange
import Init.Data.Nat.Bitwise

/-! Finite checks for one-vertex extensions of the ordinary residual atlas. -/
namespace Erdos151.Order67.ResidualAtlas

def raw (A : Array Nat) (i j : Nat) : Bool :=
  decide (i≠j) && ((A[i]?.getD 0).testBit j || (A[j]?.getD 0).testBit i)

def edge (n : Nat) (A : Array Nat) (m i j : Nat) : Bool :=
  if i<n then if j<n then raw A i j else m.testBit i
  else if j<n then m.testBit j else false

def selected (n w : Nat) := (List.finRange n).filter fun i => w.testBit i.val

def permIndex (code i : Nat) := (code >>> (4*i)) % 16

def isoCheck (n : Nat) (A B : Array Nat) (m code : Nat) : Bool :=
  let N := n+1
  let U := List.finRange N
  let p := permIndex code
  let q := fun i => permIndex code (N+i)
  U.all fun i => (decide (p i<N ∧ q i<N ∧ q (p i)=i ∧ p (q i)=i)) &&
    U.all fun j => edge n A m i j == raw B (p i) (p j)

def witnessCheck (n : Nat) (A : Array Nat) (next : Array (Array Nat)) (m code : Nat) : Bool :=
  let N := n+1
  let E := edge n A m
  let w := code/8
  let L := selected N w
  let U := List.finRange N
  match code%8 with
  | 0 => L.length == 4 && L.all (fun i => L.all fun j => decide (i=j) || E i j)
  | 1 => L.length == 4 && L.all (fun i => L.all fun j => !E i j)
  | 2 => L.length == 5 && L.all (fun i => L.all fun j => !E i j ||
      (L.all (fun t => !(E i t && E j t)) && U.any fun t => E t i && E t j))
  | 3 => decide (w<N) && decide (5≤(U.filter fun i : Fin N => E w i.val).length)
  | 4 => decide (w%256<next.size) && isoCheck n A (next[w%256]?.getD #[]) m (w/256)
  | _ => false

def insertionInterval (n : Nat) (A : Array Nat) (next : Array (Array Nat)) (lo hi : Nat) : Prop :=
  ∀ m, lo≤m → m<hi → ∃ c, witnessCheck n A next m c = true

theorem interval_of_certificate (n : Nat) (A : Array Nat) (next : Array (Array Nat)) (lo : Nat)
    (table : Array Nat) (checked : (List.range table.size).all
      (fun j => witnessCheck n A next (lo+j) (table[j]?.getD 0))=true) :
    insertionInterval n A next lo (lo+table.size) := by
  intro m hm hu
  let j := m-lo
  have hj : j < table.size := by dsimp [j]; omega
  have he : lo+j=m := by dsimp [j]; omega
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  exact ⟨_,he ▸ h⟩

theorem join_interval {n : Nat} {A : Array Nat} {next : Array (Array Nat)} {a b c : Nat}
    (h : insertionInterval n A next a b) (g : insertionInterval n A next b c) :
    insertionInterval n A next a c := by
  intro m ha hc
  by_cases hb : m<b
  · exact h m ha hb
  · exact g m (by omega) hc

#print axioms interval_of_certificate
#print axioms join_interval
end Erdos151.Order67.ResidualAtlas
