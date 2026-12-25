import Witness16.Board

/-!
Two adjacent light positions in a link. Their common neighbours other
than the centre are hidden from the link. Each light position has a
list of visible bits followed by the bits to those hidden vertices.
When both assignments are present the shared edge may take any colour
not forbidden by one of the hidden pairs.
-/
namespace Erdos151.Witness16

abbrev Bank := Nat → Nat → List Family
abbrev Options := Nat → Nat → List Nat

def localTest (F : Bank) (r : List Nat) (i j : Site r) : Bool :=
  let A := neighbours r i j
  let B := neighbours r j i
  let a := A.length
  let b := B.length
  if 1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 2 then
    (arrangements A a).all fun P =>
      (arrangements B b).all fun Q =>
        let E := rim r i j
        let U := (List.finRange r.length).filter fun t =>
          t != i && t != j && !(A.contains t) && !(B.contains t)
        responses E (P++Q) U (F a b) == full E.length
  else true

def lightTest (F : Bank) (r : List Nat) : Bool :=
  (List.finRange r.length).all fun i =>
    (List.finRange r.length).all fun j =>
      !(r.get i).testBit j.val || localTest F r i j

/-- Project after deleting the two adjacent slots. P and Q carry the
order in which the two sets of neighbours are actually seen. -/
theorem projected {r : List Nat} {F : Bank} (ok : lightTest F r = true)
    (i j : Site r) (adj : (r.get i).testBit j.val = true)
    (P Q : List (Site r)) (pd : P.Nodup) (qd : Q.Nodup)
    (pa : P ⊆ neighbours r i j) (qa : Q ⊆ neighbours r j i)
    (pn : P.length = (neighbours r i j).length)
    (qn : Q.length = (neighbours r j i).length)
    (pn' : 1 ≤ P.length ∧ P.length ≤ 3) (qn' : 1 ≤ Q.length ∧ Q.length ≤ 2)
    (c : Cell r.length → Bool) :
    ∃ f ∈ F P.length Q.length, ∀ z ∈ f, ∃ s : Nat, encode (readBit s) (P++Q) = z ∧
      ∀ e ∈ rim r i j, ¬(readBit s e.1 = c e ∧ c e = readBit s e.2) := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_finRange _)) j
    (List.mem_finRange _)
  simp only [adj,Bool.not_true,Bool.false_or,localTest,← pn,← qn,
    if_pos (And.intro pn'.1 (And.intro pn'.2 qn'))] at cert
  exact realise (beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert P (arrangement_mem pd pa)) Q (arrangement_mem qd qa))) c

def compatible (a b c x y : Nat) (d : Bool) :=
  (List.range b).all fun i =>
    !(x.testBit (a+i) == d && y.testBit (c+i) == d)

def glue (a c x y : Nat) (d : Bool) :=
  2*(x % 2^a + 2^a*(y % 2^c)) + d.toNat

def outputs (a b c : Nat) (f h : Family) :=
  join f fun x => join h fun y => join [false,true] fun d =>
    if compatible a b c x y d then 2^(glue a c x y d) else 0

theorem mem_outputs {a b c z : Nat} {f h : Family} :
    (outputs a b c f h).testBit z = true →
    ∃ x ∈ f, ∃ y ∈ h, ∃ d, compatible a b c x y d = true ∧ glue a c x y d = z := by
  intro hit
  obtain ⟨x,hx,H⟩ := mem_join.mp hit
  obtain ⟨y,hy,H⟩ := mem_join.mp H
  obtain ⟨d,_,H⟩ := mem_join.mp H
  split at H
  next ok => exact ⟨x,hx,y,hy,d,ok,by simpa [Nat.testBit_two_pow] using H⟩
  next => simp at H

def pairTest (F : Bank) (O : Options) (a c : Nat) :=
  [1,2].all fun b => (F a b).all fun f =>
    (F c b).all fun h =>
      let out := outputs a b c f h
      (O a c).any fun m => m &&& out == m

def decode (a c mask : Nat) :=
  (List.range (2^(1+a+c))).filter fun z => mask.testBit z

theorem projected_pair {F : Bank} {O : Options} {a b c : Nat} {f h : Family}
    (cert : pairTest F O a c = true) (bound : 1 ≤ b ∧ b ≤ 2)
    (hf : f ∈ F a b) (hh : h ∈ F c b) :
    ∃ m ∈ O a c, ∀ z ∈ decode a c m,
      ∃ x ∈ f, ∃ y ∈ h, ∃ d, compatible a b c x y d = true ∧ glue a c x y d = z := by
  have hb : b ∈ [1,2] := by simp; omega
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert b hb) f hf) h hh
  obtain ⟨m,mem,H⟩ := List.any_eq_true.mp ok
  refine ⟨m,mem,?_⟩
  intro z hz
  apply mem_outputs
  have bit := congrArg (fun s : Nat => s.testBit z) (beq_iff_eq.mp H)
  simpa only [Nat.testBit_and,(List.mem_filter.mp hz).2,Bool.true_and] using bit

end Erdos151.Witness16
