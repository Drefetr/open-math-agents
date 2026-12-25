import Witness16.Programs

/-! Relate the coordinates of a reply to the colouring of the link. -/

namespace Erdos151.Witness16

theorem encode_map {α β : Type} (f : β → Bool) (g : α → β) (L : List α) :
    encode f (L.map g) = encode (fun x => f (g x)) L := by
  induction L <;> simp_all [encode]

theorem encode_congr {α : Type} {f g : α → Bool} {L : List α}
    (h : ∀ x ∈ L, f x = g x) : encode f L = encode g L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [encode,encode,h.1,ih h.2]

theorem encode_append {α : Type} (f : α → Bool) (A B : List α) :
    encode f (A ++ B) = encode f A + 2^A.length * encode f B := by
  induction A with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [List.cons_append,encode,ih,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_right_comm (2^xs.length) 2 (encode f B)]
    omega

theorem encode_mod {α : Type} {f : α → Bool} {A B : List α} {z : Nat}
    (h : encode f (A ++ B) = z) : z % 2^A.length = encode f A := by
  rw [← h,encode_append,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (encode_lt ..)]

theorem encode_back {α : Type} {f : α → Bool} {A B : List α} {z : Nat}
    (h : encode f (A ++ B) = z) (i : Nat) (lt : i < B.length) :
    z.testBit (A.length+i) = f B[i] := by
  have hi : A.length+i < (A++B).length := by simp [lt]
  rw [← h,encode_at _ _ _ hi,List.getElem_append_right (Nat.le_add_right _ _)]
  simp

theorem glue_zero (a c x y : Nat) (d : Bool) : (glue a c x y d).testBit 0 = d := by
  rw [glue,Nat.testBit_zero]
  cases d <;> simp [Bool.toNat]

theorem glue_left {a c x y i : Nat} {d : Bool} (h : i < a) :
    (glue a c x y d).testBit (1+i) = x.testBit i := by
  let A := x % 2^a
  let B := y % 2^c
  have drop : (glue a c x y d)/2 = 2^a * B + A := by
    change (2*(A+2^a*B) + d.toNat)/2 = _
    have := d.toNat_le
    omega
  rw [Nat.add_comm 1,Nat.testBit_succ,drop]
  simp [B,A,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos a)),h]

theorem glue_right {a c x y i : Nat} {d : Bool} (h : i < c) :
    (glue a c x y d).testBit (1+a+i) = y.testBit i := by
  let A := x % 2^a
  let B := y % 2^c
  have drop : (glue a c x y d)/2 = 2^a * B + A := by
    change (2*(A+2^a*B) + d.toNat)/2 = _
    have := d.toNat_le
    omega
  rw [Nat.add_assoc,Nat.add_comm 1,Nat.testBit_succ,drop]
  simp [B,A,Nat.not_lt.mpr (Nat.le_add_right a i),Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos a)),h]

theorem glue_lt (a c x y : Nat) (d : Bool) : glue a c x y d < 2^(1+a+c) := by
  have h := Nat.mul_le_mul_left (2^a) (Nat.mod_lt y (Nat.two_pow_pos c))
  rw [Nat.mul_succ] at h
  have := Nat.mod_lt x (Nat.two_pow_pos a)
  have := d.toNat_le
  rw [Nat.add_assoc,Nat.pow_add,Nat.pow_add]
  unfold glue
  omega

variable {r : List Nat}

def packet (r : List Nat) (x y : Site r) (d : Site r → Site r → Bool) :=
  let A := neighbours r x y
  let C := neighbours r y x
  glue A.length C.length (encode (d x) A) (encode (d y) C) (d x y)

/-- A step can be interpreted on an arbitrary symmetric colouring.
The off-patch edges are the only ones that must keep their old values. -/
theorem packet_agrees {x y : Site r} (xy : x ≠ y)
    (sym : ∀ i j : Site r, (r.get i).testBit j.val = true →
      (r.get j).testBit i.val = true)
    {c d : Site r → Site r → Bool} (flip : ∀ i j, d i j = d j i)
    (old : ∀ i j, i ≠ x → j ≠ x → i ≠ y → j ≠ y → d i j = c i j) :
    agrees (patch r x y) (board r) (fun e => c e.1 e.2) (fun e => d e.1 e.2)
      (packet r x y d) := by
  let A := neighbours r x y
  let C := neighbours r y x
  let z := packet r x y d
  have l (t : Site r) (ne : t ≠ y) (a : (r.get x).testBit t.val = true) :
      z.testBit (1+A.idxOf t) = d x t := by
    have h : A.idxOf t < A.length :=
      List.idxOf_lt_length_iff.mpr (in_neighbours.mpr ⟨ne,a⟩)
    exact (glue_left h).trans ((encode_at (d x) A _ h).trans
      (congrArg (d x) (List.getElem_idxOf h)))
  have u (t : Site r) (ne : t ≠ x) (a : (r.get y).testBit t.val = true) :
      z.testBit (1+A.length+C.idxOf t) = d y t := by
    have h : C.idxOf t < C.length :=
      List.idxOf_lt_length_iff.mpr (in_neighbours.mpr ⟨ne,a⟩)
    exact (glue_right h).trans ((encode_at (d y) C _ h).trans
      (congrArg (d y) (List.getElem_idxOf h)))
  rintro ⟨i,j⟩ he
  have a := (in_board.mp he).2
  have b := sym _ _ a
  dsimp only [patch]
  by_cases ix : i = x
  · subst i
    by_cases jy : j = y
    · subst j
      simp [packet,patch,paint,-Nat.testBit_zero,glue_zero]
    simpa [patch,paint,jy,A,z] using (l j jy a).symm
  by_cases jx : j = x
  · subst j
    by_cases iy : i = y
    · subst i
      simp [packet,patch,paint,-Nat.testBit_zero,glue_zero,xy.symm,flip y x]
    simpa [patch,paint,ix,iy,A,z] using (flip i x).trans (l i iy b).symm
  by_cases iy : i = y
  · subst i
    simpa [patch,paint,xy.symm,jx,A,C,z] using (u j jx a).symm
  by_cases jy : j = y
  · subst j
    simpa [patch,paint,ix,xy.symm,iy,A,C,z] using (flip i y).trans (u i ix b).symm
  simpa [ix,iy,jx,jy] using old i j ix jx iy jy

theorem numbered_sites {n : Nat} {q : Query} {plan : List (Cell n)}
    (eq : q.mapM (number n) = some plan) {p : Cell n} (hp : p ∈ plan) :
    p.1.val ∈ q.sites ∧ p.2.val ∈ q.sites := by
  induction q generalizing plan with
  | nil => simp at eq; subst plan; simp at hp
  | cons e es ih =>
    rw [List.mapM_cons] at eq
    cases a : number n e with
    | none => simp [a] at eq
    | some x =>
      cases b : es.mapM (number n) with
      | none => simp [a,b] at eq
      | some l =>
        simp [a,b] at eq
        subst plan
        simp only [Query.sites,List.flatMap_cons,List.cons_append,List.nil_append,
          List.mem_cons] at *
        rcases hp with rfl | h
        · unfold number at a
          split at a <;> simp at a
          subst p
          simp
        · have he := ih b h
          exact ⟨.inr (.inr he.1),.inr (.inr he.2)⟩

end Erdos151.Witness16
