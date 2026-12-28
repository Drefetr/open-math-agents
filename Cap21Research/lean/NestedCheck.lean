import NestedBound

namespace Erdos151.Cap21.Nested
open Erdos151.Cap20 (flo19)

def check (c : Data) (m : ℕ) : Bool :=
  decide (m ≤ 173) &&
  (List.range 22).all fun i =>
    let l := m-i-1
    let u := 4*(l:ℤ)-2*c.a i
    (decide (160 ≤ l) ||
      (decide (0 < u) &&
       decide (u*(256*(flo20 l:ℤ)-c.slack i) ≤ 256*l*c.b i) &&
       (List.range 21).all fun j =>
         decide (u*c.fee j ≤ 256*(4*((j:ℤ)*j+flo19 (l-j-1))-c.a i*j-c.b i)))) &&
    ((List.range 22).all fun j => decide (i ≤ j → c.rate j ≤ c.rate i)) &&
    ((List.range 21).all fun j =>
      decide (j ≤ i → c.pay i + c.rate i*((i:ℤ)-j) ≤ c.fee j))

theorem checked {c : Data} {m : ℕ} (h : check c m = true) : Valid c m := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1,fun i hi => ?_,fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · rcases (h.2 i (by omega)).1.1 with b | ⟨⟨p,q⟩,s⟩
    · exact Or.inl b
    · exact Or.inr ⟨p,q,fun j hj => s j (by omega)⟩
  · exact (h.2 i (by omega)).1.2 j (by omega)
  · exact (h.2 i (by omega)).2 j (by omega)

def unpack (a : ℕ) (i : ℕ) : ℤ :=
  (((a >>> (32*i)) % 4294967296 : ℕ) : ℤ) - 2147483648

#print axioms checked
end Erdos151.Cap21.Nested
