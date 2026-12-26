import Bid147

/-!
A finite checker for a list of directions. Each direction is prepared
once. Its active prices depend only on the terminal peak, its inactive
price only on the support size, and its two terminal lines only on the
walk length. Thus the costly maxima share three short tables across
the entire grid. All evaluations use mathematical integers.
-/
namespace Erdos151.Cap19.Grid147
open Erdos151.GeneralLower.PaidDeletion.DirectBand

private def rows (live : Bool) : List CutRow :=
  (List.range 20).flatMap fun m =>
    if m = 1 then [] else
    (List.range (20-m)).flatMap fun b =>
      (List.range (b+1)).flatMap fun a =>
        ((List.range (m+1)).filter fun w => !live || decide (8 ≤ w)).map fun w =>
          ⟨m,b,a,w,live⟩

private theorem in_rows {x : CutRow} {live : Bool} (valid : ValidRow x)
    (status : x.live = live) : x ∈ rows live := by
  subst live
  obtain ⟨hm,hd,ha,hq,hs⟩ := valid
  unfold CutRow.d at hd
  refine List.mem_flatMap.mpr ⟨x.m,List.mem_range.mpr (by omega),?_⟩
  rw [if_neg hm]
  refine List.mem_flatMap.mpr ⟨x.b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨x.a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨x.q,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
  by_cases h : x.live = true
  · simp [hs h]
  · simp [h]

private structure Choice where
  row : CutRow
  e : ℤ
  B : ℤ

private def choices : List Choice :=
  (rows true).flatMap fun x =>
    (List.range (x.q-7)).flatMap fun (e : ℕ) =>
      ((List.range (x.b+1)).filter fun B => decide (x.h ≤ B)).map fun (B : ℕ) => ⟨x,e,B⟩

private theorem in_choices {x : CutRow} (valid : ValidRow x) (live : x.live = true)
    {e B : ℤ} (lo : 0 ≤ e) (hi : e ≤ x.excess) (ext : x.h ≤ B) (top : B ≤ x.b) :
    (⟨x,e,B⟩ : Choice) ∈ choices := by
  simp only [CutRow.excess,live,if_true] at hi
  refine List.mem_flatMap.mpr ⟨x,in_rows valid live,?_⟩
  refine List.mem_flatMap.mpr ⟨e.toNat,List.mem_range.mpr (show e.toNat < x.q-7 by omega),?_⟩
  refine List.mem_map.mpr ⟨B.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr (show B.toNat < x.b+1 by omega),
    decide_eq_true (show x.h ≤ B.toNat by omega)⟩,?_⟩
  rw [Int.toNat_of_nonneg lo,Int.toNat_of_nonneg (show 0 ≤ B by omega)]

/-- This initial value need not be below all inputs for soundness. Any
larger value would merely make some of the tests harder to pass. -/
private def seed : ℤ := -100000000000000

private def upper {α : Type} (xs : List α) (f : α → ℤ) : ℤ :=
  xs.foldl (fun z x => max z (f x)) seed

private theorem le_upper {α : Type} {x : α} {xs : List α} (f : α → ℤ) (hx : x ∈ xs) :
    f x ≤ upper xs f := by
  suffices ∀ (z : ℤ), f x ≤ z ∨ x ∈ xs →
      f x ≤ xs.foldl (fun u y => max u (f y)) z from this seed (.inr hx)
  clear hx
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro z h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · exact .inl (h.trans (le_max_left ..))
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (le_max_right ..)
    · exact .inr h

attribute [local irreducible] upper

private def tabulate {α : Type} (n : ℕ) (f : ℕ → α) : Array α :=
  ((List.range n).map f).toArray

private def read {α : Type} [Inhabited α] (a : Array α) (i : ℕ) : α :=
  if h : i < a.size then a[i] else default

private theorem read_tabulate {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (hi : i < n) :
    read (tabulate n f) i = f i := by
  have h : i < (tabulate n f).size := by simpa [tabulate] using hi
  rw [read,dif_pos h]
  simp only [tabulate,List.getElem_toArray,List.getElem_map,List.getElem_range]

/-- The last deletion receives no suffix discount. For a fixed root
row, lowering both current degrees only increases this price, and
preserves eligibility as a last choice. -/
private theorem last_max (b : Bid) (m : ℤ) (x : CutRow) {e B : ℤ}
    (lo : 0 ≤ e) (ext : (x.h:ℤ) ≤ B) :
    b.selected m x false e B ≤ b.selected m x false 0 x.h := by
  have bill := mul_le_mul_of_nonneg_left
    (show (16:ℤ)+2*0+4*x.h ≤ 16+2*e+4*B by omega) (Int.natCast_nonneg b.paid)
  unfold Bid.selected
  have same (j : Slice) : j.row m x false e B = j.row m x false 0 x.h := by
    simp [Slice.row]
  simp only [same, Bool.false_eq_true, if_false]
  omega

private def prePrice (b : Bid) (m : ℤ) (y : Choice) : ℤ :=
  if m ≤ 3*y.e+2*y.B-22 then b.selected m y.row true y.e y.B else seed

private def lastPrice (b : Bid) (m : ℤ) (x : CutRow) : ℤ :=
  if 2*(x.h:ℤ)-22 ≤ m then b.selected m x false 0 x.h else seed

private def active (b : Bid) (m : ℤ) : ℤ × ℤ × ℤ :=
  (upper (rows true) (b.surv m), upper choices (prePrice b m), upper (rows true) (lastPrice b m))

private def terminal (b : Bid) (k : ℕ) : ℤ × ℤ :=
  (upper (List.range 20) (b.line k false), upper (List.range 20) (b.line k true))

private structure Table where
  bid : Bid
  on : Array (ℤ × ℤ × ℤ)
  off : Array ℤ
  lines : Array (ℤ × ℤ)

private def prepare (b : Bid) : Table :=
  ⟨b,tabulate 31 (fun i => active b ((i:ℤ)-19)),
     tabulate 128 (fun i => upper (rows false) (b.off (20+i))),
     tabulate 128 (terminal b)⟩

private def bounds (t : Table) (s k i : ℕ) : Bounds :=
  let a := read t.on i
  let z := read t.lines k
  ⟨a.1,a.2.1,a.2.2,read t.off (s-20),z.1,z.2⟩

private theorem bounds_fit (b : Bid) {s k i : ℕ}
    (lo : 20+k ≤ s) (hi : s ≤ 147) (peak : i < 31)
    (strict : (bounds (prepare b) s k i).total s k < b.target s k ((i:ℤ)-19)) :
    b.fits s k ((i:ℤ)-19) (bounds (prepare b) s k i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,strict⟩
  · intro x valid off
    change _ ≤ read (tabulate 128 (fun j => upper (rows false) (b.off (20+j)))) (s-20)
    rw [read_tabulate _ (by omega),show 20+(s-20) = s by omega]
    exact le_upper _ (in_rows valid off)
  · intro x valid on
    change _ ≤ (read (tabulate 31 (fun j => active b ((j:ℤ)-19))) i).1
    rw [read_tabulate _ peak,active]
    exact le_upper (b.surv ((i:ℤ)-19)) (in_rows valid on)
  · intro x valid on e B a c d f hit
    change _ ≤ (read (tabulate 31 (fun j => active b ((j:ℤ)-19))) i).2.1
    rw [read_tabulate _ peak,active]
    have est := le_upper (prePrice b ((i:ℤ)-19)) (in_choices valid on a c d f)
    simp only [prePrice,if_pos hit] at est
    exact est
  · intro x valid on e B a _ d _ hit
    change _ ≤ (read (tabulate 31 (fun j => active b ((j:ℤ)-19))) i).2.2
    rw [read_tabulate _ peak,active]
    have est := le_upper (lastPrice b ((i:ℤ)-19)) (in_rows valid on)
    rw [lastPrice,if_pos (by omega)] at est
    exact (last_max b ((i:ℤ)-19) x a d).trans est
  · intro d hd
    change _ ≤ (read (tabulate 128 (terminal b)) k).1
    rw [read_tabulate _ (by omega)]
    exact le_upper _ (List.mem_range.mpr (show d < 20 by omega))
  · intro d hd
    change _ ≤ (read (tabulate 128 (terminal b)) k).2
    rw [read_tabulate _ (by omega)]
    exact le_upper _ (List.mem_range.mpr (show d < 20 by omega))

private def covers (t : Table) (s k i : ℕ) : Bool :=
  decide ((bounds t s k i).total s k < t.bid.target s k ((i:ℤ)-19))

/-- Exhaust all 8,256 support and length pairs and 31 integer peaks.
Only the six cached maxima and the target enter each strict comparison. -/
def check (directions : List Bid) : Bool :=
  let tables := directions.map prepare
  (List.range 128).all fun j =>
    (List.range (j+1)).all fun k =>
      (List.range 31).all fun i =>
        tables.any fun t => covers t (20+j) k i

theorem sound {directions : List Bid} (ok : check directions = true) : Covered := by
  intro s k lo hi m bot top
  let i := (m+19).toNat
  have peak : i < 31 := by unfold i; omega
  have hc := List.all_eq_true.mp ok (s-20) (List.mem_range.mpr (by omega))
  have hl := List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))
  have hm := List.all_eq_true.mp hl i (List.mem_range.mpr peak)
  obtain ⟨t,mem,pass⟩ := List.any_eq_true.mp hm
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  rw [show 20+(s-20) = s by omega] at pass
  have val := bounds_fit b lo hi peak (of_decide_eq_true pass)
  rw [show (i:ℤ)-19 = m by unfold i; omega] at val
  exact ⟨b,_,val⟩

#print axioms sound
end Erdos151.Cap19.Grid147
