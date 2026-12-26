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
/-- The initial accumulator must also be bounded when going back from a
fitted bid to the original Boolean test. -/
def AboveSeed (l : Bounds) : Prop :=
  seed ≤ l.stay ∧ seed ≤ l.pre ∧ seed ≤ l.last ∧
  seed ≤ l.idle ∧ seed ≤ l.d0 ∧ seed ≤ l.d1
  deriving Decidable

def Certified (directions : List Bid) (s k : ℕ) (m : ℤ) : Prop :=
  ∃ b ∈ directions, ∃ l, b.fits s k m l ∧ AboveSeed l

private theorem rows_valid {x : CutRow} {t : Bool} (hx : x ∈ rows t) :
    ValidRow x ∧ x.live = t := by
  obtain ⟨m,hm,mem⟩ := List.mem_flatMap.mp hx
  split at mem
  · contradiction
  rename_i ne
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  simp only [List.mem_filter,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at hm hb ha hw
  simp only [ValidRow,CutRow.d]
  cases t <;> simp_all <;> omega

private theorem upper_le {α : Type} {xs : List α} {f : α → ℤ} {u : ℤ}
    (base : seed ≤ u) (h : ∀ x ∈ xs, f x ≤ u) : upper xs f ≤ u := by
  unfold upper
  suffices ∀ a ≤ u, xs.foldl (fun z x => max z (f x)) a ≤ u from this _ base
  induction xs with
  | nil => exact fun _ ha => ha
  | cons x xs ih =>
    intro a ha
    rw [List.foldl_cons]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ (max_le ha (h x (by simp)))

private theorem covers_of_fits {b : Bid} {s k i : ℕ} {l : Bounds}
    (lo : 20+k ≤ s) (hi : s ≤ 147) (peak : i < 31)
    (fit : b.fits s k ((i:ℤ)-19) l) (base : AboveSeed l) :
    covers (prepare b) s k i = true := by
  obtain ⟨off,stay,pre,last,d0,d1,budget⟩ := fit
  obtain ⟨bs,bp,bl,bo,b0,b1⟩ := base
  unfold covers
  apply decide_eq_true
  refine lt_of_le_of_lt ?_ budget
  change (bounds (prepare b) s k i).total s k ≤ l.total s k
  unfold Bounds.total bounds prepare
  simp only [read_tabulate _ peak,read_tabulate _ (show k < 128 by omega),
    read_tabulate _ (show s-20 < 128 by omega),show 20+(s-20) = s by omega,
    active,terminal]
  have hs := upper_le (xs:=rows true) (f:=b.surv ((i:ℤ)-19)) bs
    (fun x hx => stay x (rows_valid hx).1 (rows_valid hx).2)
  have ho := upper_le (xs:=rows false) (f:=b.off s) bo
    (fun x hx => off x (rows_valid hx).1 (rows_valid hx).2)
  have hp : upper choices (prePrice b ((i:ℤ)-19)) ≤ l.pre := by
    apply upper_le bp
    intro y hy
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hy
    obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,t⟩ := rows_valid hx
    simp only [List.mem_range,List.mem_filter,decide_eq_true_eq] at he hj
    unfold prePrice
    split
    · exact pre x v t e j (by omega) (by simp only [CutRow.excess,t,if_true]; omega)
        (by omega) (by omega) (by assumption)
    · exact bp
  have hl : upper (rows true) (lastPrice b ((i:ℤ)-19)) ≤ l.last := by
    apply upper_le bl
    intro x hx
    obtain ⟨v,t⟩ := rows_valid hx
    obtain ⟨_,_,ha,_,hq⟩ := show ValidRow x from v
    have := hq t
    unfold lastPrice
    split
    · exact last x v t 0 x.h le_rfl (by simp only [CutRow.excess,t,if_true]; omega)
        le_rfl (by unfold CutRow.h; omega) (by omega)
    · exact bl
  have h0 := upper_le (xs:=List.range 20) (f:=b.line k false) b0
    (fun d hd => d0 d (by have := List.mem_range.mp hd; omega))
  have h1 := upper_le (xs:=List.range 20) (f:=b.line k true) b1
    (fun d hd => d1 d (by have := List.mem_range.mp hd; omega))
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hs (by positivity)) (mul_le_mul_of_nonneg_left hp (by positivity)))
    hl) (mul_le_mul_of_nonneg_left ho (by positivity)))
    (mul_le_mul_of_nonneg_left h0 (by positivity))) (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem check_of_certified {directions : List Bid}
    (h : ∀ s k, 20+k ≤ s → s ≤ 147 → ∀ m : ℤ, -19 ≤ m → m ≤ 11 →
      Certified directions s k m) : check directions = true := by
  unfold check
  refine List.all_eq_true.mpr fun j hj => List.all_eq_true.mpr fun k hk =>
    List.all_eq_true.mpr fun i hi => List.any_eq_true.mpr ?_
  simp only [List.mem_range] at hj hk hi
  obtain ⟨b,mem,l,fit,base⟩ := h (20+j) k (by omega) (by omega) ((i:ℤ)-19) (by omega) (by omega)
  exact ⟨prepare b,List.mem_map.mpr ⟨b,mem,rfl⟩,covers_of_fits (by omega) (by omega) hi fit base⟩

#print axioms check_of_certified
end Erdos151.Cap19.Grid147
