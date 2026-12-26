import Bid162
import PriceWord

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap20 Erdos151.GeneralLower.PaidDeletion.DirectBand Word
abbrev Row := CutRow × ℤ × ℤ
instance : Inhabited CutRow := ⟨⟨0,0,0,0,false⟩⟩
def chunk (on : Bool) (z : ℕ) : List Row :=
    (rows model162 on z).flatMap fun x =>
      (if on then labels x else [(0,0)]).map fun t => (x,t)

def domain (on : Bool) := (interval 0 20).flatMap (chunk on)

def size (on : Bool) := if on then 18564 else 10206
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem size_eq (on : Bool) : (domain on).length = size on := by
  cases on <;> decide +kernel

abbrev lane (on : Bool) (i : ℕ) := (domain on)[i]!
abbrev Column (on : Bool) (f : Row → ℤ) := V (size on) (fun i => f (lane on i))
/-- Concatenate independently encoded mark-degree groups. Keeping the
    intermediate words short reduces memory during kernel reduction. -/
def pack (on : Bool) (f : Row → ℤ) (r : ℤ) : List ℕ → Option ℤ
  | [] => some 0
  | z :: zs =>
    let xs := chunk on z
    (encode f r xs).bind fun a =>
      (pack on f r zs).map fun b => a + radix xs.length*b

theorem join {xs ys : List Row} {f : Row → ℤ} {r a b : ℤ}
    (h : encode f r xs = some a) (k : encode f r ys = some b) :
    encode f r (xs ++ ys) = some (a + radix xs.length*b) := by
  induction xs generalizing a with
  | nil =>
    simp [encode] at h
    simp [← h,radix_eq,k]
  | cons x xs ih =>
    rw [encode] at h
    split at h
    · rename_i hx
      cases e : encode f r xs with
      | none => simp [e] at h
      | some v =>
        simp [e] at h
        subst a
        rw [List.cons_append,encode,if_pos hx,ih e]
        simp only [Option.map_some,List.length_cons,radix_eq,pow_succ]
        congr 1
        ring
    · contradiction

theorem pack_ok {on : Bool} {f : Row → ℤ} {r x : ℤ} {zs : List ℕ}
    (h : pack on f r zs = some x) :
    encode f r (zs.flatMap (chunk on)) = some x := by
  induction zs generalizing x with
  | nil => exact h
  | cons z zs ih =>
    simp only [pack,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    rw [List.flatMap_cons]
    exact join ha (ih hb)

def column (on : Bool) (f : Row → ℤ) (r x : ℤ)
    (hr : 2*r < B) (eq : pack on f r (interval 0 20) = some x) : Column on f :=
  load (size_eq on) f r x hr (pack_ok eq)

theorem member {x : CutRow} {on : Bool} (v : ValidRow x) (h : x.live = on)
    {t : ℤ × ℤ} (ht : t ∈ (if on then labels x else [(0,0)])) :
    ∃ i < size on, lane on i = (x,t) := by
  obtain ⟨hz,hx⟩ := in_rows (p:=model162) v h
  have mem : (x,t) ∈ domain on :=
    List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) hz,
      List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,ht,rfl⟩⟩⟩
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,by rwa [← size_eq], (getElem!_pos (domain on) i hi).trans e⟩

def lateC (r : ℤ) (y : Row) : ℤ :=
  let x := y.1
  max 0 (min x.excess ((r-1+2*(12-(x.h:ℤ)))/3))
def lateT (r : ℤ) (y : Row) : ℤ :=
  let x := y.1
  x.excess - min (max 0 ((3*x.excess+2*(x.b:ℤ)-24-r+3)/3)) (max 0 x.excess)

#print axioms member
end Erdos151.Cap20.Replay
