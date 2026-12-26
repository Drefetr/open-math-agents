import Price147
import PriceWord

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19 Erdos151.GeneralLower.PaidDeletion.DirectBand Word
abbrev Row := CutRow × ℤ × ℤ
instance : Inhabited CutRow := ⟨⟨0,0,0,0,false⟩⟩
def domain (on : Bool) : List Row :=
  (interval 0 19).flatMap fun z =>
    (rows model147 on z).flatMap fun x =>
      (if on then labels x else [(0,0)]).map fun t => (x,t)

def size (on : Bool) := if on then 12376 else 8475
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem size_eq (on : Bool) : (domain on).length = size on := by
  cases on <;> decide +kernel

abbrev lane (on : Bool) (i : ℕ) := (domain on)[i]!
abbrev Column (on : Bool) (f : Row → ℤ) := V (size on) (fun i => f (lane on i))
def column (on : Bool) (f : Row → ℤ) (r x : ℤ)
    (hr : 2*r < B) (eq : encode f r (domain on) = some x) : Column on f :=
  load (size_eq on) f r x hr eq

theorem member {x : CutRow} {on : Bool} (v : ValidRow x) (h : x.live = on)
    {t : ℤ × ℤ} (ht : t ∈ (if on then labels x else [(0,0)])) :
    ∃ i < size on, lane on i = (x,t) := by
  obtain ⟨hz,hx⟩ := in_rows (p:=model147) v h
  have mem : (x,t) ∈ domain on :=
    List.mem_flatMap.mpr ⟨_,in_interval (Nat.zero_le _) hz,
      List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,ht,rfl⟩⟩⟩
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,by rwa [← size_eq], (getElem!_pos (domain on) i hi).trans e⟩

def lateC (r : ℤ) (y : Row) : ℤ :=
  let x := y.1
  max 0 (min x.excess ((r-1+2*(11-(x.h:ℤ)))/3))
def lateT (r : ℤ) (y : Row) : ℤ :=
  let x := y.1
  x.excess - min (max 0 ((3*x.excess+2*(x.b:ℤ)-22-r+3)/3)) (max 0 x.excess)

#print axioms member
end Erdos151.PriceCheck.Replay
