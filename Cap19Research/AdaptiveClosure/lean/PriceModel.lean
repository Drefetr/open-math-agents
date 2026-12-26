import Bid147

/- Arithmetic interface only. The graph theorem must supply the host bill,
   child floor, witness hypotheses and peak interval at the chosen parameters. -/
namespace Erdos151.PriceCheck
open Erdos151.Cap19
open Erdos151.GeneralLower.PaidDeletion.DirectBand

structure Model where
  C : ℕ
  n : ℕ
  q : ℕ
  beta : ℤ
  host : Bid → ℕ → CutRow → ℤ
  child : ℕ → ℤ

namespace Model
def width (p : Model) : ℤ := (p.C : ℤ) - 8
def lo (p : Model) : ℤ := 3 - 2 * p.width
def hi (p : Model) : ℤ := p.width
def base (p : Model) (k : ℕ) : ℤ := p.beta + 8 * (k : ℤ)
def loss (p : Model) (s k : ℕ) : ℤ :=
  let gap := s - p.q - k
  p.width * ((gap / 11 : ℕ) : ℤ) +
    max 0 ((p.C : ℤ) - p.beta) * ((gap / (p.q - 1) : ℕ) : ℤ)

def valid (p : Model) (x : CutRow) : Prop :=
  x.m ≠ 1 ∧ x.d ≤ p.C ∧ x.a ≤ x.b ∧ x.q ≤ x.m ∧ (x.live = true → 8 ≤ x.q)

def height (p : Model) (e B : ℤ) : ℤ := 3*e + 2*B - 2*p.width

def cut (p : Model) (j : Slice) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  if pre && decide (j.r ≤ p.height e B) then j.value m 8 (8 + (x.a : ℤ)) 0
  else
    let c := max 0 (min x.excess ((j.r - 1 + 2*(p.width - (x.h : ℤ)))/3))
    let w := min (max 0 ((3*x.excess + 2*(x.b : ℤ) - 2*p.width - j.r + 3)/3))
      (max 0 x.excess)
    j.value m c (x.excess - w) (if pre then 2*e else 0)

def stay (p : Model) (b : Bid) (m : ℤ) (x : CutRow) : ℤ :=
  p.host b 0 x + (if 2*(x.h : ℤ) ≤ m + 2*p.width then (b.reserve : ℤ) else 0) +
    (b.cuts.map fun j => p.cut j m x false 0 0).sum

def pick (p : Model) (b : Bid) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  p.host b 0 x - b.inactive*(2*(x.h : ℤ) + x.r) - (b.paid : ℤ)*(16 + 2*e + 4*B) -
    (if pre then (b.energy : ℤ)*(2*e) else 0) +
    (b.cuts.map fun j => p.cut j m x pre e B).sum

def line (p : Model) (b : Bid) (k : ℕ) (tag : Bool) (d : ℕ) : ℤ :=
  let N := p.n - 1 - k
  let z := (N : ℤ)*d - 2*((d : ℤ)*d + p.child (N - d - 1))
  (b.z : ℤ)*z - (b.paid : ℤ)*d - (if tag then 0 else b.inactive*(d : ℤ))

def target (p : Model) (b : Bid) (s k : ℕ) (m : ℤ) : ℤ :=
  (b.f : ℤ)*(3*p.base k) + (b.root : ℤ)*p.base k +
    (b.energy : ℤ)*(p.base k - p.loss s k) + (b.reserve : ℤ)*((p.q - 1 : ℕ) : ℤ) +
    (b.cuts.map fun j => j.value m (p.base k) (p.base k) (p.loss s k)).sum

def total (p : Model) (l : Bounds) (s k : ℕ) : ℤ :=
  ((s - (k+1) : ℕ) : ℤ)*l.stay + (k : ℤ)*l.pre + l.last +
    ((p.n - s : ℕ) : ℤ)*l.idle + 2*((p.n - s : ℕ) : ℤ)*l.d0 +
    2*((s - (k+1) : ℕ) : ℤ)*l.d1

def Fits (p : Model) (b : Bid) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop :=
  (∀ x, p.valid x → x.live = false → p.host b s x ≤ l.idle) ∧
  (∀ x, p.valid x → x.live = true → p.stay b m x ≤ l.stay) ∧
  (∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h : ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → p.pick b m x true e B ≤ l.pre) ∧
  (∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h : ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m → p.pick b m x false e B ≤ l.last) ∧
  (∀ d : ℕ, d ≤ p.C → p.line b k false d ≤ l.d0) ∧
  (∀ d : ℕ, d ≤ p.C → p.line b k true d ≤ l.d1) ∧
  p.total l s k < p.target b s k m

def Covered (p : Model) : Prop :=
  ∀ s k : ℕ, p.q + k ≤ s → s ≤ p.n → ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi →
    ∃ b : Bid, ∃ l : Bounds, p.Fits b s k m l
end Model

def interval (l u : ℕ) : List ℕ :=
  (List.range (u + 1 - l)).map fun i => l+i

theorem in_interval {l u i : ℕ} (a : l ≤ i) (b : i ≤ u) : i ∈ interval l u := by
  unfold interval
  exact List.mem_map.mpr ⟨i-l, List.mem_range.mpr (by omega), by omega⟩

def signed (l u : ℤ) : List ℤ :=
  (List.range (u - l + 1).toNat).map fun (i : ℕ) => l + (i : ℤ)

theorem in_signed {l u i : ℤ} (a : l ≤ i) (b : i ≤ u) : i ∈ signed l u := by
  unfold signed
  exact List.mem_map.mpr ⟨(i-l).toNat, List.mem_range.mpr (by omega), by omega⟩

def rows (p : Model) (live : Bool) (z : ℕ) : List CutRow :=
  if z = 1 then [] else
    (interval 0 (p.C-z)).flatMap fun b =>
      (interval 0 b).flatMap fun a =>
        (interval (if live then 8 else 0) z).map fun w => ⟨z,b,a,w,live⟩

theorem in_rows {p : Model} {x : CutRow} {t : Bool} (v : p.valid x) (h : x.live = t) :
    x.m ≤ p.C ∧ x ∈ rows p t x.m := by
  subst t
  rcases x with ⟨z,b,a,w,l⟩
  obtain ⟨ne,d,ab,wz,on⟩ := v
  change z ≠ 1 at ne
  change z+b ≤ p.C at d
  change a ≤ b at ab
  change w ≤ z at wz
  change l = true → 8 ≤ w at on
  change z ≤ p.C ∧ (⟨z,b,a,w,l⟩ : CutRow) ∈ rows p l z
  refine ⟨by omega, ?_⟩
  rw [rows, if_neg ne]
  refine List.mem_flatMap.mpr ⟨b, in_interval (Nat.zero_le _) (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨a, in_interval (Nat.zero_le _) ab, ?_⟩
  refine List.mem_map.mpr ⟨w, in_interval ?_ wz, rfl⟩
  cases l with
  | false => exact Nat.zero_le _
  | true => exact on rfl

def labels (x : CutRow) : List (ℤ × ℤ) :=
  (signed 0 x.excess).flatMap fun e =>
    (signed (x.h : ℤ) (x.b : ℤ)).map fun B => (e,B)

theorem in_labels {x : CutRow} {e B : ℤ} (he : 0 ≤ e) (hx : e ≤ x.excess)
    (lh : (x.h : ℤ) ≤ B) (ub : B ≤ x.b) : (e,B) ∈ labels x := by
  unfold labels
  exact List.mem_flatMap.mpr ⟨e, in_signed he hx, List.mem_map.mpr ⟨B,in_signed lh ub,rfl⟩⟩

theorem label_bounds {x : CutRow} {t : ℤ × ℤ} (ht : t ∈ labels x) :
    0 ≤ t.1 ∧ (x.h : ℤ) ≤ t.2 := by
  unfold labels at ht
  obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp ht
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
  unfold signed at he hB
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hB
  change 0 ≤ 0 + (i : ℤ) ∧ (x.h : ℤ) ≤ (x.h : ℤ) + (j : ℤ)
  omega

/-- A terminal pick at the smallest current degrees dominates any eligible pick.
    When pre is false the cut terms ignore both current degrees. -/
theorem Model.last_le_anchor (p : Model) (b : Bid) (m : ℤ) (x : CutRow)
    {e B : ℤ} (he : 0 ≤ e) (hB : (x.h : ℤ) ≤ B) :
    p.pick b m x false e B ≤ p.pick b m x false 0 x.h := by
  have cost : (b.paid : ℤ)*(16 + 2*0 + 4*(x.h : ℤ)) ≤
      (b.paid : ℤ)*(16 + 2*e + 4*B) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  let v := p.host b 0 x - b.inactive*(2*(x.h : ℤ) + x.r)
  let c := (b.cuts.map fun j => p.cut j m x false 0 0).sum
  change v - (b.paid : ℤ)*(16 + 2*e + 4*B) - 0 + c ≤
         v - (b.paid : ℤ)*(16 + 2*0 + 4*(x.h : ℤ)) - 0 + c
  omega

#print axioms Model.last_le_anchor
end Erdos151.PriceCheck
