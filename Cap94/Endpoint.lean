import Cap94.TaggedGraph
import Cap94.Inside
import General94Walk

/-!
# Terminal comparison on the profiled walk at order 94

The same tagged set on the two sides records both its incident
degree sum and its internal mass. Keeping the two quantities separate
allows a positive price on bare edges internal to the initial support.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand.At94

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {p a : ℤ}


open Order27

def layer (k : ℕ) := (Tagged.tree k).root

theorem layer_signs (short : k ≤ 8) :
    0 ≤ (layer k).rate.p ∧ 0 ≤ (layer k).rate.c ∧ 0 ≤ (layer k).rate.t := by
  interval_cases k <;> decide +kernel

def base (l : Tagged.Layer) (s k : ℕ) : ℤ :=
  let u := l.rate
  4*((l.get (93-k)).z+u.b*((s : ℤ)-(k+1))) -
    2*u.c*(22*(s : ℤ)-8*(k+1)) - 2*u.t*(8*(s : ℤ)-16*(k+1))

/- Each terminal side is priced separately, keeping the credit of
the actual walk nonnegative. -/
set_option maxHeartbeats 1200000 in
theorem terminal {l : Tagged.Layer} (free : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Walk G (k+1) P p a) {c} (ok : GoodColouring (restrict (markedGraph G) P) c)
    (size : P.card = 93-k)
    (signs : 0 ≤ l.rate.p ∧ 0 ≤ l.rate.c ∧ 0 ≤ l.rate.t)
    (one : ∀ b, Tagged.Holds l (side (untrimmed ok) b) P (P ∩ activeSet G)) :
    base l (supportSize G) k + (l.rate.p+l.rate.c)*p ≤
      l.rate.p*graphWidth G + 4*l.rate.t*activeBare G +
      2*(l.rate.t-l.rate.c)*exc (J G) := by
  obtain ⟨hp,hc,ht⟩ := signs
  have inc : P ∩ activeSet G ⊆ P := inter_subset_left
  obtain ⟨count,load⟩ := walk_active_load free cap w
  have card : ((P ∩ activeSet G).card : ℤ) = (supportSize G : ℤ)-(k+1) := by omega
  have both := add_le_add (one false) (one true)
  rw [size,card,supported_mass (F := side (untrimmed ok) false) (fun {_ _} e => e.2),
    supported_mass (F := side (untrimmed ok) true) (fun {_ _} e => e.2)] at both
  have x := mul_le_mul_of_nonneg_left (degree_split (untrimmed ok) inc).le hc
  have y := mul_le_mul_of_nonneg_left (inside_split (untrimmed ok) inc).le ht
  have dc := mul_le_mul_of_nonneg_left load hc
  have dt := mul_le_mul_of_nonneg_left (walk_internal free w) ht
  have credit := mul_nonneg hp (accounting w).2.2.1
  rw [raw_terminal_width w ok]
  dsimp only [base]
  push_cast at dt dc
  linarith only [both,x,y,dc,dt,credit]

structure Offer where
  width : ℤ
  reserve : ℤ
  internal : ℤ
  energy : ℤ
  target : ℤ

def offerAt (l : Tagged.Layer) (s k : ℕ) : Offer :=
  let u := l.rate
  let h := 24+(k : ℤ)
  let j := (k : ℤ)+1
  ⟨h*u.p, 2*j*(u.p+u.c), 4*h*u.t, 2*h*(u.t-u.c),
    h*(base l s k+44*j*(u.p+u.c)) + (u.p+u.c)*bonus 24 (excessAt (s-k)) k⟩

def offer (s k : ℕ) := offerAt (layer k) s k

theorem combine {l : Tagged.Layer}
    (hp : 0 ≤ l.rate.p+l.rate.c)
    (cmp : base l (supportSize G) k + (l.rate.p+l.rate.c)*p ≤
      l.rate.p*graphWidth G + 4*l.rate.t*activeBare G +
      2*(l.rate.t-l.rate.c)*exc (J G))
    (price : bonus 24 (excessAt (supportSize G-k)) k ≤ (24+(k : ℤ))*(p-44*(k+1)) +
        2*(k+1)*reserve 15 G univ) :
    let u := offerAt l (supportSize G) k
    u.target ≤ u.width*graphWidth G + u.reserve*reserve 15 G univ +
      u.internal*activeBare G + u.energy*exc (J G) := by
  dsimp only [offerAt]
  have h := mul_le_mul_of_nonneg_left cmp (by omega : 0 ≤ 24+(k : ℤ))
  linarith only [h,mul_le_mul_of_nonneg_left price hp]

theorem lower {G : SimpleGraph (Fin 94)} {P : Finset (Fin 94)}
    (free : G.CliqueFree 4) (cap : graphCap G 15) (short : k ≤ 8)
    (w : Walk G (k+1) P p a) (good : GraphColourable (restrict (markedGraph G) P))
    (price : bonus 24 (excessAt (supportSize G-k)) k ≤ (24+(k : ℤ))*(p-44*(k+1)) +
        2*(k+1)*reserve 15 G univ) :
    let u := offer (supportSize G) k
    u.target ≤ u.width*graphWidth G + u.reserve*reserve 15 G univ +
      u.internal*activeBare G + u.energy*exc (J G) := by
  obtain ⟨c,ok⟩ := good
  have size : P.card = 93-k := by have := (accounting w).1; omega
  have signs := layer_signs short
  have one (b : Bool) := Tagged.comparison_94 short (side_triangleFree (untrimmed ok) b)
    size (side_cap_of (untrimmed ok) b cap) (show P ∩ activeSet G ⊆ P from inter_subset_left)
  exact combine (add_nonneg signs.1 signs.2.1) (terminal free cap w ok size signs one) price

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand.At94
