import PairedModel

/-! A tag records a survivor's bare loss, whether it was live immediately
    before the final deletion, its marked adjacency to the last vertex
    when live, and its live marked excess at that time. -/
namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)

structure Label where
  loss : ℤ
  onSet : ℤ
  link : ℤ
  extra : ℤ
  deriving DecidableEq

/-- Remaining marked degree inside the initial support, excluding the last vertex. -/
def marked (x : CutRow) (d loss : ℤ) := d - x.r - 2*((x.b:ℤ)-loss)

def gap (x : CutRow) (d loss : ℤ) := max 0 (7 - marked x d loss)

/-- H is the peak translated by twice the score width. Before deleting z,
    the bare degree can only be higher than its final value. -/
def Valid (H : ℤ) (x : CutRow) (d : ℤ) (l : Label) : Prop :=
  0 ≤ l.loss ∧ (x.h:ℤ) ≤ (x.b:ℤ)-l.loss ∧
  0 ≤ marked x d l.loss ∧ marked x d l.loss + l.link ≤ x.q ∧
  ((l.onSet = 0 ∧ l.link = 0 ∧ l.extra = 0) ∨
    (l.onSet = 1 ∧ 0 ≤ l.link ∧ l.link ≤ 1 ∧ 0 ≤ l.extra ∧
      8+l.extra ≤ marked x d l.loss + l.link ∧ 3*l.extra+2*((x.b:ℤ)-l.loss) ≤ H))

instance (H : ℤ) (x : CutRow) (d : ℤ) (l : Label) : Decidable (Valid H x d l) := by
  unfold Valid; infer_instance

def possible (H : ℤ) (x : CutRow) (d : ℤ) : ℤ :=
  if d ≤ (x.m:ℤ) + min (2*(x.b:ℤ)) H then 1 else 0

def forced (H needs : ℤ) (x : CutRow) (d : ℤ) : ℤ :=
  if 2*((x.b:ℤ)-roundedGap x d) ≤ H ∧ needs ≤ marked x d (roundedGap x d)
  then 1 else 0

/-- Each crossing beyond the rounded minimum can buy at most one more
    eligible vertex. A marked contact to z can lower the threshold to seven. -/
theorem limits {H d : ℤ} {x : CutRow} {l : Label} (h : Valid H x d l) (q : x.q ≤ x.m) :
    l.onSet ≤ possible H x d ∧
    l.onSet + roundedGap x d ≤ forced H 7 x d + l.loss + gap x d l.loss ∧
    l.onSet + roundedGap x d ≤ forced H 8 x d + l.link + l.loss + gap x d l.loss := by
  unfold Valid at h
  have hr : (x.r:ℤ) = (x.m:ℤ) - x.q := by simp [CutRow.r,Nat.cast_sub q]
  have budget : roundedGap x d ≤ l.loss + gap x d l.loss := by
    unfold roundedGap bareGap gap marked
    omega
  have pos : 0 ≤ gap x d l.loss := le_max_left _ _
  refine ⟨?_,?_,?_⟩
  · unfold possible
    unfold marked at h
    split <;> omega
  · unfold forced
    unfold marked at *
    split <;> omega
  · unfold forced
    unfold marked at *
    split <;> omega

structure Rates where
  count : ℕ
  energy : ℕ
  contact : ℤ

def Rates.bonus (r : Rates) (p : Model) : ℤ :=
  (r.count:ℤ)*(p.q-1:ℕ) + (r.energy:ℤ)*p.beta

def Rates.final (r : Rates) (e : ℤ) := (r.energy:ℤ)*e + r.contact*(8+e)

def reward (a : Offer) (r : Rates) (x : CutRow) (d : ℤ) (l : Label) :=
  (r.count:ℤ)*l.onSet + (r.energy:ℤ)*l.extra - r.contact*l.link -
    (a.crossing:ℤ)*l.loss - 2*(a.b.paid:ℤ)*gap x d l.loss

/-- Aggregated conditions for a trial or for a weighted list of labelled pairs.
    D is one for a graph. E is the sum of the final excesses. -/
def Budget (p : Model) (D E X slack loss deficit live links extra : ℤ) : Prop :=
  loss = X ∧ 2*deficit ≤ slack ∧ D*(p.q-1:ℕ) ≤ live ∧
  links = 8*D+E ∧ D*p.beta ≤ extra+E

theorem payment {p : Model} {D E X slack loss deficit live links extra : ℤ}
    (h : Budget p D E X slack loss deficit live links extra) (a : Offer) (r : Rates) :
    D*r.bonus p ≤ (r.count:ℤ)*live + (r.energy:ℤ)*extra - r.contact*links -
        (a.crossing:ℤ)*loss - 2*(a.b.paid:ℤ)*deficit +
      ((r.energy:ℤ)*E + r.contact*(8*D+E)) + (a.crossing:ℤ)*X + (a.b.paid:ℤ)*slack := by
  obtain ⟨rfl,deficit,live,rfl,energy⟩ := h
  unfold Rates.bonus
  linarith only [mul_le_mul_of_nonneg_left deficit (Int.natCast_nonneg a.b.paid),
    mul_le_mul_of_nonneg_left live (Int.natCast_nonneg r.count),
    mul_le_mul_of_nonneg_left energy (Int.natCast_nonneg r.energy)]

/-- The three variable terms of a live price. Applications must prove
    the bonus is funded on graph data before using the terminal estimate. -/
structure Rule where
  gain : Label → ℤ
  final : ℤ → ℤ
  bonus : Model → ℤ

def Rule.reward (r : Rule) (a : Offer) (x : CutRow) (d : ℤ) (l : Label) :=
  r.gain l - (a.crossing:ℤ)*l.loss - 2*(a.b.paid:ℤ)*gap x d l.loss

def Rates.rule (r : Rates) : Rule :=
  ⟨fun l => (r.count:ℤ)*l.onSet + (r.energy:ℤ)*l.extra - r.contact*l.link,
    r.final, r.bonus⟩

structure Priced (p : Model) (a : Offer) (r : Rule) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  off : ∀ x, p.valid x → x.live = false → p.host a.b s x ≤ l.idle
  stay : ∀ x, p.valid x → x.live = true → p.stay a.b m x + a.cost x ≤ l.stay
  pre : ∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → pick p a m x true e B ≤ l.pre
  last : ∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m →
    pick p a m x false e B + r.final e ≤ l.last
  idle : ∀ d : ℕ, d ≤ p.C → p.line a.b k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ p.C → j ≤ p.C → (i:ℤ)+j ≤ x.width →
    ∀ u, Valid (m+2*p.width) x ((i:ℤ)+j) u →
    p.line a.b k true i + p.line a.b k true j + r.reward a x ((i:ℤ)+j) u ≤
      2*l.d1 + a.cost x
  strict : p.total l s k < p.target a.b s k m + r.bonus p

abbrev Fits (p : Model) (a : Offer) (r : Rates) (s k : ℕ) (m : ℤ) (l : Bounds) :=
  Priced p a r.rule s k m l

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a r l, Fits p a r s k m l

/-- At zero live rates the actual loss and deficit pay every old penalty. -/
theorem lift {p : Model} {a : Offer} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Paired.Fits p a s k m l) : Fits p a ⟨0,0,0⟩ s k m l := by
  refine ⟨h.off,h.stay,h.pre,?_,h.idle,?_,?_⟩
  · intros; simp only [Rates.rule,Rates.final,Nat.cast_zero,zero_mul,add_zero]; apply h.last <;> assumption
  · intro x on i j hi hj w u valid
    have bound := h.pair x on i j hi hj w
    have nn := valid.1
    have fg : 2*bareGap x ((i:ℤ)+j) ≤ 2*gap x ((i:ℤ)+j) u.loss - 2*0 + 4*u.loss := by
      unfold bareGap gap marked
      omega
    have pay := fund h.funded (R:=0) (by unfold gap; omega) nn fg
    simp only [Rule.reward,Rates.rule,Nat.cast_zero,zero_mul,zero_add,sub_zero,zero_sub]
    linarith only [pay,bound]
  · simpa [Rates.rule,Rates.bonus] using h.strict

#print axioms limits
#print axioms payment
#print axioms lift
end Erdos151.PriceCheck.Paired.Live
