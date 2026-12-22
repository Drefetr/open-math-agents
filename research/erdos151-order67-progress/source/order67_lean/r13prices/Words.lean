import order67_lean.r13prices.R13Interface
namespace Erdos151.Order67.R13
open Exterior41

def token (w : Nat) := w / 1099511627776
def tokenOK (d t : Nat) : Prop :=
  other t ≤ 4 ∧ 2 ≤ common t ∧ common t ≤ min (d - 8) (other t) + 4

def WordOK (r : Rate) (d w : Nat) : Prop :=
  tokenOK d (token w) ∧ w % 68719476736 ≤ 4294967296 ∧
  (w / 68719476736) % 2 = common (token w) % 2 ∧
  ((w % 68719476736 : Nat) : Int) =
    1073741824 + C * (common (token w) : Int) + charge r d (token w)

def limit (d : Nat) : Nat := d * (1073741824 + 3 * 27834010) - 7426554

/-- A row uses at most twelve low fields, each at most 2^32.
Their sum therefore cannot carry into the parity bit at position 36. -/
private theorem combine_low {x y : Nat} (h : x % 68719476736 + y % 68719476736 < 68719476736) :
    (x+y) % 68719476736 = x % 68719476736 + y % 68719476736 ∧
    (x+y) / 68719476736 = x / 68719476736 + y / 68719476736 := by
  have low : (x+y) % 68719476736 = x % 68719476736 + y % 68719476736 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  exact ⟨low, by omega⟩

private theorem components {r : Rate} {d : Nat} {ws : List Nat} (hi : ws.length ≤ 12)
    (good : ∀ w ∈ ws, WordOK r d w) :
    ws.sum % 68719476736 ≤ ws.length * 4294967296 ∧
    (ws.sum / 68719476736) % 2 = ((ws.map token).map common).sum % 2 ∧
    ((ws.sum % 68719476736 : Nat) : Int) = 1073741824 * ws.length +
      C * links (ws.map token) + net r d (ws.map token) := by
  induction ws with
  | nil => simp [links, net, sumInt]
  | cons w ws ih =>
    rw [List.length_cons] at hi
    obtain ⟨_, b, p, e⟩ := good w (List.mem_cons_self ..)
    obtain ⟨bs, ps, es⟩ := ih (by omega) (fun x h => good x (List.mem_cons_of_mem _ h))
    obtain ⟨lo,hi'⟩ := combine_low (x := w) (y := ws.sum) (by omega)
    simp only [List.sum_cons, List.length_cons, List.map_cons, lo, hi', links, net, sumInt,
      Int.natCast_add, C] at es e ⊢
    exact ⟨by omega, by omega, by omega⟩

theorem sum_words {r : Rate} {d : Nat} {ws : List Nat} (lo : 8 ≤ d) (hi : d ≤ 12)
    (len : ws.length = d) (good : ∀ w ∈ ws, WordOK r d w)
    (test : ws.sum % 137438953472 ≤ limit d) :
    links (ws.map token) % 2 = 0 ∧
    A + C * (links (ws.map token) - 3 * (d : Int)) + net r d (ws.map token) ≤ 0 := by
  obtain ⟨_, p, e⟩ := components (len ▸ hi : ws.length ≤ 12) good
  unfold limit at test
  have small : ws.sum % 137438953472 < 68719476736 := by omega
  have l : ws.sum % 68719476736 = ws.sum % 137438953472 := by
    rw [← Nat.mod_mod_of_dvd ws.sum (show 68719476736 ∣ 137438953472 from ⟨2, rfl⟩)]
    exact Nat.mod_eq_of_lt small
  have h := Nat.mod_mul_right_div_self ws.sum 68719476736 2
  change ws.sum % 137438953472 / 68719476736 = _ at h
  rw [Nat.div_eq_of_lt small] at h
  constructor
  · unfold links
    omega
  · unfold A C
    unfold C at e
    omega

end Erdos151.Order67.R13
