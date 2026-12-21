import order67_lean.master.Test124

/-! A bad total transfer puts an upper bound on each individual
price, since all the other prices are at least their interval minima. -/
namespace Erdos151.Order67.Master.Price124
open Reduction Exterior41 PathRank
open private transport fast_eq from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem mono_step {a p h w : Nat} (d : a = 8 ∨ a = 9) (small : w < 4) :
    bill a (8+w) p h ≤ bill a (8+(w+1)) p h := by
  have pb : 0 ≤ pair p h ∧ pair p h ≤ 5 := by
    unfold pair
    split_ifs <;> omega
  have opts : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases d with rfl|rfl <;> rcases opts with rfl|rfl|rfl|rfl <;>
    simp [bill] <;> omega

private theorem mono (m : Nat) (d : g.rows.length = 8 ∨ g.rows.length = 9)
    (i : Fin g.rows.length) {x y : Nat} (le : x ≤ y) (top : y ≤ 4) :
    fee g m i x ≤ fee g m i y := by
  induction y with
  | zero =>
    rw [show x = 0 by omega]
  | succ y ih =>
    by_cases e : x = y+1
    · rw [e]
    exact Int.le_trans (ih (by omega) (by omega)) (mono_step d (by omega))

private theorem point {n : Nat} (s : List (Fin n)) {p r : Fin n → Int}
    (h : ∀ i, p i ≤ r i) :
    (s.map p).sum ≤ (s.map r).sum ∧ ∀ i ∈ s,
      (s.map p).sum + r i ≤ (s.map r).sum + p i := by
  induction s with
  | nil => simp
  | cons j s ih =>
    simp only [List.map_cons,List.sum_cons]
    have := h j
    refine ⟨by omega,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · omega
    have := ih.2 i mem
    omega

theorem verified (c : Chart Q x g m) (eight : MinEight Q) (top : ∀ i, degree Q i ≤ 12)
    (d : degree Q x ≤ 9) (sx : support Q x)
    (bad : neighbours Q (rate Q x) x < target g) (t : Tree) (l u : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (impossible : ∀ l' u' : Vec g, (∀ i, 8+l' i ≤ degree Q (c.f i)) →
      (∀ i, degree Q (c.f i) ≤ 8+u' i) →
      (accept g m l' u' = true ∨ badPaths g m l' u' = true) → False)
    (ok : test g m l u t = true) : False := by
  have sz : g.rows.length = 8 ∨ g.rows.length = 9 := by
    have := eight x sx
    have := c.size
    omega
  induction t generalizing l u with
  | fork j n a b ia ib =>
    rw [test,Bool.and_eq_true] at ok
    by_cases side : ∀ i : Fin g.rows.length, i.val = j → degree Q (c.f i) ≤ 8+n
    · apply ia l _ lo _ ok.1
      intro i
      have := hi i
      split
      · rename_i e
        have := side i e
        omega
      omega
    apply ib _ u _ hi ok.2
    intro i
    have := lo i
    split
    · rename_i e
      have bound : ¬ degree Q (c.f i) ≤ 8+n := by
        intro y
        apply side
        intro k h
        have : k = i := Fin.ext (h.trans e.symm)
        exact this.symm ▸ y
      omega
    omega
  | leaf =>
    let w : Vec g := fun i => degree Q (c.f i)-8
    have val (i) : fee g m i (w i) = rate Q x (c.f i) := by
      have eq : 8+w i = degree Q (c.f i) := by have := lo i; unfold w; omega
      rw [fee,eq,pdeg,hdeg,fast_eq,fast_eq,c.codegree,c.commonHeavy eight,rate]
      rw [← c.size]
    have up (i) : w i ≤ 4 := by have := top (c.f i); unfold w; omega
    have fl (i) : l i ≤ w i := by have := lo i; unfold w; omega
    have h (i) : fee g m i (l i) ≤ (rate Q x ∘ c.f) i :=
      (mono m sz i (fl i) (up i)).trans (Int.le_of_eq (val i))
    have b := point (List.finRange g.rows.length) h
    rw [transport c] at b
    change due g m l ≤ neighbours Q (rate Q x) x ∧ ∀ i ∈ List.finRange g.rows.length,
      due g m l + rate Q x (c.f i) ≤ neighbours Q (rate Q x) x + fee g m i (l i) at b
    simp only [test,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with paid|ok
    · omega
    apply impossible l _ lo _ ok
    intro i
    have v := b.2 i (List.mem_finRange i)
    rw [← val] at v
    have fit (j) (le : j ≤ w i) :
        fee g m i j < target g - due g m l + fee g m i (l i) := by
      have := mono m sz i le (up i)
      omega
    have eq : 8+w i = degree Q (c.f i) := by have := lo i; unfold w; omega
    have := up i
    have := hi i
    simp only [tighten]
    by_cases four : 4 ≤ w i
    · rw [if_pos (fit 4 four)]
      omega
    by_cases three : 3 ≤ w i
    · split
      · omega
      rw [if_pos (fit 3 three)]
      omega
    by_cases two : 2 ≤ w i
    · split
      · omega
      split
      · omega
      rw [if_pos (fit 2 two)]
      omega
    split_ifs <;> omega

end Erdos151.Order67.Master.Price124
