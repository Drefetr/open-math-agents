import order67_lean.master.Pieces125
import order67_lean.master.CommonSpan125
import order67_lean.master.Tight124

/-! A lower bound on a box of labels and coordinate-wise tightening
when the required charge fails. No monotonicity of the price is used. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open Price124 (Vec)
open private transport from order67_lean.pathrank.SeedSlack
open private Price124.point from order67_lean.master.Tight124
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem span_le (f : Nat → Int) (a n i : Nat) (ha : a ≤ i) (hb : i ≤ a+n) :
    span f a n ≤ f i := by
  induction n with
  | zero => rw [span,show i = a by omega]
  | succ n ih =>
    rw [span]
    by_cases z : i = a+(n+1)
    · exact Int.le_trans (min_le_left _ _) (Int.le_of_eq (congrArg f z.symm))
    exact Int.le_trans (min_le_right _ _) (ih (by omega))

private theorem bounds (c : Chart Q x g m) (eight : MinEight Q) (top : ∀ i, degree Q i ≤ 12)
    (bad : neighbours Q (rate Q x) x < goal g)
    (l u : Vec g) (lo : ∀ i, 8+l i ≤ degree Q (c.f i))
    (hi : ∀ i, degree Q (c.f i) ≤ 8+u i) :
    0 < gap g m l u ∧ ∀ i, degree Q (c.f i) ≤ 8+narrow g m l u i := by
  let z : Vec g := fun i => degree Q (c.f i) - 8
  have d (i) : 8+z i = degree Q (c.f i) := by have := lo i; unfold z; omega
  have val (i) : field g m l u i (z i) ≤ rate Q x (c.f i) := by
    obtain ⟨left,right,light,nineEq⟩ := common_span eight c l u lo hi i
    simp only [field]
    apply Int.le_trans (span_le _ _ _ _ left (by omega))
    rw [c.size,d,light,nineEq]
    exact Int.le_refl _
  have h (i) : floorAt g m l u i ≤ (rate Q x ∘ c.f) i := by
    have := d i
    have := lo i
    have := hi i
    exact Int.le_trans (span_le _ _ _ (z i) (by omega) (by omega)) (val i)
  have b := Price124.point (List.finRange g.rows.length) h
  rw [transport c] at b
  constructor
  · unfold gap
    omega
  intro i
  let h' := b.2 i (List.mem_finRange i)
  have val' : field g m l u i (z i) < gap g m l u + floorAt g m l u i := by
    change _ + rate Q x (c.f i) ≤ _ at h'
    unfold gap
    have := val i
    omega
  have di := d i
  have := hi i
  have := top (c.f i)
  simp only [narrow]
  by_cases four : z i = 4
  · rw [four] at val'
    rw [if_pos (And.intro (show 4 ≤ u i by omega) val')]
    omega
  by_cases three : z i = 3
  · rw [three] at val'
    split
    · omega
    rw [if_pos (And.intro (show 3 ≤ u i by omega) val')]
    omega
  by_cases two : z i = 2
  · rw [two] at val'
    split
    · omega
    split
    · omega
    rw [if_pos (And.intro (show 2 ≤ u i by omega) val')]
    omega
  split_ifs <;> omega

theorem denied (g : Group) (m : Nat) (l u : Vec g) (n : Nat)
    (ok : confirm g m l u n = true) :
    badPaths g m l u = true ∨ badStar g m l u = true ∨ rare g m u = true := by
  unfold confirm at ok
  split at ok
  · exact .inl ok
  split at ok
  · exact .inr (.inl ok)
  split at ok
  · exact .inr (.inr ok)
  split at ok
  · rename_i h
    apply Or.inr
    apply Or.inl
    rw [badStar,Bool.or_eq_true]
    exact Or.inl (List.any_eq_true.mpr ⟨⟨n-4,h⟩,List.mem_finRange _,ok⟩)
  contradiction

theorem verified (c : Chart Q x g m) (eight : MinEight Q) (top : ∀ i, degree Q i ≤ 12)
    (bad : neighbours Q (rate Q x) x < goal g) (t : Tree) (l u : Vec g)
    (lo : ∀ i, 8+l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8+u i)
    (impossible : ∀ l' u' : Vec g, (∀ i, 8+l' i ≤ degree Q (c.f i)) →
      (∀ i, degree Q (c.f i) ≤ 8+u' i) →
      (badPaths g m l' u' = true ∨ badStar g m l' u' = true ∨ rare g m u' = true) → False)
    (ok : test g m l u t = true) : False := by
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
  | paid =>
    rw [test,decide_eq_true_eq] at ok
    exact Int.not_le_of_gt (bounds c eight top bad l u lo hi).1 ok
  | raw n =>
    rw [test] at ok
    exact impossible _ _ lo hi (denied _ _ _ _ n ok)
  | net n =>
    rw [test] at ok
    exact impossible _ _ lo (bounds c eight top bad l u lo hi).2 (denied _ _ _ _ n ok)

end Erdos151.Order67.Master.Price125
