import order67_lean.private41.Private41

/-! A shorter route to the edge bound. At order 26 parity allows the
slope 12 estimate. Slope 11 already gives 124, with no outstanding tests. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {Q G F : Host} {v : V} {A Y W : Set67} {D : V → Set67} {j : Nat}

theorem budgetTen (f : Family F A W D) (a : count A = 10) :
    budget A D ≤ 30 + count (tier A D 4) := by
  have upper : budget A D ≤ (count A : Int) * 3 + count (tier A D 4) := by
    rw [← total_keep,← indicator (tier A D 4),← total_add]
    unfold budget over
    apply total_le
    intro x
    by_cases ax : A x
    · have := f.size x ax
      simp only [keep,tier,ax,true_and,if_true]
      split <;> omega
    · simp [keep,ax,tier]
  rw [a] at upper
  exact upper

theorem seven32 (f : Family F A W D) (a : count A = 10) (z : count W = 7) :
    budget A D ≤ 32 := by
  have h := shapeLimit (w := 0) (c := 2) f a (by decide) z excludeThree7 (by decide)
  simp only [Nat.reduceAdd] at h
  have := budgetTen f a
  omega

theorem six34 (test : Excludes 10 6 3 [(5,5)])
    (f : Family F A W D) (a : count A = 10) (z : count W = 6) :
    budget A D ≤ 34 := by
  have h := shapeLimit (w := 0) (c := 4) f a (by decide) z test (by decide)
  simp only [Nat.reduceAdd] at h
  have := budgetTen f a
  omega

theorem Packing.coverage (p : Packing G F (Q.adj v) Y W j) (n : count Y = 41) :
    max (41 - (count W : Int)) (2*(41 - (count W : Int)) - budget (Q.adj v) (bareGroup G (Q.adj v) Y))
      ≤ clipped G Q Y v := by
  have size : count Y + j = count W + reached G Q Y v := p.size
  have bound := clip_lower (G := G) (Q := Q) (Y := Y) (v := v) p.split p.half p.groups
  dsimp only at bound
  omega

private theorem ten_price {z : Nat} {B c s : Int}
    (cov : max (41 - (z : Int)) (2 * (41 - (z : Int)) - B) ≤ c)
    (top : c ≤ 5 * (10 : Int) - s)
    (small : z ≤ 8) (e : z = 8 → B ≤ 24) (r : z = 7 → B ≤ 32)
    (six : Excludes 10 6 3 [(5,5)] → z = 6 → B ≤ 34) :
    s ≤ 15 ∧ (Excludes 10 6 3 [(5,5)] → s ≤ 14) := by
  refine ⟨by omega,fun test => ?_⟩
  have := six test
  omega

private theorem small_price {d : Nat} {s : Int}
    (lo : 8 ≤ d) (hi : d ≤ 12)
    (a : d = 8 → s ≤ 16) (b : d = 9 → s ≤ 15)
    (c : d = 10 → s ≤ 15 ∧ (Excludes 10 6 3 [(5,5)] → s ≤ 14))
    (e : d = 11 → s ≤ 12) (f : d = 12 → s ≤ 4) :
    11 * ((d : Int) - 8 * 1) - 17 ≤ (d : Int) * ((d : Int) - 8 * 1) - s ∧
    (Excludes 10 6 3 [(5,5)] →
      12 * ((d : Int) - 8 * 1) - 18 ≤ (d : Int) * ((d : Int) - 8 * 1) - s) := by
  rcases (show d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 by omega) with rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · exact ⟨by have := (c rfl).1; omega,fun t => by have := (c rfl).2 t; omega⟩
  · omega
  · omega

private theorem nine_price {z : Nat} {B c s : Int}
    (cov : max (41 - (z : Int)) (2 * (41 - (z : Int)) - B) ≤ c)
    (top : c ≤ 5 * (9 : Int) - s)
    (small : z ≤ 13) (e : z = 13 → B ≤ 18) (r : z = 12 → B ≤ 26) : s ≤ 15 := by omega

/-- The only possible violation of the slope-12 price has degree 10,
six base positions and five or more groups of four. -/
theorem prices (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (n : count Y = 41)
    {c : Paint} {good : Good (inherited G Y) c}
    (ok : ComparisonOK G Y (comparison G Y c good)) (hv : support Q v) :
    11 * weight Q v - 17 ≤ (degree Q v : Int) * weight Q v - excess Q v ∧
    (Excludes 10 6 3 [(5,5)] →
      12 * weight Q v - 18 ≤ (degree Q v : Int) * weight Q v - excess Q v) := by
  have d8 := minimum h4 w v hv
  have top := capacity h4 cap w sub v
  simp only [weight,keep,if_pos hv]
  obtain ⟨W,j,p⟩ := packRoot h4 cap w sub ok (anchor_safe h4 w v)
  have cov := p.coverage n
  obtain ⟨e,r,t,_⟩ := baseLimits p.family
  have hi (d : 11 ≤ degree Q v) :=
    root_caps h4 cap w (minimum h4 w) sub hv (upperRow h4 cap w sub n ok d)
  apply small_price d8
  · by_cases l : 11 ≤ degree Q v
    · exact (hi l).range.2
    · omega
  · intro a
    rw [a] at top
    have := e a
    omega
  · intro a
    rw [a] at top
    exact nine_price cov top (r a) (thirteen p.family a) (nine12 p.family a)
  · intro a
    rw [a] at top
    exact ten_price cov top (t a) (ten8_bound p.family a)
      (seven32 p.family a) (fun test => six34 test p.family a)
  · intro a
    exact ((hi (by omega)).eleven a).1
  · intro a
    exact (hi (by omega)).twelve a

theorem transport_price {k b : Int}
    (price : ∀ v, support Q v →
      k * weight Q v - b ≤ (degree Q v : Int) * weight Q v - excess Q v) :
    k * (2 * edges Q - 8 * (order Q : Int)) ≤ (order Q : Int) * b := by
  have h : total (fun v => k * weight Q v - keep (support Q v) b) ≤
      total (fun v => (degree Q v : Int) * weight Q v - excess Q v) := by
    apply total_le
    intro v
    by_cases hv : support Q v
    · simpa only [keep,if_pos hv] using price v hv
    · have off (x) : ¬ Q.adj v x := fun e => hv ⟨x,e⟩
      simp [excess,neighbours,weight,keep,off,hv,isolated hv]
  unfold excess at h
  rw [total_sub,total_sub,total_mul,total_keep,sum_weight,balance,twice_edges] at h
  change k * (2 * edges Q - 8 * (order Q : Int)) - (order Q : Int) * b ≤ _ at h
  omega

theorem edge124 (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (small : order Q ≤ 26) : edges Q ≤ 124 := by
  obtain ⟨_,sub,n,_,_,good⟩ := exterior h4 cap (room_of_30 h4 h) w small
  have := transport_price (Q := Q) (k := 11) (b := 17)
    (fun _ hv => (prices h4 cap w sub n (comparison_ok good) hv).1)
  omega

theorem edge123_of_noFive (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (test : Excludes 10 6 3 [(5,5)]) (w : Witness G Q) (small : order Q ≤ 26) :
    edges Q ≤ 123 := by
  obtain ⟨_,sub,n,_,_,good⟩ := exterior h4 cap (room_of_30 h4 h) w small
  have := transport_price (Q := Q) (k := 12) (b := 18)
    (fun _ hv => (prices h4 cap w sub n (comparison_ok good) hv).2 test)
  omega

end Erdos151.Order67.Private41
