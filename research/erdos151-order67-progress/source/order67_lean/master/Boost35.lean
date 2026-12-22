import order67_lean.master.SecRows

/-! A lower bound of 1326 on width improves the debit for every
mixed high. Only the vertex part of the price test changes. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across
open scoped Classical
local notation "sumV" => Exterior41.total

open private exact_pure from order67_lean.master.SecRows

theorem sum_boost35 {G : Host} (k : K4Free G) (cap : Cap G) (tables : ShortTables)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (top : supportSize G ≤ 37) {r : V → Nat} (L : Links G r)
    (fees : ∀ n, ComparisonFloors.Floor 12 n (ComparisonFloors.val Selection32.reduced12 n))
    {H : Nat} (sz : Reduction.highCount G = H) (z : AcrossRates)
    (hi : exc (J G) ≤ z.top ∧ z.top ≤ 32) (width : 1326 ≤ Selection.width G) :
    0 ≤ sumV (fun v => baseSec H z.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) 1326) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))) := by
  apply Int.le_trans (exact_pure k cap tables fl ex top L fees sz z hi)
  apply Int.add_le_add_right
  apply Exterior41.total_le
  intro v
  unfold baseSec
  split
  · split <;> omega
  exact Int.le_refl _

def boost35Bill (c : Book) (z : AcrossRates) (q : Nat) (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a + (q : Int) * baseSec c.H z.top p d r a 1326

def boost35Test (c : Book) (a : AcrossRates) (q : Nat) (p : Key) : Bool :=
  test (loose c) p &&
  (groups.all fun y => decide (compatible p y = true →
    bareEnd c p y + bareEnd c y p + (q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare)) &&
  (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        ((p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          boost35Bill c a q p dk.1 dk.2 u y ≤ c.f.vertex)))

structure Boost35Checked (c : Book) (a : AcrossRates) (q : Nat) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + (q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + boost35Bill c a q p dk.1 dk.2 u y ≤ c.f.vertex

theorem boost35_of_test {c : Book} {a : AcrossRates} {q : Nat}
    (h : groups.all (boost35Test c a q) = true) : Boost35Checked c a q := by
  simp only [boost35Test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

theorem boost35_price {G : Host} {r : V → Nat} {c : Book} {a : AcrossRates} {q : Nat}
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : Reduction.highCount G = c.H) (L : Links G r) (h : Inputs L) (b : Boost35Checked c a q)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (pure : 0 ≤ sumV (fun v => baseSec c.H a.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v) 1326) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    boost35Bill c a q (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
  have p := profile_of_contacts k cap L h.floors h.retention h.eleven h.twelve h.five
  refine weighted_lift (c := c) (n := 10^16) (m := c.f.bare) (l := c.f.mark)
    k cap H L h b.checks bonus ?_ ?_ ok cut
  · intro v
    obtain ⟨group,variant⟩ := listed k cap p v
    obtain ⟨hr,ha,h8⟩ := across_domain k cap v
    refine b.vertex _ group _ variant (legal_occurs k stop p v) _ _ hr ha h8 ?_
    intro db
    change Reduction.bareDegree G v = 13 at db
    have := degree_le k cap v
    have := degree_split G v
    exact fourLow k cap stop v (by omega) db
  · have x := mixed_bare_bound k cap p c q b.pair
    have y : sumV (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := loose c) k cap p b.checks
    have u := Int.mul_nonneg (Int.natCast_nonneg q) pure
    rw [Int.mul_add] at u
    simp only [bonus,boost35Bill,total_add,total_mul]
    unfold atBare
    omega

end Erdos151.Order67.Master
