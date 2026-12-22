import order67_lean.master.ThinBare
import order67_lean.master.FourLow
import order67_lean.master.Exclude32

/-! Price all remaining thin cases with a common bound on mixed bare
incidences and the four-low filter at every bare degree thirteen. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across
open scoped Classical
local notation "sumV" => Exterior41.total

def thinBill (c : Book) (z : AcrossRates) (q : Nat) (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a + (q : Int) * pureRoot c.H z.top p d r a

def thinTest (c : Book) (a : AcrossRates) (q : Nat) (p : Key) : Bool :=
  test (loose c) p &&
  (groups.all fun y => decide (compatible p y = true →
    bareEnd c p y + bareEnd c y p + (q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare)) &&
  (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        ((p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          thinBill c a q p dk.1 dk.2 u y ≤ c.f.vertex)))

structure ThinChecked (c : Book) (a : AcrossRates) (q : Nat) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + (q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + thinBill c a q p dk.1 dk.2 u y ≤ c.f.vertex

theorem thin_of_test {c : Book} {a : AcrossRates} {q : Nat}
    (h : groups.all (thinTest c a q) = true) : ThinChecked c a q := by
  simp only [thinTest,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

theorem thin_price {G : Host} {r : V → Nat} {c : Book} {a : AcrossRates} {q : Nat}
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (H : Reduction.highCount G = c.H) (L : Links G r) (h : Inputs L) (b : ThinChecked c a q)
    (ok : PrivOK c) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      acrossBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (pure : 0 ≤ sumV (fun v => pureRoot c.H a.top (key G v) (degree G v)
      (Selection.r G v) (Selection.a G v)) +
      sumV (fun v => sumV (fun w => keep (Reduction.Bare G v w) (mixedEdge (key G v) (key G w)))))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut) :
    scale * (wScore G r loss - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    thinBill c a q (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)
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
    simp only [bonus,thinBill,total_add,total_mul]
    unfold atBare
    omega

end Erdos151.Order67.Master
