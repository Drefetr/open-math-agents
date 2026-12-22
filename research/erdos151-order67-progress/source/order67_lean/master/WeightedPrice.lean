import order67_lean.master.WeightedBase
import order67_lean.lowerprices.Application

/-! Weighted slices of the original lower price system.
The changed objective affects the vertex and cut columns only.
Its difference from the ordinary objective is charged at each vertex
on both sides of the same balance, leaving the contact rows intact. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
noncomputable section
local notation "Σ₆₇" => Exterior41.total

def weightedDelta (c : Book) (p : Key) (d k : Nat) : Int :=
  scale * (29 * width d p.b k - 3 * fee28 p.b - points c p d k)

def weightedTest (c : Book) (p : Key) : Bool :=
  test c p && (variants p).all (fun dk => decide
    (vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 ≤ c.f.vertex))

structure WeightedChecked (c : Book) : Prop where
  checks : Checked c
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p,
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 ≤ c.f.vertex

theorem weightedOfTest {c : Book} (h : groups.all (weightedTest c) = true) :
    WeightedChecked c := by
  simp only [weightedTest,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1)),
    fun p hp => (h p hp).2⟩

def weightedUpper (c : Book) : Int := -scale * (87 * 1336) - c.rhs + c.f.correction

def WeightedCut (c : Book) (G : Host) (loss : Int) : Prop :=
  scale * (3 * loss) - livePrice c G + c.one ≤ c.f.cut

variable {G : Host} {k : V → Nat} {c : Book} {raw clip : V → Int}

private theorem priced_aux_point (h4 : K4Free G) (cap : Cap G) (p : LocalProfile G k)
    {n m l : Nat}
    (b : Checked { c with f := { c.f with vertex := n, bare := m, mark := l } })
    (s : V → Int) (point : ∀ v, vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) + s v ≤ c.f.vertex)
    (a : Pay.Allocated G raw clip) (v : V) :
    vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) + s v +
      aux c G v (Pay.repairs G raw clip v) ≤
    (c.f.vertex : Int) + (c.f.slack : Int) * Pay.slack G v +
      (c.f.repair : Int) * (Pay.repairs G raw clip v).size +
      (c.f.receive : Int) * Pay.incoming G v := by
  obtain ⟨group,_⟩ := listed h4 cap p v
  have ok := b.single _ group
  simp only [localTest,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,slack⟩,repair⟩,receive⟩ := ok
  have vert := point v
  change slackBill c (key G v) ≤ c.f.slack at slack
  have rebate : slackBill c (key G v) * Pay.slack G v ≤ (c.f.slack : Int) * Pay.slack G v := Int.mul_le_mul_of_nonneg_right slack (a.slackPos v)
  let r := c.rates (key G v)
  let u := Pay.repairs G raw clip v
  have recBound : receiveBill c r * Pay.incoming G v ≤
      (c.f.receive : Int) * Pay.incoming G v := by
    by_cases e : 0 < Pay.incoming G v
    · have eligible : (key G v).b ≤ 8 := a.receiveEligible v e
      exact Int.mul_le_mul_of_nonneg_right
        (receive.resolve_left (Nat.not_lt.mpr eligible)) (a.receivePos v)
    · have h := a.receivePos v
      rw [show Pay.incoming G v = 0 by omega,Int.mul_zero,Int.mul_zero]
      exact Int.le_refl _
  have repBound : bothBill r * u.both + rawBill r * u.raw + poolBill c r * u.pool ≤
      (c.f.repair : Int) * u.size := by
    have loc : Pay.LocalRows G v (raw v) (clip v) u := a.localRows v
    obtain ⟨d,e,f⟩ := loc.positive
    by_cases h : 0 < u.size
    · obtain ⟨lo,mix⟩ := loc.eligible h
      have no : ¬ ((key G v).high = true ∨ (key G v).pure = true) := by
        rintro (hi|pure)
        · exact lo ((key_high G v).mp hi)
        · unfold key at pure
          exact mix (Eq.symm (beq_iff_eq.mp pure))
      obtain ⟨i,j,l⟩ := repair.resolve_left no
      rw [Pay.Use.size,Int.mul_add,Int.mul_add]
      exact Int.add_le_add (Int.add_le_add (Int.mul_le_mul_of_nonneg_right i d)
        (Int.mul_le_mul_of_nonneg_right j e)) (Int.mul_le_mul_of_nonneg_right l f)
    · unfold Pay.Use.size at h ⊢
      simp [show u.both = 0 by omega,show u.raw = 0 by omega,show u.pool = 0 by omega]
  unfold aux
  dsimp only [r,u] at recBound repBound
  omega

private theorem priced_aux (h4 : K4Free G) (cap : Cap G) (p : LocalProfile G k)
    {n m l : Nat}
    (b : Checked { c with f := { c.f with vertex := n, bare := m, mark := l } })
    (s : V → Int) (point : ∀ v, vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) + s v ≤ c.f.vertex)
    (a : Pay.Allocated G raw clip) :
    Exterior41.total (fun v => vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) + s v +
      aux c G v (Pay.repairs G raw clip v)) ≤
    67 * (c.f.vertex : Int) + 35912*c.f.slack + 67*c.f.repair + 175071*c.f.receive := by
  apply Int.le_trans (total_le (priced_aux_point h4 cap p b s point a))
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul]
  have v : Exterior41.total (fun _ => (c.f.vertex : Int)) = 67 * (c.f.vertex : Int) := by
    simpa [keep,count_all] using total_keep (fun _ => True) (c.f.vertex : Int)
  rw [v,Int.mul_comm (c.f.slack : Int),Int.mul_comm (c.f.repair : Int),
    Int.mul_comm (c.f.receive : Int)]
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.le_refl _)
    (Int.mul_le_mul_of_nonneg_right a.slackMass (Int.natCast_nonneg _)))
    (Int.mul_le_mul_of_nonneg_right a.repairMass (Int.natCast_nonneg _)))
    (Int.mul_le_mul_of_nonneg_right a.receiveMass (Int.natCast_nonneg _))

private theorem bill_base (c : Book) (G : Host) (k : V → Nat) :
    Σ₆₇ (fun v => base c (key G v) (degree G v) (k v)) =
      scale * value c G k +
      (c.high * highCount G + c.low * (67 - (highCount G : Int))) +
      (c.live * supportSize G + c.e * full G + c.debt * debt G) := by
  have pop : Σ₆₇ (fun v => if (key G v).high then c.high else c.low) =
      c.high * highCount G + c.low * (67 - (highCount G : Int)) := by
    have eq := total_congr (f := fun v => if (key G v).high then c.high else c.low)
      (g := fun v => keep (6 ≤ bareDegree G v) (c.high-c.low) + keep True c.low)
      (by intro v; by_cases h : 6 ≤ bareDegree G v <;> simp [keep,key_high,h])
    rw [eq,total_add,total_keep,total_keep,count_all,highCount,Int.mul_sub,Int.mul_sub,
      Int.mul_comm c.high,Int.mul_comm c.low,Int.mul_comm c.low]
    change ((highCount G : Int) * c.high - (highCount G : Int) * c.low) + 67 * c.low =
      (highCount G : Int) * c.high + (67 * c.low - (highCount G : Int) * c.low)
    omega
  unfold base
  rw [total_add,total_add,total_mul,pop]
  congr 1
  rw [full,debt_eq,supportSize,← indicator,← total_mul,← total_mul,← total_mul,
    ← total_add,← total_add]
  apply total_congr
  intro v
  have h : degree G v - (key G v).b = degree (marked G) v := by
    change degree G v - bareDegree G v = _
    have := degree_split G v
    omega
  rw [h]
  by_cases a : active G v <;> simp [key,keep,a]


private def surcharge (c : Book) (G : Host) (k : V → Nat) (v : V) :=
  weightedDelta c (key G v) (degree G v) (k v)

private theorem sum_surcharge (c : Book) (G : Host) (k : V → Nat) :
    Σ₆₇ (surcharge c G k) =
      scale * (29 * width3 G k - 3 * Σ₆₇ (fun x => fee28 (bareDegree G x)) - value c G k) := by
  unfold surcharge weightedDelta
  rw [total_mul,total_sub,total_sub,total_mul,total_mul]
  rfl

/-- Sum the original incidence inequalities and the adjusted vertex bills
over precisely the same links and repairs. The loss is charged once. -/
theorem weighted_lift (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) {n m l : Nat}
    (b : Checked { c with f := { c.f with vertex := n, bare := m, mark := l } })
    (s : V → Int) (point : ∀ v, vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) + s v ≤ c.f.vertex)
    {gain : Int}
    (paired : Σ₆₇ (atBare c G) + Σ₆₇ (atMark c G) + gain ≤
      435 * (c.f.bare : Int) + 435 * (c.f.mark : Int) + Σ₆₇ s) (ok : PrivOK c)
    {loss : Int} (cut : scale * (3 * loss) - livePrice c G + c.one - gain ≤ c.f.cut) :
    scale * (wScore G k loss - 87 * 1336) ≤ weightedUpper c := by
  have p := profile_of_contacts h4 cap L h.floors h.retention h.eleven h.twelve h.five
  have a := Pay.funded h4 cap L.cover h.floors h.fuel
  have lower : Σ₆₇ (due c L) ≤ Σ₆₇ (collected c L) :=
    total_le fun v => root_balance h4 cap H L h.pure ok v (listed h4 cap p v).1 (a.localRows v)
  have high : Σ₆₇ (collected c L) + Σ₆₇ (surcharge c G k) + gain ≤ c.f.correction - c.f.cut := by
    unfold collected
    rw [total_add,total_add,total_add,total_add]
    have z := priced_aux h4 cap p b s point a
    rw [total_add,total_add,total_add] at z
    have u := unit_bound h4 cap p b L
    unfold repair income Defects.correction surcharge
    change Σ₆₇ (unitAt c L) ≤ 10452 * (c.f.unit : Int) at u
    omega
  have collectedBound : Σ₆₇ (due c L) + Σ₆₇ (surcharge c G k) + gain ≤ c.f.correction - c.f.cut := by
    omega
  clear lower high
  unfold due at collectedBound
  rw [total_add,total_add,total_sub,bill_base,total_mul,total_mul,total_mul,total_sub,
      a.exchange,Int.sub_self,Int.mul_zero,total_sub,total_mul,H,crossing_identity h4,
      Int.mul_add,sum_surcharge] at collectedBound
  have z : 0 ≤ (c.flow : Int) * (Σ₆₇ (Pay.incoming G) -
      6 * Σ₆₇ (fun v => (repair L v).pool)) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.sub_nonneg_of_le a.flow)
  unfold livePrice at cut
  unfold weightedUpper Book.rhs wScore
  unfold crossing scale at *
  omega

theorem priced_bound (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) {n : Nat} (b : Checked { c with f := { c.f with vertex := n } })
    (s : V → Int) (point : ∀ v, vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) + s v ≤ c.f.vertex)
    (nonneg : 0 ≤ Σ₆₇ s) (ok : PrivOK c)
    {loss : Int} (cut : WeightedCut c G loss) :
    scale * (wScore G k loss - 87 * 1336) ≤ weightedUpper c := by
  refine weighted_lift (c := c) (gain := 0) (n := n) (m := c.f.bare) (l := c.f.mark) h4 cap H L h b s point ?_ ok (by
    simpa only [Int.sub_zero,WeightedCut] using cut)
  have p := profile_of_contacts h4 cap L h.floors h.retention h.eleven h.twelve h.five
  have x : Σ₆₇ (atBare c G) ≤ 435 * (c.f.bare : Int) := bare_bound (c := { c with f := { c.f with vertex := n } }) h4 cap p b
  have y : Σ₆₇ (atMark c G) ≤ 435 * (c.f.mark : Int) := mark_bound (c := { c with f := { c.f with vertex := n } }) h4 cap p b
  omega

theorem weighted_bound (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) (b : WeightedChecked c) (ok : PrivOK c)
    {loss : Int} (cut : WeightedCut c G loss) :
    scale * (wScore G k loss - 87 * 1336) ≤ weightedUpper c := by
  refine priced_bound (c := c) (n := c.f.vertex) h4 cap H L h b.checks (fun _ => 0) ?_ ?_ ok cut
  · intro v
    have p := profile_of_contacts h4 cap L h.floors h.retention h.eleven h.twelve h.five
    obtain ⟨group,variant⟩ := listed h4 cap p v
    have t := b.vertex _ group _ variant
    change vertexBill c (key G v) (degree G v) (k v) +
      weightedDelta c (key G v) (degree G v) (k v) ≤ c.f.vertex at t
    exact Int.le_trans (Int.le_of_eq (Int.add_zero _)) t
  · rw [total_zero]; exact Int.le_refl _

theorem no_weighted (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : Inputs L) (b : WeightedChecked c) (ok : PrivOK c)
    (neg : weightedUpper c < 0) {loss : Int} (cut : WeightedCut c G loss)
    (row : 87 * 1336 ≤ wScore G k loss) : False :=
  exclude (weighted_bound h4 cap H L h b ok cut) neg row

end
end Erdos151.Order67.Master
