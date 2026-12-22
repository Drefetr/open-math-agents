import order67_lean.master.Heavy
import order67_lean.lowerprices.Application

/-! Reduced graph prices. As in LowerPrices.Auxiliary and Balance, the
column inequalities are evaluated on the actual graph. The signed
termination test permits dropping stars and links of size 1 through 4.
No private price or pure-root lift is used. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
noncomputable section
local notation "Σ₆₇" => Exterior41.total

def loose (c : Book) : Book := { c with f := { c.f with vertex := 10^16 } }

def occurs (p : Key) (d k : Nat) : Prop :=
  d = p.b ∨ (p.b + 5 ≤ d ∧ k + 2 ≤ d - p.b)

instance (p : Key) (d k : Nat) : Decidable (occurs p d k) := by
  unfold occurs
  infer_instance

def restrictedTest (c : Book) (p : Key) : Bool :=
  (c.rates p).priv.isEmpty &&
  (variants p).all (fun dk => decide (occurs p dk.1 dk.2 →
    vertexBill c p dk.1 dk.2 ≤ c.f.vertex))

structure Restricted (c : Book) : Prop where
  checks : Checked (loose c)
  localRows : ∀ p ∈ groups, restrictedTest c p = true

def reducedTest (c : Book) (p : Key) : Bool :=
  test (loose c) p && restrictedTest c p

theorem restrictedOfTest {c : Book} (h : groups.all (reducedTest c) = true) :
    Restricted c := by
  simp only [reducedTest,List.all_eq_true,Bool.and_eq_true] at h
  exact ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1)),
    fun p hp => (h p hp).2⟩

variable {G : Host} {k : V → Nat} {c : Book} {raw clip : V → Int}

private theorem aux_point (h4 : K4Free G) (cap : Cap G) (p : LocalProfile G k)
    (stop : NoSigning G) (b : Restricted c) (a : Pay.Allocated G raw clip) (v : V) :
    vertexBill c (key G v) (degree G v) (k v) + aux c G v (Pay.repairs G raw clip v) ≤
    (c.f.vertex : Int) + (c.f.slack : Int) * Pay.slack G v +
      (c.f.repair : Int) * (Pay.repairs G raw clip v).size +
      (c.f.receive : Int) * Pay.incoming G v := by
  obtain ⟨group,variant⟩ := listed h4 cap p v
  have ok := b.checks.single _ group
  simp only [localTest,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,slack⟩,repair⟩,receive⟩ := ok
  have ht := b.localRows _ group
  simp only [restrictedTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have cond : occurs (key G v) (degree G v) (k v) := by
    change degree G v = bareDegree G v ∨ (bareDegree G v + 5 ≤ degree G v ∧ k v + 2 ≤ degree G v - bareDegree G v)
    by_cases sm : degree (marked G) v ≤ 4
    · exact .inl (heavy_pure h4 stop sm)
    have star := no_star stop (p.retention v)
    obtain ⟨I,size,sub,ind⟩ := p.retention v
    have lt : count I < degree (marked G) v := by
      apply Nat.lt_of_not_ge
      intro ge
      have all : ∀ i, (marked G).adj v i → I i :=
        fun i hi => Classical.byContradiction fun n => (Nat.not_lt_of_ge ge) (count_lt sub hi n)
      have nonempty : ∃ i, (marked G).adj v i := by
        apply Classical.byContradiction
        intro none
        have z : degree (marked G) v = 0 := count_empty fun i e => none ⟨i,e⟩
        omega
      exact sign_link stop nonempty (fun _ => true)
        (fun i j hi hj ij => (ind (all i hi) (all j hj) ij).elim)
    have := degree_split G v
    right
    change bareDegree G v + 5 ≤ _ ∧ k v + 2 ≤ degree G v - bareDegree G v
    omega
  have vert := ht.2 _ variant cond
  change vertexBill c (key G v) (degree G v) (k v) ≤ c.f.vertex at vert
  change slackBill c (key G v) ≤ c.f.slack at slack
  simp only [loose] at receive repair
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

private theorem reduced_aux (h4 : K4Free G) (cap : Cap G) (p : LocalProfile G k)
    (stop : NoSigning G) (b : Restricted c) (a : Pay.Allocated G raw clip) :
    Exterior41.total (fun v => vertexBill c (key G v) (degree G v) (k v) +
      aux c G v (Pay.repairs G raw clip v)) ≤
    67 * (c.f.vertex : Int) + 35912*c.f.slack + 67*c.f.repair + 175071*c.f.receive := by
  apply Int.le_trans (total_le (aux_point h4 cap p stop b a))
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul]
  have v : Exterior41.total (fun _ => (c.f.vertex : Int)) = 67 * (c.f.vertex : Int) := by
    simpa [keep,count_all] using total_keep (fun _ => True) (c.f.vertex : Int)
  rw [v,Int.mul_comm (c.f.slack : Int),Int.mul_comm (c.f.repair : Int),
    Int.mul_comm (c.f.receive : Int)]
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.le_refl _)
    (Int.mul_le_mul_of_nonneg_right a.slackMass (Int.natCast_nonneg _)))
    (Int.mul_le_mul_of_nonneg_right a.repairMass (Int.natCast_nonneg _)))
    (Int.mul_le_mul_of_nonneg_right a.receiveMass (Int.natCast_nonneg _))

structure ReducedInputs {G : Host} {k : V → Nat} (L : Links G k) : Prop where
  retention : ∀ x, Retains G x (k x)
  eleven : ∀ x, 11 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 6
  twelve : ∀ x, 12 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 5
  five : ∀ x, active G x → bareDegree G x = 5 → 3 ≤ highBare G x
  floors : Pay.Floors G (income L)
  fuel : Pay.FuelSplit G (income L)
  stop : NoSigning G

private theorem hh (G : Host) (v : V) : (key G v).high = true ↔ high G v := key_high G v

private theorem spend (c : Book) (v : V) {R C : Int} {a : Pay.Use}
    (localRows : Pay.LocalRows G v R C a) :
    let r := c.rates (key G v)
    (c.exchange : Int) * (Pay.sigma G v - Pay.tau G v) +
      (c.flow : Int) * (Pay.incoming G v - 6 * a.pool) ≤
    aux c G v a + (r.raw : Int) * R + (r.clip : Int) * C -
      (r.need : Int) * Pay.need G v -
      (if (key G v).high then (r.back : Int) * Pay.slack G v else 0) := by
  let r := c.rates (key G v)
  have x := Int.mul_le_mul_of_nonneg_left localRows.rawRow (Int.natCast_nonneg r.raw)
  have y := Int.mul_le_mul_of_nonneg_left localRows.clipRow (Int.natCast_nonneg r.clip)
  have z := Int.mul_le_mul_of_nonneg_left localRows.demand (Int.natCast_nonneg r.need)
  have sum : Pay.slack G v = Pay.sigma G v + Pay.tau G v := rfl
  change _ ≤ slackBill c (key G v) * Pay.slack G v + bothBill r * a.both +
    rawBill r * a.raw + poolBill c r * a.pool + receiveBill c r * Pay.incoming G v +
    (r.raw : Int) * R + (r.clip : Int) * C - (r.need : Int) * Pay.need G v - _
  by_cases hv : high G v
  · have zero : Pay.sigma G v = 0 := by have := Pay.slack_high hv; omega
    simp only [r,slackBill,hh,hv,if_true,Pay.slack_high hv,zero,receiveBill,bothBill,rawBill,
      poolBill,Pay.Use.size,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_zero,
      Int.mul_left_comm _ (6 : Int),Int.mul_assoc] at x y z ⊢
    omega
  · have zero : Pay.tau G v = 0 := by have := Pay.slack_low hv; omega
    simp only [r,slackBill,hh,hv,if_false,Pay.slack_low hv,zero,receiveBill,bothBill,rawBill,
      poolBill,Pay.Use.size,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_zero,
      Int.mul_left_comm _ (6 : Int),Int.mul_assoc] at x y z ⊢
    omega

private theorem back_charge (c : Book) (h4 : K4Free G) (cap : Cap G)
    (H : highCount G = c.H) (v : V) :
    let p := key G v
    let r := c.rates p
    (if p.high then (r.back : Int) * baseBack c.H p (degree G v) else 0) +
    (if p.high then (r.back : Int) * Σ₆₇ (fun y => keep ((marked G).adj v y) (backM (key G y))) else 0) ≤
    (if p.high then (r.back : Int) * Pay.slack G v else 0) +
    (if p.high then (r.back : Int) * (2 * Σ₆₇ (fun y => keep (Bare G v y) (backB (key G y)))) else 0) := by
  by_cases h : high G v
  · simp only [hh,h,if_true,← Int.mul_add,← H]
    exact Int.mul_le_mul_of_nonneg_left (Pay.back_bound h4 cap h) (Int.natCast_nonneg _)
  · simp [hh,h]

private theorem inside_charge (c : Book) (h4 : K4Free G) (v : V) :
    let p := key G v
    let r := c.rates p
    (if p.a then ((r.inside : Int)+c.e) * crossingAt G v else 0) ≤
      (if p.a then (r.inside : Int) * ((degree (marked G) v : Int)-8) else 0) +
        c.e * keep (active G v) (crossingAt G v : Int) := by
  by_cases a : active G v
  · simp only [key_active,a,keep,if_true,Int.add_mul]
    exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left
      (show (crossingAt G v : Int) ≤ (degree (marked G) v : Int)-8 by have := cross_le h4 a; omega) (Int.natCast_nonneg _)) _
  · simp [key_active,a,keep]


theorem fromInputs {L : Links G k} (h : LowerPrices.Inputs L)
    (stop : NoSigning G) : ReducedInputs L :=
  ⟨h.retention,h.eleven,h.twelve,h.five,h.floors,h.fuel,stop⟩

set_option maxHeartbeats 1200000 in
private theorem reduced_balance (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (ok : Restricted c) (v : V) (hv : key G v ∈ groups)
    (l : Pay.LocalRows G v (Pay.rawResidual G (income L) v)
      (Pay.clipResidual G (income L) v) (repair L v)) :
    due c L v ≤ collected c L v := by
  have a := spend c v l
  have b := back_charge c h4 cap H v
  have i := inside_charge c h4 v
  have t := tail_bound L v (c.rates (key G v))
  have u := Int.mul_le_mul_of_nonneg_left (L.supply v)
    (Int.natCast_nonneg (c.rates (key G v)).unit)
  have empty := ok.localRows _ hv
  simp only [restrictedTest,Bool.and_eq_true,List.isEmpty_iff] at empty
  have s : 0 ≤ ps (c.rates (key G v)) (privateV (highCount G) (key G v)) +
      Exterior41.total (fun y => keep (Bare G v y)
        (ps (c.rates (key G v)) (privateB (key G v) (key G y)))) := by
    have eq : ∀ y, keep (Bare G v y) (ps (c.rates (key G v))
      (privateB (key G v) (key G y))) = 0 := by
      intro y
      simp [keep,ps,empty.1]
    simp only [eq,total_zero]
    simp [ps,empty.1]
  rw [Pay.raw_eq, Pay.clip_eq,H] at a
  rw [H] at s
  have h : degree G v - (key G v).b = degree (marked G) v := by
    change degree G v - bareDegree G v = _
    have := degree_split G v
    omega
  unfold collected due
  rw [atBare_eq,atMark_eq]
  simp only [vertexBill,unitAt,h,Pay.demand_eq,Int.mul_add,Int.add_mul,Int.mul_neg,
    income,LowerPrices.capacity] at a b i t u s ⊢
  have raw : rawFloor (degree G v) (bareDegree G v) (Pay.highBare G v) =
      rawFloor (degree G v) (key G v).b (key G v).t := rfl
  rw [raw] at a
  omega

private theorem sum_base (c : Book) (G : Host) (k : V → Nat) :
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

theorem reduced_bound (h4 : K4Free G) (cap : Cap G) (H : highCount G = c.H)
    (L : Links G k) (h : ReducedInputs L) (b : Restricted c) :
    scale * value c G k + (c.rhs - c.one) + livePrice c G ≤
      c.f.correction - c.f.cut := by
  have p := profile_of_contacts h4 cap L h.floors h.retention h.eleven h.twelve h.five
  have a := Pay.funded h4 cap L.cover h.floors h.fuel
  have lower : Σ₆₇ (due c L) ≤ Σ₆₇ (collected c L) :=
    total_le fun v => reduced_balance h4 cap H L b v (listed h4 cap p v).1 (a.localRows v)
  have high : Σ₆₇ (collected c L) ≤ c.f.correction - c.f.cut := by
    unfold collected
    rw [total_add,total_add,total_add]
    have z := reduced_aux h4 cap p h.stop b a
    have x := bare_bound h4 cap p b.checks
    have y := mark_bound h4 cap p b.checks
    have u := unit_bound h4 cap p b.checks L
    unfold atBare atMark repair income Defects.correction
    change Σ₆₇ (fun v => Σ₆₇ (fun y => keep (Bare G v y) (bareEnd c (key G v) (key G y)))) ≤ 435 * (c.f.bare : Int) at x
    change Σ₆₇ (fun v => Σ₆₇ (fun y => keep ((marked G).adj v y) (markEnd c (key G v) (key G y)))) ≤ 435 * (c.f.mark : Int) at y
    change Σ₆₇ (unitAt c L) ≤ 10452 * (c.f.unit : Int) at u
    omega
  apply Int.le_trans _ (Int.le_trans lower high)
  unfold due
  rw [total_add,total_add,total_sub,sum_base,total_mul,total_mul,total_mul,total_sub,
      a.exchange,Int.sub_self,Int.mul_zero,total_sub,total_mul,H,crossing_identity h4,
      Int.mul_add]
  have z : 0 ≤ (c.flow : Int) * (Σ₆₇ (Pay.incoming G) -
      6 * Σ₆₇ (fun v => (repair L v).pool)) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.sub_nonneg_of_le a.flow)
  unfold livePrice Book.rhs crossing
  omega

end
end Erdos151.Order67.Master
