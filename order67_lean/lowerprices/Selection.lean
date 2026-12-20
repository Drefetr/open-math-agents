import order67_lean.lowerprices.Crossing
import order67_lean.lowerprices.Interface

/-! Original h = 32. These are the signed graph quantities for the two
different deletion tables and the retained level −1 checks. The numerical
price inequalities and comparison lower bounds remain separate inputs. -/
namespace Erdos151.Order67.LowerPrices.Selection
open Reduction Exterior41 Lower33
open scoped Classical
noncomputable section

variable {G : Host}

abbrev E (G : Host) := exc (J G)
def deficit (G : Host) : Int := debt G - E G
def bareNet (G : Host) : Host where
  adj := Bare G
  symm := fun h => ⟨G.symm h.1, fun ⟨x,a,b⟩ => h.2 ⟨x,b,a⟩⟩
  loopless := fun x h => G.loopless x h.1

def width (G : Host) : Int :=
  Exterior41.total fun v => (degree G v : Int) + bareDegree G v

theorem width_even (G : Host) : 0 ≤ width G ∧ width G % 2 = 0 := by
  constructor
  · rw [← total_zero]
    exact Exterior41.total_le fun _ => by omega
  · unfold width
    rw [total_add,sum_degree,twice_edges]
    change (2 * edges G + Exterior41.total (fun v => (degree (bareNet G) v : Int))) % 2 = 0
    rw [sum_degree,twice_edges]
    omega

theorem debt_lower (k : K4Free G) (cap : Cap G) :
    (supportSize G : Int) - activeFive G ≤ debt G := by
  rw [debt_eq,supportSize,activeFive,← indicator,← indicator,← total_sub]
  apply Exterior41.total_le
  intro v
  by_cases h : active G v
  · have := WitnessCore.active_low k cap h
    by_cases b : bareDegree G v = 5 <;> simp [keep,h,b] <;> omega
  · simp [keep,h]

def five (G : Host) (v : V) : Prop := active G v ∧ bareDegree G v = 5
def t (G : Host) := into (bareNet G) (high G)
def r (G : Host) := into (bareNet G) (active G)
def a (G : Host) := into (marked G) (active G)
def j (G : Host) := into (marked G) (complement (active G))
def inactive (G : Host) (v : V) : Prop := ¬ active G v ∧ ¬ high G v

theorem five_degree (k : K4Free G) (cap : Cap G) {v : V} (f : five G v) :
    a G v = 8 ∧ j G v = 0 ∧ degree G v = 13 := by
  have h := minJ k v f.1
  change 8 ≤ degree (cut (marked G) (active G)) v at h
  rw [inside_degree f.1] at h
  have := degree_split G v
  have := degree_le k cap v
  have := partition_degree (marked G) (active G) v
  unfold a j
  obtain ⟨_,b⟩ := f
  omega

theorem seven (k : K4Free G) (cap : Cap G) {v : V} (h : high G v) :
    j G v ≤ 7 ∧ (j G v = 7 → a G v = 0 ∧ degree (marked G) v = 7) := by
  have := degree_split G v
  have := degree_le k cap v
  have := partition_degree (marked G) (active G) v
  unfold high at h
  unfold j a
  omega

private theorem split (k : K4Free G) (cap : Cap G) (F : Host) (v : V) :
    into F (complement (active G)) v = into F (high G) v + into F (inactive G) v := by
  apply Nat.le_antisymm
  · apply count_cover_le
    intro x e
    by_cases h : high G x
    · exact .inl ⟨h,e.2⟩
    · exact .inr ⟨⟨e.1,h⟩,e.2⟩
  · refine count_disjoint_le (fun _ e => ⟨?_,e.2⟩)
      (fun _ e => ⟨e.1.1,e.2⟩) (fun _ h g => g.1.2 h.1)
    intro h
    exact Nat.not_lt_of_ge (WitnessCore.active_low k cap h) e.1

/-- Check33.py's Z, written with signed subtraction. -/
def Z (G : Host) (bot : Nat) (v : V) : Int :=
  35 - (bot : Int) - ((bareDegree G v : Int) - t G v - r G v) - keep (inactive G v) 1

/-- Simultaneously justifies the vertex filter z ≥ 0 and every group hinc
row, including the exclusion of the vertex itself when inactive. -/
theorem hinc (k : K4Free G) (cap : Cap G) (h : highCount G = 32)
    {bot : Nat} (hb : bot ≤ supportSize G) (v : V) :
    0 ≤ Z G bot v ∧ max 0 ((j G v : Int) - Z G bot v) ≤ into (marked G) (high G) v := by
  have room : count (inactive G) + highCount G + supportSize G ≤ 67 := by
    have m : count (inactive G) + highCount G ≤ count (complement (active G)) :=
      count_disjoint_le (fun _ u => u.1)
        (fun _ u b => Nat.not_lt_of_ge (WitnessCore.active_low k cap b) u)
        (fun _ u => u.2)
    have n := count_disjoint_le (S := complement (active G)) (T := active G)
      (U := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ u => u)
    rw [count_all] at n
    unfold supportSize at *
    omega
  have sum : into (bareNet G) (inactive G) v + into (marked G) (inactive G) v
      ≤ into G (inactive G) v :=
    count_disjoint_le (fun _ u => ⟨u.1,u.2.1⟩) (fun _ u => ⟨u.1,u.2.1⟩)
      (fun _ u w => u.2.2 w.2.2)
  have one : (into G (inactive G) v : Int) + keep (inactive G v) 1 ≤ count (inactive G) := by
    by_cases hv : inactive G v
    · have p : into G (inactive G) v < count (inactive G) :=
        count_lt (v := v) (fun _ u => u.1) hv (fun e => G.loopless v e.2)
      rw [keep,if_pos hv]
      omega
    · rw [keep,if_neg hv,Int.add_zero]
      exact Int.ofNat_le.mpr (count_mono fun _ e => e.1)
  have b := partition_degree (bareNet G) (active G) v
  rw [split k cap] at b
  have m := split k cap (marked G) v
  change r G v + (t G v + into (bareNet G) (inactive G) v) = bareDegree G v at b
  change j G v = _ at m
  unfold Z
  omega

theorem exterior_sum (G : Host) :
    Exterior41.total (fun v => keep (¬ active G v) (j G v : Int)) =
      2 * edges (inherited G (complement (active G))) := by
  rw [← twice_edges, ← sum_degree]
  apply total_congr
  intro v
  by_cases hv : active G v
  · rw [keep,if_neg (not_not_intro hv)]
    have z : degree (inherited G (complement (active G))) v = 0 :=
      count_empty fun _ e => e.2.1 hv
    rw [z]; rfl
  · rw [keep,if_pos hv]
    change _ = (degree (cut (marked G) (complement (active G))) v : Int)
    rw [inside_degree (show complement (active G) v from hv)]
    rfl

/-- The two loss fields are evaluated at the same T, e, D. Their recurrences
differ. No assertion about a deletion state follows from the original floor. -/
structure Data (G : Host) where
  link : V → Nat
  link_le : ∀ v, link v ≤ degree (marked G) v
  upperLoss : Int
  loss : Int

def theta (b : Nat) : Int :=
  if b ≤ 9 then 0 else if b = 10 then 6 else 14 * (b : Int) - 138

def q (i : Nat) : Nat := if i ≤ 3 then 0 else if i ≤ 5 then 2 else if i = 6 then 3 else 5

theorem charges : (List.range 14).map theta = [0,0,0,0,0,0,0,0,0,0,6,16,30,44] ∧
    (List.range 8).map q = [0,0,0,0,2,2,3,5] := by decide

def phi (b u : Nat) : Int :=
  let n := (u + q u) / 3
  let rem : Int := ((u + q u) % 3 : Nat)
  (3 - rem) * theta (b+n) + rem * theta (b+n+1)

def weighted (G : Host) (data : Data G) (loss : Int) : Int :=
  (Exterior41.total fun v =>
    let h := degree (marked G) v
    let w := (degree G v : Int) + bareDegree G v
    87 * (w - (if data.link v + 1 = h then ((h - 3 : Nat) : Int) else 0))
      - keep (h = 2) 58 - 3 * theta (bareDegree G v)) + 3 * loss

def hh (G : Host) := edges (cut (marked G) (high G))

def base (G : Host) : Int :=
  87 * width G - 58 * edges (inherited G (complement (active G))) + 14 * hh G +
    Exterior41.total fun v => keep (high G v)
      (116 * (q (j G v) : Int) - phi (bareDegree G v) (j G v))

def exterior (G : Host) (data : Data G) : Int :=
  base G + 3 * data.upperLoss + keep (supportSize G = 24) 232 + keep (5 ≤ deficit G) 174

/-- T₁₂ from Order67Small29.T. Data for evaluating the scores, not a proof
that the corresponding Ramsey lower bounds hold. Only n = 52..66 here. -/
def t12 (n : Nat) : Int :=
  [190,201,213,225,237,250,261,275,289,303,319,334,350,365,381][n-52]?.getD 0

/-- AllHigh32.apply with hi = 20. There is at most one extra deletion,
and it is offered only if r+a = 0. Both marked orientations are charged. -/
def allHigh (G : Host) (data : Data G) : Int :=
  Exterior41.total fun v =>
    let d := degree G v
    let b := bareDegree G v
    let h := degree (marked G) v
    let pen := if r G v + a G v = 0 then min (4 * t12 (66-d)) (4 * t12 (65-d) + 16)
      else 4 * t12 (66-d)
    (32 - 2 * (t G v : Int)) * ((d : Int) + b) + 2 * (13 - (d : Int)) * j G v +
      keep (high G v) ((min (2 * (h*h / 4)) (h * data.link v) : Nat) - pen -
        2 * neighbours (marked G) (fun y => 13 + (bareDegree G y : Int)) v)

inductive Mode where
  | plain | parity | slack
  deriving DecidableEq

/-- One-based labels in Cases.json. All these cards use uniform order.
The last five fields are objective, previousScore and allHigh multipliers,
then the initial gap and the full family correction. -/
structure Case where
  id : Nat
  e : Int
  bot : Nat
  top : Nat
  n : Nat
  u : Nat
  mode : Mode
  sel : Nat
  prev : Nat
  root : Nat
  gap : Int
  correction : Int

def cards : List Case := [
  ⟨33, 18, 24, 28, 1, 9, .parity, 100000000, 23205894, 68787129, -7869805973, 79841⟩,
  ⟨34, 18, 24, 27, 10, 23, .slack, 100000000, 69296685465, 193514742031, -99957967213938, 63394⟩,
  ⟨35, 18, 28, 28, 10, 24, .slack, 100000000, 67424545136, 206205118473, -67834638672297, 255473⟩,
  ⟨39, 18, 32, 32, 1, 9, .parity, 4168733296, 852528069, 4950022710, -2453931252039, 368445⟩,
  ⟨40, 18, 32, 32, 10, 28, .slack, 100000000, 31651724525, 4493768574, -22873338472903, 216593⟩,
  ⟨41, 18, 33, 33, 1, 13, .parity, 0, 210118406, 9759265733, -105331888364, 139781⟩,
  ⟨42, 18, 33, 33, 14, 20, .slack, 100000000, 0, 0, -7151619953330, 213409⟩,
  ⟨43, 18, 33, 33, 21, 29, .slack, 100000000, 0, 8446679416, -2352424853795, 31678⟩,
  ⟨44, 18, 34, 34, 1, 13, .parity, 0, 246640281, 9729285693, -1453018334126, 410246⟩,
  ⟨45, 18, 34, 34, 14, 30, .slack, 100000000, 0, 10998117345660, -75997378425560, 57123⟩,
  ⟨46, 18, 35, 35, 1, 31, .plain, 0, 0, 10000000000, -465850355368, 35928⟩,
  ⟨47, 20, 24, 28, 1, 24, .slack, 100000000, 11472687564, 132328956367, -13047763929280, 210887⟩,
  ⟨48, 20, 29, 35, 1, 9, .plain, 100000000, 40061751, 490070327, -16385870977, 39332⟩,
  ⟨49, 20, 29, 31, 10, 27, .slack, 100000000, 175678434805, 2601229011147, -92004419435866, 40178⟩,
  ⟨50, 20, 32, 35, 10, 31, .slack, 100000000, 0, 3804976624609, -90252635558964, 783194⟩]

def Case.Fits (c : Case) (e : Int) (t p : Nat) : Prop :=
  e = c.e ∧ c.bot ≤ t ∧ t ≤ c.top ∧ c.n ≤ p ∧ p ≤ c.u

theorem negative {c : Case} (h : c ∈ cards) : c.gap + c.correction < 0 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show cards.all (fun z => decide (z.gap + z.correction < 0)) = true by decide +kernel) c h)

/-- The shortcut in Lower33 is sufficient for the actual labelled intervals,
including the overlap between original cases 33 and 36 at t = 28. -/
theorem find_card {e t p : Nat} (h : retained e t p) :
    ∃ c ∈ cards, c.Fits e t p := by
  rcases h with ⟨rfl,b⟩ | ⟨rfl,b⟩
  · rcases b with h|h|h|h|h|h|h|h|h|h|h
    · refine ⟨cards[0], List.getElem_mem .., rfl, ?_⟩
      change 24 ≤ t ∧ t ≤ 28 ∧ 1 ≤ p ∧ p ≤ 9
      omega
    · refine ⟨cards[1], List.getElem_mem .., rfl, ?_⟩
      change 24 ≤ t ∧ t ≤ 27 ∧ 10 ≤ p ∧ p ≤ 23
      omega
    · refine ⟨cards[2], List.getElem_mem .., rfl, ?_⟩
      change 28 ≤ t ∧ t ≤ 28 ∧ 10 ≤ p ∧ p ≤ 24
      omega
    · refine ⟨cards[3], List.getElem_mem .., rfl, ?_⟩
      change 32 ≤ t ∧ t ≤ 32 ∧ 1 ≤ p ∧ p ≤ 9
      omega
    · refine ⟨cards[4], List.getElem_mem .., rfl, ?_⟩
      change 32 ≤ t ∧ t ≤ 32 ∧ 10 ≤ p ∧ p ≤ 28
      omega
    · refine ⟨cards[5], List.getElem_mem .., rfl, ?_⟩
      change 33 ≤ t ∧ t ≤ 33 ∧ 1 ≤ p ∧ p ≤ 13
      omega
    · refine ⟨cards[6], List.getElem_mem .., rfl, ?_⟩
      change 33 ≤ t ∧ t ≤ 33 ∧ 14 ≤ p ∧ p ≤ 20
      omega
    · refine ⟨cards[7], List.getElem_mem .., rfl, ?_⟩
      change 33 ≤ t ∧ t ≤ 33 ∧ 21 ≤ p ∧ p ≤ 29
      omega
    · refine ⟨cards[8], List.getElem_mem .., rfl, ?_⟩
      change 34 ≤ t ∧ t ≤ 34 ∧ 1 ≤ p ∧ p ≤ 13
      omega
    · refine ⟨cards[9], List.getElem_mem .., rfl, ?_⟩
      change 34 ≤ t ∧ t ≤ 34 ∧ 14 ≤ p ∧ p ≤ 30
      omega
    · refine ⟨cards[10], List.getElem_mem .., rfl, ?_⟩
      change 35 ≤ t ∧ t ≤ 35 ∧ 1 ≤ p ∧ p ≤ 31
      omega
  · rcases b with h|h|h|h
    · refine ⟨cards[11], List.getElem_mem .., rfl, ?_⟩
      change 24 ≤ t ∧ t ≤ 28 ∧ 1 ≤ p ∧ p ≤ 24
      omega
    · refine ⟨cards[12], List.getElem_mem .., rfl, ?_⟩
      change 29 ≤ t ∧ t ≤ 35 ∧ 1 ≤ p ∧ p ≤ 9
      omega
    · refine ⟨cards[13], List.getElem_mem .., rfl, ?_⟩
      change 29 ≤ t ∧ t ≤ 31 ∧ 10 ≤ p ∧ p ≤ 27
      omega
    · refine ⟨cards[14], List.getElem_mem .., rfl, ?_⟩
      change 32 ≤ t ∧ t ≤ 35 ∧ 10 ≤ p ∧ p ≤ 31
      omega

private def through (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => min (through f n) (f (n+1))

/-- Floor after summing the rank savings. The minimum over lower endpoints
is taken separately at each high, exactly as in Check33.saved. -/
def saved (u z i0 : Nat) : Int :=
  through (fun l =>
    ((List.range (u-l+1)).map fun w =>
      let i := l+w
      let cost := if i0 ≤ 6 ∧ i = l then 0 else if i = 7 ∧ i = l then 4 else q i
      102 * ((q u : Int) - cost)).sum / ((u-l+1 : Nat) : Int)) (min z u)

def room (G : Host) (i0 : Nat) (v : V) :=
  i0 - (bareDegree G v - t G v - r G v) - (if inactive G v then 1 else 0)

theorem room_eq (k : K4Free G) (cap : Cap G) (h : highCount G = 32)
    {bot : Nat} (hb : bot ≤ supportSize G) (v : V) :
    (room G (35-bot) v : Int) = Z G bot v := by
  have nonneg := (hinc k cap h hb v).1
  have b := partition_degree (bareNet G) (active G) v
  rw [split k cap] at b
  change r G v + (t G v + into (bareNet G) (inactive G) v) = bareDegree G v at b
  unfold room
  unfold Z keep at nonneg ⊢
  by_cases hv : inactive G v <;> simp only [hv,if_true,if_false] at * <;> omega

def saving (G : Host) (c : Case) : Int :=
  Exterior41.total fun v => keep (high G v) (saved (j G v) (room G (35-c.bot) v) (35-c.bot))

def feeAt (i : Nat) : Int := 4 * (t12 (66-i) - t12 (65-i)) - 36
def fee (d b : Nat) : Int := through (fun i => feeAt (b+i)) (d-b)

theorem fee_values : (List.range 14).map feeAt =
    [28,24,28,24,28,20,20,20,8,16,12,12,12,8] := by decide +kernel

def bareCost (G : Host) : Int :=
  Exterior41.total fun v => keep (five G v) (5 - (t G v : Int))

/-- Both endpoint contributions are included by summing over all five
roots. In particular a marked edge joining two such roots is seen twice. -/
def pathJ (G : Host) : Int :=
  (Exterior41.total fun v =>
    let load := 4 * (into (bareNet G) (five G) v : Int) + 2 * into (marked G) (five G) v
    let pay := max 0 (4*(r G v : Int) + 2*a G v - 16)
    (t G v : Int)*load - ((bareDegree G v : Int) - r G v)*pay) -
  16 * Exterior41.total (fun v =>
    keep (¬ active G v ∧ ¬ (¬ active G v ∧ 0 < r G v ∧ a G v = 0)) (bareDegree G v : Int))

def pathB (G : Host) : Int :=
  Exterior41.total fun v => keep (active G v)
    (let low := (bareDegree G v : Int) - t G v
     low * into (marked G) (five G) v - (low - r G v) * a G v)

def recovery (G : Host) (n : Nat) : Int :=
  Exterior41.total fun v =>
    let l := keep (¬ active G v ∧ 0 < r G v ∧ a G v = 0) (fee (degree G v) (bareDegree G v))
    (21*l + 252*keep (bareDegree G v = 13) 1) * max 0 ((n : Int) - r G v)

def slack (G : Host) (c : Case) : Int :=
  588*(c.n : Int)*bareCost G + (c.u : Int)*recovery G c.n +
    (c.n : Int)*(21*pathJ G + 60*pathB G)

/-- The path terms count directed charges arriving from every five.
This identity puts a price on each endpoint, including both on a diagonal. -/
theorem orient (F : Host) (f : V → Int) (S : Set67) :
    Exterior41.total (fun x => keep (S x) (neighbours F f x)) =
      Exterior41.total (fun y => f y * (into F S y : Int)) := by
  unfold neighbours
  simp only [take_out]
  rw [transpose]
  apply total_congr
  intro y
  rw [Int.mul_comm,into,← total_keep]
  apply total_congr
  intro x
  have sym : F.adj x y = F.adj y x := propext ⟨fun h => F.symm h,fun h => F.symm h⟩
  by_cases sx : S x <;> simp [keep,sx,sym]

def Case.factor (c : Case) : Int := if c.mode = .slack then 14 * (c.n : Int) * c.u else 1
def rhs (c : Case) : Int := c.factor * (87 * 1336) +
  (if c.mode = .slack then 30 * (c.n : Int) * c.u * 32 else 0)

/-- The objective *row* in Check33.system. The LP's separate objective is
zero. A slack row scales before subtracting the two-sided slack deduction. -/
def objective (G : Host) (c : Case) : Int :=
  let parity := if c.mode = .parity then keep (5 ≤ deficit G) 174 - 174 else 0
  c.factor * (base G - saving G c + 3*546 + keep (supportSize G = 24) 116 + parity -
    (if c.mode = .slack then 0 else bareCost G)) -
    (if c.mode = .slack then slack G c else 0)

/-- Lower bound required from the exterior-selection argument. No unused
row is requested. Cases 41, 44 and 46 have sel = 0. -/
def SelectionRow (G : Host) (c : Case) : Prop :=
  0 < c.sel → rhs c ≤ objective G c

/-- The row format for a level −1 exterior selection. The comparison proof
may use the combined slack gain, including the 960 n u constant. -/
def margin (G : Host) (c : Case) : Int :=
  87*width G - 58*edges (inherited G (complement (active G))) + 14*hh G +
    116 * (if supportSize G = 24 then 1 else 0) + 3*546 +
    (Exterior41.total fun v => keep (high G v)
      (116 * (q (j G v) : Int) - phi (bareDegree G v) (j G v))) -
    saving G c - 174 * (if c.mode = .parity ∧ deficit G < 5 then 1 else 0) - 87*1336

def PriceInequality (G : Host) (c : Case) : Prop :=
  if c.mode = .slack then slack G c + 960 * (c.n : Int) * c.u ≤ 14 * (c.n : Int) * c.u * margin G c
  else bareCost G ≤ margin G c

theorem fromScore {c : Case} (score : PriceInequality G c) : SelectionRow G c := by
  intro _
  let adj := if c.mode = .parity then keep (5 ≤ deficit G) 174 - 174 else 0
  have eq : base G - saving G c + 3*546 + keep (supportSize G = 24) 116 + adj =
      margin G c + 87*1336 := by
    unfold base adj margin keep
    by_cases ht : supportSize G = 24 <;> by_cases hq : 5 ≤ deficit G <;>
      by_cases hm : c.mode = .parity <;> simp [ht,hq,hm,show deficit G < 5 ↔ ¬ 5 ≤ deficit G by omega]
      <;> omega
  unfold PriceInequality at score
  unfold rhs objective Case.factor
  dsimp only
  unfold adj at eq
  rw [eq]
  by_cases s : c.mode = .slack
  · simp only [s,if_true,Int.sub_zero,Int.mul_add] at score ⊢
    have scale : 30 * (c.n : Int) * c.u * 32 = 960 * (c.n : Int) * c.u := by
      rw [Int.mul_assoc 30, Int.mul_right_comm 30, Int.mul_assoc 960]
      rfl
    rw [scale]
    omega
  · simp only [s,if_false,Int.one_mul] at score ⊢
    omega

def bill (G : Host) (data : Data G) (c : Case) : Int :=
  (c.sel : Int) * (objective G c - rhs c) +
  (c.prev : Int) * (weighted G data data.loss - 87*1336) +
  (c.root : Int) * allHigh G data

theorem charged {c : Case} {data : Data G} (sel : SelectionRow G c)
    (previous : 87 * 1336 ≤ weighted G data data.loss) (roots : 0 ≤ allHigh G data) :
    0 ≤ bill G data c := by
  have first : 0 ≤ (c.sel : Int) * (objective G c - rhs c) := by
    by_cases h : 0 < c.sel
    · exact Int.mul_nonneg (by omega) (Int.sub_nonneg_of_le (sel h))
    · simp [show c.sel = 0 by omega]
  exact Int.add_nonneg
    (Int.add_nonneg first (Int.mul_nonneg (by omega) (Int.sub_nonneg_of_le previous)))
    (Int.mul_nonneg (by omega) roots)


/-! Additional incidences used in Boundary.build. -/

def g (G : Host) (v : V) := if active G v then j G v else a G v

private theorem two {S : Set67} {x y : V} (hx : S x) (hy : S y) (ne : x ≠ y) :
    2 ≤ count S := by
  have := count_lt (S := fun z => z = x) (T := S) (v := y)
    (fun _ z => z.symm ▸ hx) hy (Ne.symm ne)
  rw [count_singleton] at this
  omega

/-- Every crossing lies in an ambient triangle. Its other two edges are
also marked, and at least one of them crosses. -/
theorem crossing_end {v w : V} (hv : active G v) (hw : ¬ active G w)
    (e : (marked G).adj v w) : 2 ≤ j G v ∨ 2 ≤ a G w := by
  obtain ⟨edge,z,p,q⟩ := e
  have tri : Tri G v w z := ⟨edge,G.symm q,p⟩
  by_cases h : active G z
  · exact .inr (two (S := fun x => active G x ∧ (marked G).adj w x)
      ⟨hv,(marked G).symm tri.mark⟩ ⟨h,tri.rotate.mark⟩ fun eq => G.loopless z (eq ▸ p))
  · exact .inl (two (S := fun x => ¬ active G x ∧ (marked G).adj v x)
      ⟨hw,tri.mark⟩ ⟨h,(marked G).symm tri.rotate.rotate.mark⟩ fun eq => G.loopless z (eq ▸ q))

theorem cent (G : Host) :
    crossing G ≤ Exterior41.total (fun v => keep (2 ≤ g G v) (g G v : Int)) := by
  let L := fun v => keep (active G v ∧ 2 ≤ j G v) (j G v : Int)
  let R := fun v => keep (¬ active G v ∧ 2 ≤ a G v) (a G v : Int)
  have join : (fun v => keep (2 ≤ g G v) (g G v : Int)) = (fun v => L v + R v) := by
    funext v
    by_cases h : active G v <;> simp [g,keep,h,L,R]
  rw [join,total_add,crossing_eq]
  unfold L R j a mass into
  simp only [← indicator,take_out]
  rw [transpose (fun y x => keep (¬ active G y ∧ 2 ≤
    count (fun z => active G z ∧ (marked G).adj y z)) (keep (active G x ∧ (marked G).adj y x) 1)),
    ← total_add]
  apply Exterior41.total_le
  intro v
  rw [← total_add]
  apply Exterior41.total_le
  intro w
  by_cases e : active G v ∧ ¬ active G w ∧ (marked G).adj v w
  · have ew := (marked G).symm e.2.2
    have s := crossing_end e.1 e.2.1 e.2.2
    unfold j a into at s
    simp [complement,keep,e.1,e.2.1,e.2.2,ew] at s ⊢
    split <;> split <;> omega
  · apply Int.le_trans (b := 0)
    · unfold keep
      split
      · split
        · exact (e ⟨by assumption, by assumption⟩).elim
        · omega
      · omega
    · unfold keep
      exact Int.add_nonneg (by split <;> first | omega | split <;> omega)
        (by split <;> first | omega | split <;> omega)

private theorem member_le {f : V → Int} (pos : ∀ v, 0 ≤ f v) (v : V) :
    f v ≤ Exterior41.total f := by
  have h := total_keep (fun x => x = v) (f v)
  rw [count_singleton,Int.natCast_one,Int.one_mul] at h
  rw [← h]
  apply Exterior41.total_le
  intro x
  by_cases he : x = v
  · subst x; simp [keep]
  · simpa [keep,he] using pos x

theorem crossing_degree (k : K4Free G) (cap : Cap G) (v : V) :
    (g G v : Int) + keep (active G v) (13 - (degree G v : Int)) ≤ deficit G := by
  have sf : keep (active G v) (13 - (degree G v : Int)) ≤ shortfall G (active G) := by
    apply member_le
    intro w
    have := degree_le k cap w
    unfold keep
    split <;> omega
  have bound : (g G v : Int) ≤ crossing G := by
    rw [crossing_eq]
    by_cases h : active G v
    · have z := member_le (f := fun w => keep (active G w) (j G w : Int))
        (fun w => by unfold keep; split <;> omega) v
      simpa [keep,h,g,mass,complement,j,a] using z
    · rw [mass_symm]
      have z := member_le (f := fun w => keep (¬ active G w) (a G w : Int))
        (fun w => by unfold keep; split <;> omega) v
      change keep (¬active G v) (a G v : Int) ≤
        Exterior41.total (fun w => keep (¬active G w) (a G w : Int)) at z
      rw [show keep (¬active G v) (a G v : Int) = (a G v : Int) by rw [keep,if_pos h]] at z
      rw [g,if_neg h]
      exact z
  unfold deficit E
  have := debt_identity G
  have := crossing_identity k
  omega

structure Region (G : Host) : Prop where
  count32 : highCount G = 32
  bottom : 27 ≤ supportSize G
  top : supportSize G ≤ 35
  lo : 18 ≤ E G
  hi : E G ≤ 102
  parity : E G % 2 = 0
  density : (supportSize G : Int) < 2 * E G
  cross : crossing G ≤ deficit G
  coarsest : deficit G ≤ 175

structure Small (G : Host) : Prop extends Region G where
  small : E G ≤ 20
  span : ∀ Q, Witness G Q → order Q = supportSize G

structure Window (G : Host) : Prop extends Small G where
  levels : E G = 18 ∨ E G = 20
  positive : 1 ≤ activeFive G
  upper : deficit G ≤ 7
  crossings : crossing G ≤ 7
  lower : (supportSize G : Int) - activeFive G ≤ debt G
  cost : debt G ≤ 5 * ((supportSize G : Int) - activeFive G)

/-- These are graph-side inequalities only. upperLoss comes from UpperFloor,
and loss from Order67Lower30/Floor under the weighted flag. -/
structure GraphRows (G : Host) (d : Data G) : Prop where
  upper : Region G → 22 ≤ E G → 87 * 1336 ≤ weighted G d d.upperLoss
  exterior26 : Region G → 22 ≤ E G → E G ≤ 26 → deficit G ≤ 7 →
    87 * 1336 ≤ exterior G d
  previous : Small G → 87 * 1336 ≤ weighted G d d.loss
  roots : Small G → 0 ≤ allHigh G d
  selection : Window G → ∀ c ∈ cards, c.Fits (E G) (supportSize G) (activeFive G) →
    SelectionRow G c

def Bound (value target upper : Int) := scale * (value - target) ≤ upper

/-- The eight Upper32, seven Boundary and fifteen retained Check33 price
inequalities. Each field still needs the indicated dual proof AND its
host lift. In particular, small keeps the independent legacy constraint,
and the auxiliary objectives keep their weighted premise. -/
structure Prices (G : Host) (d : Data G) : Prop where
  full104 : Bound (full G) 104 (-68857238)
  debt8 : Region G → 22 ≤ E G → E G ≤ 26 → 8 ≤ deficit G →
    Bound (weighted G d d.upperLoss) (87 * 1336) (-87410682530)
  small : Region G → 22 ≤ E G → E G ≤ 26 → deficit G ≤ 7 →
    87 * 1336 ≤ weighted G d d.upperLoss →
    Bound (exterior G d) (87 * 1336) (-19701365995)
  mid : Region G → 28 ≤ E G → E G ≤ 30 →
    Bound (weighted G d d.upperLoss) (87 * 1336) (-24413025975)
  large : Region G → 32 ≤ E G → E G ≤ 34 →
    Bound (weighted G d d.upperLoss) (87 * 1336) (-45262238067)
  first : Region G → 36 ≤ E G → E G ≤ 38 →
    Bound (weighted G d d.upperLoss) (87 * 1336) (-52651459847)
  last : Region G → 40 ≤ E G → E G ≤ 46 →
    Bound (weighted G d d.upperLoss) (87 * 1336) (-33389569853)
  tail : Region G → 48 ≤ E G → E G ≤ 102 →
    Bound (weighted G d d.upperLoss) (87 * 1336) (-46823329610)
  noFive : Small G → activeFive G = 0 → (supportSize G : Int) ≤ debt G →
    Bound (weighted G d d.loss) (87 * 1336) (-72822333086)
  debtTen : Small G → 1 ≤ activeFive G → 10 ≤ deficit G →
    Bound (weighted G d d.loss) (87 * 1336) (-79375330770)
  fiveCount : Small G → 1 ≤ activeFive G → 8 ≤ deficit G → deficit G ≤ 9 →
    87 * 1336 ≤ weighted G d d.loss →
    Bound (-1000 * (activeFive G : Int)) (-4000) (-55088456228)
  widthCap : Small G → 1 ≤ activeFive G → 8 ≤ deficit G → deficit G ≤ 9 →
    87 * 1336 ≤ weighted G d d.loss →
    Bound (1000 * width G) 1356000 (-116901593177)
  lowWidth : Small G → 8 ≤ deficit G → deficit G ≤ 9 → 5 ≤ activeFive G →
    0 ≤ width G → width G ≤ 1348 →
    Bound (weighted G d d.loss) (87 * 1336) (-324693582)
  midWidth : Small G → 8 ≤ deficit G → deficit G ≤ 9 → 5 ≤ activeFive G →
    width G = 1350 →
    Bound (weighted G d d.loss) (87 * 1336) (-14233877357)
  highWidth : Small G → 8 ≤ deficit G → deficit G ≤ 9 → 1 ≤ activeFive G →
    1352 ≤ width G → width G ≤ 1354 →
    Bound (weighted G d d.loss) (87 * 1336) (-8074568016)
  final : Window G → ∀ c ∈ cards, c.Fits (E G) (supportSize G) (activeFive G) →
    bill G d c ≤ c.gap + c.correction

variable {d : Data G}

theorem enter (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : highCount G = 32) (floor : WitnessCore.OrderFloor G 27)
    (rank : RankBound G) (density : (supportSize G : Int) < 2 * E G)
    (price : Bound (full G) 104 (-68857238)) : Region G := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have lo : 27 ≤ order Q := floor Q w
  have hi : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  have top := support_bound k cap
  have lower : 18 ≤ E G := atLeast18 k bad floor rank density
  have even : E G % 2 = 0 := internal_even G
  have cross : full G = E G + crossing G := crossing_identity k
  have := crossing_nonneg G
  have := full_le_debt k cap
  have := debt_upper G
  unfold Bound scale at price
  refine ⟨h,by omega,by omega,lower,by omega,internal_even G,density,?_,?_⟩ <;>
    unfold deficit <;> omega

theorem toTwenty (s : Region G) (graph : GraphRows G d) (prices : Prices G d) :
    E G ≤ 20 := by
  have even := s.parity
  apply Classical.byContradiction
  intro high
  have h : 22 ≤ E G := by omega
  have ok := graph.upper s h
  by_cases b : E G ≤ 26
  · have z : deficit G ≤ 7 := by
      apply Classical.byContradiction
      intro bigger
      exact exclude (prices.debt8 s h b (by omega)) (by decide) ok
    exact exclude (prices.small s h b z ok) (by decide) (graph.exterior26 s h b z)
  by_cases c : E G ≤ 30
  · exact exclude (prices.mid s (by omega) c) (by decide) ok
  by_cases f : E G ≤ 34
  · exact exclude (prices.large s (by omega) f) (by decide) ok
  by_cases i : E G ≤ 38
  · exact exclude (prices.first s (by omega) i) (by decide) ok
  by_cases l : E G ≤ 46
  · exact exclude (prices.last s (by omega) l) (by decide) ok
  exact exclude (prices.tail s (by omega) s.hi) (by decide) ok

theorem boundary (k : K4Free G) (cap : Cap G) (s : Small G)
    (graph : GraphRows G d) (prices : Prices G d) : Window G := by
  have lb := debt_lower k cap
  have ok := graph.previous s
  have pos : 1 ≤ activeFive G := by
    apply Classical.byContradiction
    intro z
    exact exclude (prices.noFive s (by omega) (by omega)) (by decide) ok
  have lt : deficit G ≤ 9 := by
    apply Classical.byContradiction
    intro z
    exact exclude (prices.debtTen s pos (by omega)) (by decide) ok
  have last : deficit G ≤ 7 := by
    apply Classical.byContradiction
    intro z
    have more : 8 ≤ deficit G := by omega
    have cf := prices.fiveCount s pos more lt ok
    have cw := prices.widthCap s pos more lt ok
    unfold Bound scale at cf cw
    obtain ⟨nonneg,even⟩ := width_even G
    have five : 5 ≤ activeFive G := by omega
    have upper : width G ≤ 1354 := by omega
    by_cases lo : width G ≤ 1348
    · exact exclude (prices.lowWidth s more lt five nonneg lo) (by decide) ok
    by_cases mid : width G = 1350
    · exact exclude (prices.midWidth s more lt five mid) (by decide) ok
    exact exclude (prices.highWidth s more lt pos (by omega) upper) (by decide) ok
  have := s.parity
  have := s.lo
  have := s.small
  exact ⟨s,by omega,pos,last,Int.le_trans s.cross last,lb,debt_five G⟩

theorem reach (k : K4Free G) (bad : ¬ Colourable (marked G)) (rank : RankBound G)
    (s : Window G) : ∃ c ∈ cards, c.Fits (E G) (supportSize G) (activeFive G) := by
  have levels := s.levels
  have low := s.lo
  have l := crossing_nonneg G
  have x := s.cross
  unfold deficit at x
  have skip : (E G).toNat = 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
    fun _ => skipMiddle k bad rank (show E G ≤ 18 by omega) s.span
  have cost := s.cost
  have retained := cover (e := (E G).toNat) (d := (debt G).toNat)
    (by omega) s.bottom s.top skip (by omega) s.positive (by omega)
  have result := find_card retained
  rw [Int.toNat_of_nonneg (show 0 ≤ E G by omega)] at result
  exact result

theorem exclude32 (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : highCount G = 32) (floor : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (density : (supportSize G : Int) < 2 * exc (J G))
    (span : exc (J G) ≤ 20 → ∀ Q, Witness G Q → order Q = supportSize G)
    (data : Data G) (graph : GraphRows G data) (prices : Prices G data) : False := by
  have s := enter k cap bad h floor rank density prices.full104
  have small := toTwenty s graph prices
  have tiny : Small G := ⟨s, small, span small⟩
  have area := boundary k cap tiny graph prices
  obtain ⟨c,hc,fit⟩ := reach k bad rank area
  have lower := charged (graph.selection area c hc fit) (graph.previous tiny) (graph.roots tiny)
  have upper := prices.final area c hc fit
  exact Int.not_lt_of_ge (Int.le_trans lower upper) (negative hc)

end
end Erdos151.Order67.LowerPrices.Selection
