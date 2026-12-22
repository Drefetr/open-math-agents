import order67_lean.comparisonfloors.Tables
import order67_lean.comparisonfloors.Boost

/-! Weighted comparisons in the three replays. Here j is the number of
deletions, starting at one. No premise on the active set or high count. -/
namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey

def theta : Nat → Int
  | 10 => 6
  | 11 => 16
  | 12 => 30
  | 13 => 44
  | _ => 0

abbrev Line := Int × Int × Int

def strongPay : List Nat :=
  [37224,35665,34164,32665,31135,29692,28130,26706,25371,24020,22612,21354]

def weakPay : List Nat :=
  [36943,35466,33976,32542,31040,29589,28130,26706,25371,24020,22612,21354]

def boostPay : List Nat :=
  [36960,35466,33976,32542,31040,29589,28130,26706,25371,24020,22612,21354]

def strongLines : List Line :=
  [(1,1,564),(158,153,83948),(55,52,27758),(158,145,75180),(55,49,24606),
   (58,51,24824),(29,24,11252),(58,51,23084),(29,24,10498),(58,49,20648),
   (29,26,10498),(58,49,19024)]

def weakLines : List Line :=
  [(110,108,60452),(158,151,82388),(110,102,54148),(58,53,27376),(158,138,69088),
   (110,94,45596),(58,48,22504),(58,51,23084),(58,48,20996),(58,49,20648),
   (58,52,20996),(58,49,19024)]

def boostLines : List Line :=
  [(1,1,560),(158,151,82388),(110,102,54148),(58,53,27376),(158,138,69088),
   (110,94,45596),(58,48,22504),(58,51,23084),(58,48,20996),(58,49,20648),
   (58,52,20996),(58,49,19024)]

def checkPay (r pay : List Nat) (lines : List Line) : Bool :=
  decide (pay.length = 12 ∧ lines.length = 12) &&
  (List.range 12).all fun i =>
    let l := lines.getD i (0,0,0)
    let n := 66-i
    decide (0 ≤ l.1 ∧ 0 < l.2.1 ∧ l.2.1 * ((val pay i : Int)-1) < (n : Int)*l.2.2) &&
      price 12 n r theta 58 l.1 l.2.1 l.2.2

theorem terminal {r pay : List Nat} {lines : List Line} (prev : Valid 12 r)
    (pass : checkPay r pay lines = true) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 12)
    {F : Host} {P : Set67} (tf : TF F) (cap : Bound F P 13) (size : count P = 67-j) :
    (val pay (j-1) : Int) + bill F P theta ≤ 58 * mass F P P := by
  let l := lines.getD (j-1) (0,0,0)
  simp only [checkPay,Bool.and_eq_true,List.all_eq_true,List.mem_range] at pass
  obtain ⟨q,ok⟩ := pass.2 (j-1) (by omega)
  have z : 0 ≤ l.1 ∧ 0 < l.2.1 ∧ l.2.1 * ((val pay (j-1) : Int)-1) <
      ((66-(j-1) : Nat) : Int) * l.2.2 := of_decide_eq_true q
  have sz : count P = 66-(j-1) := by omega
  have bound := weighted prev tf cap sz z.1 ok
  have := Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le z.2.2 bound) (Int.le_of_lt z.2.1)
  omega

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem strongPass : checkPay strong12 strongPay strongLines = true := by decide +kernel
theorem weakPass : checkPay weak12 weakPay weakLines = true := by decide +kernel

theorem boostPass : checkPay boost12 boostPay boostLines = true := by decide +kernel

variable {G F : Host} {P : Set67} {c : Paint}

theorem fromComparison (cap : Cap G) (ok : ComparisonOK G P F) : Bound F P 13 :=
  fun A s ind => cap _ (ok.safe A s ind)

theorem live (h : Nine) (g : Ten) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 12)
    (cap : Cap G) (ok : ComparisonOK G P F) (size : count P = 67-j) :
    (val strongPay (j-1) : Int) + bill F P theta ≤ 58 * mass F P P :=
  terminal (validStrong12 h g) strongPass lo hi ok.triangleFree (fromComparison cap ok) size

theorem liveWeak (h : Nine) (g : Elementary) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 12)
    (cap : Cap G) (ok : ComparisonOK G P F) (size : count P = 67-j) :
    (val weakPay (j-1) : Int) + bill F P theta ≤ 58 * mass F P P :=
  terminal (validWeak12 h g) weakPass lo hi ok.triangleFree (fromComparison cap ok) size

theorem liveBoost (h : Nine) (g : Elementary) (z : Improvements) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 12)
    (cap : Cap G) (ok : ComparisonOK G P F) (size : count P = 67-j) :
    (val boostPay (j-1) : Int) + bill F P theta ≤ 58 * mass F P P :=
  terminal (validBoost12 h g z) boostPass lo hi ok.triangleFree (fromComparison cap ok) size

/-- The actual order-66 selection row with the extra gain at degree thirteen.
F may come from any selection for which ComparisonOK has been proved. -/
theorem selection (h : Nine) (g : Ten) (cap : Cap G) (ok : ComparisonOK G P F)
    (size : count P = 66) :
    37224 + bill F P theta + 6*(count (fun x => P x ∧ into F P x = 13) : Int) ≤
      116 * edges (cut F P) := by
  let ext := fun d => theta d + if d = 13 then 6 else 0
  have chk : price 12 66 strong12 ext 58 1 1 564 = true := by decide +kernel
  have w := weighted (validStrong12 h g) ok.triangleFree (fromComparison cap ok) size
    (by decide : (0 : Int) ≤ 1) chk
  have eq : bill F P ext = bill F P theta + 6*(count (fun x => P x ∧ into F P x = 13) : Int) := by
    unfold bill
    rw [Int.mul_comm 6,← total_keep,← total_add]
    apply total_congr
    intro x
    by_cases a : P x <;> by_cases b : into F P x = 13 <;> simp [ext,keep,a,b] <;> grind
  rw [eq,mass_edges] at w
  omega

def slackFee : Nat → Int
  | 10 => 6
  | 11 => 18
  | 12 => 32
  | 13 => 46
  | _ => 0

/-- The alternative slack row for H=31. -/
theorem selectionBoost (h : Nine) (g : Elementary) (z : Improvements) (cap : Cap G) (ok : ComparisonOK G P F)
    (size : count P = 66) :
    36960 + bill F P slackFee + 6*(count (fun x => P x ∧ into F P x = 13) : Int) ≤
      116 * edges (cut F P) := by
  let ext := fun d => slackFee d + if d = 13 then 6 else 0
  have chk : price 12 66 boost12 ext 58 1 1 560 = true := by decide +kernel
  have w := weighted (validBoost12 h g z) ok.triangleFree (fromComparison cap ok) size
    (by decide : (0 : Int) ≤ 1) chk
  have eq : bill F P ext = bill F P slackFee + 6*(count (fun x => P x ∧ into F P x = 13) : Int) := by
    unfold bill
    rw [Int.mul_comm 6,← total_keep,← total_add]
    apply total_congr
    intro x
    by_cases a : P x <;> by_cases b : into F P x = 13 <;> simp [ext,keep,a,b] <;> grind
  rw [eq,mass_edges] at w
  omega


theorem replaceFloor {s n b : Nat} {xs : List Nat} (prev : Valid s xs) (fl : Floor s n b)
    (h : n < xs.length) : Valid s (xs.set n b) := by
  intro i
  by_cases e : n = i
  · subst i
    simpa [val,List.getD,h] using fl
  · simpa [val,List.getD,List.getElem?_set_ne e] using prev i

/-- Catalogue.md and Structure.md give a short route to the remaining
order-39 premise by two-neighbourhood counting. -/
theorem via39 (p : Floor 10 39 113) :
    Floor 12 55 216 ∧ Floor 12 56 227 ∧ Floor 13 67 325 := by
  have a := replaceFloor validCore10 p (by decide)
  have b : Floor 11 46 152 :=
    step (ambient 10) a (a := 4) (c := 125) (by decide +kernel)
  have c : Floor 11 47 162 :=
    step (ambient 10) a (a := 6) (c := 120) (by decide +kernel)
  have d := replaceFloor (replaceFloor validCore11 b (by decide)) c (by decide)
  have e : Floor 12 55 216 :=
    step (ambient 11) d (a := 5) (c := 176) (by decide +kernel)
  have f : Floor 12 56 227 :=
    step (ambient 11) d (a := 7) (c := 170) (by decide +kernel)
  have g := replaceFloor (replaceFloor validCore12 e (by decide)) f (by decide)
  exact ⟨e,f,step (ambient 12) g (a := 9) (c := 237) (by decide +kernel)⟩

/-- The small part of the historical TriangleSeven and TriangleTwelve rows
sufficient on top of the new Init-only derivation. -/
theorem viaTwelve (p : Floor 12 56 227) (q : Floor 12 57 240) (r : Floor 12 58 251) :
    Floor 13 67 326 :=
  step (ambient 12) (replaceFloor (replaceFloor (replaceFloor validCore12 p (by decide))
    q (by decide)) r (by decide)) (a := 6) (c := 267) (by decide +kernel)

end Erdos151.Order67.ComparisonFloors
