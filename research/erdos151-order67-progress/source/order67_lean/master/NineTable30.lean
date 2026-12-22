import order67_lean.master.NineCeiling30

/-! Suggested masks cover the actual tens. Each suggestion must pass
the closed-star test before its use in either price system. -/
namespace Erdos151.Order67.Master.Thirty
open PathRank Price30
open private fast fast_eq from order67_lean.pathrank.SeedSlack

def options (g : Group) (m : Nat) : List Nat :=
  if m = 383 ∧ g.rows = [92, 224, 385, 161, 161, 282, 259, 30, 100] then [382, 351] else
  if m = 485 ∧ g.rows = [84, 224, 385, 160, 161, 282, 259, 30, 100] then [484] else
  if m = 367 ∧ g.rows = [92, 224, 385, 33, 161, 282, 259, 22, 100] then [359, 303, 364] else
  if m = 379 ∧ g.rows = [92, 224, 385, 33, 161, 282, 259, 22, 100] then [377, 347, 370] else
  if m = 381 ∧ g.rows = [92, 224, 385, 33, 161, 282, 259, 22, 100] then [380, 377, 357] else
  if m = 223 ∧ g.rows = [88, 448, 224, 385, 161, 276, 7, 30, 42] then [221, 219, 215] else
  if m = 383 ∧ g.rows = [88, 448, 224, 385, 161, 276, 7, 30, 42] then [350, 63] else
  if m = 446 ∧ g.rows = [88, 448, 224, 385, 161, 276, 7, 30, 42] then [444, 442, 438] else
  if m = 481 ∧ g.rows = [88, 448, 224, 385, 161, 276, 7, 30, 42] then [353] else
  if m = 367 ∧ g.rows = [88, 320, 224, 385, 161, 276, 7, 28, 42] then [303, 111, 362] else
  if m = 126 ∧ g.rows = [88, 320, 224, 385, 33, 276, 7, 12, 42] then [124] else
  if m = 235 ∧ g.rows = [88, 320, 224, 385, 33, 276, 7, 12, 42] then [234] else
  if m = 287 ∧ g.rows = [88, 320, 224, 385, 33, 276, 7, 12, 42] then [286] else
  if m = 423 ∧ g.rows = [88, 320, 224, 385, 33, 276, 7, 12, 42] then [421] else
  if m = 469 ∧ g.rows = [88, 320, 224, 385, 33, 276, 7, 12, 42] then [468] else
  if m = 504 ∧ g.rows = [88, 320, 224, 385, 33, 276, 7, 12, 42] then [496] else
  [m]

noncomputable def compareAt (g : Group) (m t : Nat) : Bool :=
  let cheap := decide (charge false g m t ≤ 31 + 2*(fast g.rows.length t : Int))
  let bill := charge true g m t
  (decide (bill ≤ 28) && cheap) ||
    ((t == 0 || decide (bill ≤ 45)) &&
      (options g m).any fun u => t &&& u == t && test g m u)

noncomputable def verify (g : Group) (m : Nat) :=
  !g.accept m || !PriceSmall.valid g m ||
    (decide (ceiling true g m ≤ 28 ∧ ceiling false g m ≤ 31) ||
    (decide (m < 512) &&
      (List.range 512).all fun t => t &&& m != t || compareAt g m t))

noncomputable def covers (l h : Nat) (g : Group) : Bool :=
  g.rows.length != 9 || g.masks.all fun m =>
    decide (min m 511 < l ∨ h ≤ min m 511) || verify g m

theorem join {gs : List Group} {l m h : Nat}
    (low : gs.all (covers l m) = true) (high : gs.all (covers m h) = true) :
    gs.all (covers l h) = true := by
  simp only [List.all_eq_true,covers,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at low high ⊢
  intro g hg
  by_cases eq : g.rows.length ≠ 9
  · exact .inl eq
  right
  intro t ht
  by_cases lt : min t 511 < m
  · exact (((low g hg).resolve_left eq) t ht).imp_left fun _ => by omega
  exact (((high g hg).resolve_left eq) t ht).imp_left fun _ => by omega

end Erdos151.Order67.Master.Thirty
