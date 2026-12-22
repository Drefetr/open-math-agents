import Order67NineHighCutScan

/-! Soundness of the nine-high packed obstruction checker. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem nine_high_effective_mono {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {lo hi : Fin 9 → Nat} (hle : ∀ v, lo v ≤ hi v) (S : Finset (Fin 9)) :
    nineHighProjectedEffectiveCap B lo S ≤ nineHighProjectedEffectiveCap B hi S := by
  have hSum : (∑ v ∈ S, lo v) ≤ ∑ v ∈ S, hi v := sum_le_sum fun v _ => hle v
  unfold nineHighProjectedEffectiveCap
  omega

private theorem nine_high_candidate_mono {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {lo hi : Fin 9 → Nat} (hle : ∀ v, lo v ≤ hi v) {S : Finset (Fin 9)}
    (h : NineHighProjectedCandidate B lo S) : NineHighProjectedCandidate B hi S :=
  ⟨h.1, h.2.1, h.2.2.trans (nine_high_effective_mono hle S)⟩

private theorem nine_high_retention_mono {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {lo hi : Fin 9 → Nat} (hle : ∀ v, lo v ≤ hi v) {u : Fin 9} {S : Finset (Fin 9)}
    (h : NineHighProjectedRetention B lo u S) : NineHighProjectedRetention B hi u S := by
  have hSum : (∑ v ∈ S, (lo v + B.degree v)) ≤ ∑ v ∈ S, (hi v + B.degree v) :=
    sum_le_sum fun v _ => Nat.add_le_add_right (hle v) _
  have hEffective := nine_high_effective_mono (B := B) hle S
  unfold NineHighProjectedRetention at h ⊢
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3.trans (hle u), h4, by omega, by omega⟩

private theorem nine_high_pair_mono {B : SimpleGraph (Fin 9)} {lo hi : Fin 9 → Nat}
    (hle : ∀ v, lo v ≤ hi v) (hCap : ∀ v, hi v ≤ 6) {u v : Fin 9}
    (h : NineHighPairAvoidanceRequired B lo u v) : NineHighPairAvoidanceRequired B hi u v := by
  rcases h with hu | hv | ⟨hNonedge, hThree⟩
  · exact Or.inl (le_antisymm (hCap u) (hu ▸ hle u))
  · exact Or.inr (Or.inl (le_antisymm (hCap v) (hv ▸ hle v)))
  · exact Or.inr (Or.inr ⟨hNonedge, hThree.imp (fun h => h.trans (hle u)) (fun h => h.trans (hle v))⟩)

private theorem nine_high_triple_mono {B : SimpleGraph (Fin 9)} {lo hi : Fin 9 → Nat}
    (hle : ∀ v, lo v ≤ hi v) (hCap : ∀ v, hi v ≤ 6) {A : Finset (Fin 9)}
    (h : NineHighTripleAvoidanceRequired B lo A) : NineHighTripleAvoidanceRequired B hi A := by
  obtain ⟨u, hu, hSix⟩ := h
  exact ⟨u, hu, le_antisymm (hCap u) (hSix ▸ hle u)⟩

private def nineHighPackedLower (row : Fin 9 → Nat) (v : Fin 9) : Nat :=
  6 - nineHighPopcount (row v)

private def nineHighPackedUpper (row : Fin 9 → Nat) (v : Fin 9) : Nat :=
  min 6 (7 - nineHighPopcount (row v))

private theorem nine_high_profile_bounds {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    {c : Fin 9 → Nat} (h : NineHighProjectedProfile B c) :
    (∀ v, nineHighPackedLower row v ≤ c v) ∧ (∀ v, c v ≤ nineHighPackedUpper row v) := by
  constructor
  · intro v
    have hLower := (h.spokeBounds v).2.1
    rw [nineHighPackedLower, nine_high_packed_degree hAdj]
    omega
  · intro v
    obtain ⟨hc, _, hGrade⟩ := h.spokeBounds v
    rw [nineHighPackedUpper, nine_high_packed_degree hAdj]
    exact le_min hc (by omega)

private theorem nine_high_bounds_width (row : Fin 9 → Nat) (v : Fin 9) :
    nineHighPackedUpper row v ≤ nineHighPackedLower row v + 1 := by
  have h := min_le_right 6 (7 - nineHighPopcount (row v))
  unfold nineHighPackedUpper nineHighPackedLower
  omega

private def NineHighSourceCovers (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (c : Fin 9 → Nat) : Option (List NineHighMask) → Prop
  | none => True
  | some menu => ∀ S, NineHighProjectedCandidate B c S → ∃ m ∈ menu, atlasMaskOfNat 9 m.val = S

private def nineHighCheckSource (row : Fin 9 → Nat) (blocked : List (Fin 9)) (test : Nat → Bool) :
    Option (List NineHighMask) → Bool
  | none => nineHighScan row blocked test (List.finRange 9) 0
  | some menu => menu.all fun m => blocked.any (fun v => m.val.testBit v.val) || test m.val

private theorem nine_high_check_source_sound {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    {c : Fin 9 → Nat} {source : Option (List NineHighMask)} (hCovers : NineHighSourceCovers B c source)
    {A : List (Fin 9)} {test : Nat → Bool} (hCheck : nineHighCheckSource row A test source = true)
    {S : Finset (Fin 9)} (hCand : NineHighProjectedCandidate B c S)
    (hAvoids : Disjoint S A.toFinset) :
    ∃ m : NineHighMask, atlasMaskOfNat 9 m.val = S ∧ test m.val = true := by
  cases source with
  | none => exact nine_high_scan_complete hAdj hCand.2.1 hCand.1 hAvoids hCheck
  | some menu =>
    obtain ⟨m, hm, hS⟩ := hCovers S hCand
    have hBits : A.any (fun v => m.val.testBit v.val) = false := by
      apply List.any_eq_false.mpr
      intro v hv hBit
      have hvS : v ∈ S := hS ▸ (by simp [atlasMaskOfNat, hBit] : v ∈ atlasMaskOfNat 9 m.val)
      exact Finset.disjoint_left.mp hAvoids hvS (List.mem_toFinset.mpr hv)
    have hPass := List.all_eq_true.mp hCheck m hm
    exact ⟨m, hS, by simpa [hBits] using hPass⟩

private def nineHighNoAvoidance (row : Fin 9 → Nat) (source : Option (List NineHighMask))
    (hi : Fin 9 → Nat) (forbidden : List (Fin 9)) : Bool :=
  nineHighCheckSource row forbidden (fun m => !(decide (52 ≤ nineHighPackedEffective row hi m))) source

private theorem nine_high_no_avoidance_sound {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    {source : Option (List NineHighMask)} {c hi : Fin 9 → Nat} (hCovers : NineHighSourceCovers B c source)
    {A : List (Fin 9)} (hCheck : nineHighNoAvoidance row source hi A = true)
    {S : Finset (Fin 9)} (hCand : NineHighProjectedCandidate B c S) (hHi : ∀ x, c x ≤ hi x)
    (hAvoids : Disjoint S A.toFinset) : False := by
  obtain ⟨m, hmS, hNo⟩ := nine_high_check_source_sound hAdj hCovers hCheck hCand hAvoids
  have hEff := (nine_high_candidate_mono hHi hCand).2.2
  rw [← hmS, ← nine_high_packed_effective hAdj] at hEff
  simp [hEff] at hNo

inductive NineHighColorTree
  | single (u : Fin 9)
  | pair (u v : Fin 9)
  | triple (u v w : Fin 9)
  | retain (u : Fin 9)
  | split (v : Fin 9) (lower upper : NineHighColorTree)

private def NineHighColorTree.check (B : SimpleGraph (Fin 9)) [DecidableRel B.Adj]
    (row : Fin 9 → Nat) (source : Option (List NineHighMask)) (lo hi : Fin 9 → Nat) : NineHighColorTree → Bool
  | .single u => nineHighNoAvoidance row source hi [u]
  | .pair u v =>
    decide (u ≠ v ∧ NineHighPairAvoidanceRequired B lo u v) &&
      nineHighNoAvoidance row source hi [u, v]
  | .triple u v w =>
    let A : Finset (Fin 9) := [u, v, w].toFinset
    decide (A.card = 3 ∧ NineHighTripleAvoidanceRequired B lo A) &&
      nineHighNoAvoidance row source hi [u, v, w]
  | .retain u =>
    decide (7 ≤ lo u + nineHighPopcount (row u)) &&
      nineHighCheckSource row [u] (fun m => !(decide (52 ≤ nineHighPackedEffective row hi m)) ||
        !(decide (NineHighPackedRetention row hi u m))) source
  | .split v lower upper =>
    lower.check B row source lo (Function.update hi v (lo v)) &&
      upper.check B row source (Function.update lo v (hi v)) hi

private theorem nine_high_color_tree_sound {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    {c : Fin 9 → Nat} (h : NineHighProjectedProfile B c) {source : Option (List NineHighMask)}
    (hCovers : NineHighSourceCovers B c source)
    (tree : NineHighColorTree) {lo hi : Fin 9 → Nat} (hLo : ∀ v, lo v ≤ c v)
    (hHi : ∀ v, c v ≤ hi v) (hWidth : ∀ v, hi v ≤ lo v + 1)
    (hCheck : tree.check B row source lo hi = true) : False := by
  induction tree generalizing lo hi with
  | single u =>
    obtain ⟨S, hS, hu⟩ := h.avoidSingle u
    have hAvoid : Disjoint S ([u] : List (Fin 9)).toFinset := by simpa using hu
    exact nine_high_no_avoidance_sound hAdj hCovers hCheck hS hHi hAvoid
  | pair u v =>
    simp only [NineHighColorTree.check, Bool.and_eq_true] at hCheck
    have hRequired : u ≠ v ∧ NineHighPairAvoidanceRequired B lo u v := of_decide_eq_true hCheck.1
    have hActual := nine_high_pair_mono hLo (fun x => (h.spokeBounds x).1) hRequired.2
    obtain ⟨S, hS, hu, hv⟩ := h.avoidPair u v hRequired.1 hActual
    have hAvoid : Disjoint S ([u, v] : List (Fin 9)).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hx hxF
      have hxPair : x = u ∨ x = v := by simpa using hxF
      rcases hxPair with rfl | rfl
      · exact hu hx
      · exact hv hx
    exact nine_high_no_avoidance_sound hAdj hCovers hCheck.2 hS hHi hAvoid
  | triple u v w =>
    let A : Finset (Fin 9) := [u, v, w].toFinset
    simp only [NineHighColorTree.check, Bool.and_eq_true] at hCheck
    have hRequired : A.card = 3 ∧ NineHighTripleAvoidanceRequired B lo A := of_decide_eq_true hCheck.1
    have hActual := nine_high_triple_mono hLo (fun x => (h.spokeBounds x).1) hRequired.2
    obtain ⟨S, hS, hAvoid⟩ := h.avoidTriple A hRequired.1 hActual
    exact nine_high_no_avoidance_sound hAdj hCovers hCheck.2 hS hHi hAvoid
  | retain u =>
    simp only [NineHighColorTree.check, Bool.and_eq_true] at hCheck
    have hRequired : 7 ≤ lo u + nineHighPopcount (row u) := of_decide_eq_true hCheck.1
    rw [nine_high_packed_degree hAdj] at hRequired
    have hLower := hLo u
    have hUpper := (h.spokeBounds u).2.2
    have hSeven : c u + B.degree u = 7 := by omega
    obtain ⟨S, hS, hu, hRetain⟩ := h.retainCenter u hSeven
    have hAvoid : Disjoint S ([u] : List (Fin 9)).toFinset := by simpa using hu
    obtain ⟨m, hmS, hNo⟩ := nine_high_check_source_sound hAdj hCovers hCheck.2 hS hAvoid
    have hEff := (nine_high_candidate_mono hHi hS).2.2
    rw [← hmS, ← nine_high_packed_effective hAdj] at hEff
    have hRetainHi := nine_high_retention_mono hHi hRetain
    have hPackRetain := (nine_high_packed_retention_iff hAdj hi u m.val).mpr (hmS.symm ▸ hRetainHi)
    simp [hEff, hPackRetain] at hNo
  | split v lower upper ihLower ihUpper =>
    simp only [NineHighColorTree.check, Bool.and_eq_true] at hCheck
    by_cases he : c v = lo v
    · apply ihLower hLo ?_ ?_ hCheck.1
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self, he]
        · simpa [Function.update_of_ne hx] using hHi x
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self]
          omega
        · simpa [Function.update_of_ne hx] using hWidth x
    · have hEq : c v = hi v := by
        have hLower := hLo v
        have hUpper := hHi v
        have hOne := hWidth v
        omega
      apply ihUpper ?_ hHi ?_ hCheck.2
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self, hEq]
        · simpa [Function.update_of_ne hx] using hLo x
      · intro x
        by_cases hx : x = v
        · subst x
          rw [Function.update_self]
          omega
        · simpa [Function.update_of_ne hx] using hWidth x

private def nineHighMenuWord : List NineHighMask → Nat
  | [] => 0
  | m :: menu => 2 ^ m.val ||| nineHighMenuWord menu

private theorem nine_high_menu_word_iff (menu : List NineHighMask) (m : NineHighMask) :
    (nineHighMenuWord menu).testBit m.val = true ↔ m ∈ menu := by
  induction menu with
  | nil => simp [nineHighMenuWord]
  | cons n menu ih =>
    have he : n.val = m.val ↔ m = n :=
      ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    simp only [nineHighMenuWord, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, he, ih, List.mem_cons]

private def nineHighMenuCheck (row : Fin 9 → Nat) (menu : List NineHighMask) : Bool :=
  let word := nineHighMenuWord menu
  nineHighScan row [] (fun m => word.testBit m || !(decide (52 ≤ nineHighPackedEffective row
    (nineHighPackedUpper row) m))) (List.finRange 9) 0

inductive NineHighAtlasCertificate
  | degree (v : Fin 9)
  | direct (tree : NineHighColorTree)
  | colored (menu : List NineHighMask) (tree : NineHighColorTree)

/-- Test one untrusted certificate against its row. -/
def NineHighAtlasCertificate.check (rows : Array Nat) (cert : NineHighAtlasCertificate) : Bool :=
  let B := atlasGraphOfRows (n := 9) rows
  let row := nineHighPackedRow rows
  nineHighPackedRowsCheck rows && match cert with
  | .degree v => decide (7 < nineHighPopcount (row v))
  | .direct tree => tree.check B row none (nineHighPackedLower row) (nineHighPackedUpper row)
  | .colored menu tree => nineHighMenuCheck row menu &&
      tree.check B row (some menu) (nineHighPackedLower row) (nineHighPackedUpper row)

theorem nine_high_atlas_certificate_sound {rows : Array Nat} {cert : NineHighAtlasCertificate}
    (hCheck : cert.check rows = true) (c : Fin 9 → Nat) :
    ¬ NineHighProjectedProfile (atlasGraphOfRows rows) c := by
  intro h
  let B := atlasGraphOfRows (n := 9) rows
  let row := nineHighPackedRow rows
  simp only [NineHighAtlasCertificate.check, Bool.and_eq_true] at hCheck
  have hAdj := nine_high_packed_rows_sound hCheck.1
  obtain ⟨hLo, hHi⟩ := nine_high_profile_bounds hAdj h
  cases cert with
  | degree v =>
    have hD : 7 < nineHighPopcount (row v) := of_decide_eq_true hCheck.2
    rw [nine_high_packed_degree hAdj] at hD
    have hBound := (h.spokeBounds v).2.2
    omega
  | direct tree =>
    exact nine_high_color_tree_sound hAdj h (source := none) True.intro tree hLo hHi
      (nine_high_bounds_width row) hCheck.2
  | colored menu tree =>
    have hPair : nineHighMenuCheck row menu = true ∧
        tree.check B row (some menu) (nineHighPackedLower row) (nineHighPackedUpper row) = true := by
      have hBoth := hCheck.2
      change (nineHighMenuCheck row menu &&
        tree.check B row (some menu) (nineHighPackedLower row) (nineHighPackedUpper row)) = true at hBoth
      simpa only [Bool.and_eq_true] using hBoth
    have hMenu (S : Finset (Fin 9)) (hS : NineHighProjectedCandidate B c S) :
        ∃ m ∈ menu, atlasMaskOfNat 9 m.val = S := by
      obtain ⟨m, hm, hmPass⟩ := nine_high_scan_complete hAdj hS.2.1 hS.1 (by simp) hPair.1
      have hCand := nine_high_candidate_mono hHi hS
      have hEff := hCand.2.2
      rw [← hm, ← nine_high_packed_effective hAdj] at hEff
      have hBit : decide (52 ≤ nineHighPackedEffective row (nineHighPackedUpper row) m.val) = true :=
        decide_eq_true hEff
      have hInMenu : (nineHighMenuWord menu).testBit m.val = true := by
        simpa only [hBit, Bool.not_true, Bool.or_false] using hmPass
      exact ⟨m, (nine_high_menu_word_iff menu m).mp hInMenu, hm⟩
    exact nine_high_color_tree_sound hAdj h (source := some menu) hMenu tree hLo hHi
      (nine_high_bounds_width row) hPair.2

end Erdos151.Order67
