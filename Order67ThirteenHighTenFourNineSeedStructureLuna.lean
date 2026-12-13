import Order67ThirteenHighTenFiveLowEqualityLuna
import Order67ThirteenHighTenFourRetained
import Order67ThirteenHighSpokeBalance

/-! The four retained grade-ten neighbors saturate the ten-order spoke loss. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {u : Fin 67}

/-- A grade-nine high vertex with four bare high neighbors and six ordinary
low contacts has a retained ten whose four high anchors are all grade ten,
five-spoke; every other high has at least two bare contacts into that quartet. -/
theorem four_nine_seed_saturates
    (c : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (cut : SixSpokesAboveEight G) (hu : u ∈ H)
    (hu9 : bareDegree G u = 9) (hu4 : bareContacts G H u = 4)
    (hLow : 6 ≤ ordinaryContacts G (lows H) u) :
    let P := H.filter (Bare G u)
    (∀ v ∈ P, bareDegree G v = 10 ∧ spokes G H v = 5 ∧ bareContacts G H v = 5) ∧
    (∀ v ∈ H \ insert u P, 2 ≤ bareContacts G P v) := by
  classical
  let P := H.filter (Bare G u)
  obtain ⟨T,hTind,hTcard,hTfour,hRow⟩ := four_seed c hu4 (Or.inr ⟨hu9,hLow⟩)
  have hPcard : P.card = 4 := by
    have hProw : P = bareRow G u ∩ H := by
      ext v
      simp [P,bareRow,and_comm]
    rw [hProw]
    exact (bare_row_cut (G := G) (H := H) u).2.trans hu4
  have hPsub : P ⊆ T ∩ H := by
    intro v hv
    have hvBare : Bare G u v := (mem_filter.mp hv).2
    have hvRow : v ∈ bareRow G u := mem_filter.mpr ⟨mem_univ _,hvBare⟩
    exact mem_inter.mpr ⟨hRow hvRow,(mem_filter.mp hv).1⟩
  have hTinter : T ∩ H = P := by
    have hcardle : (T ∩ H).card ≤ P.card := by rw [hTfour,hPcard]
    exact (Finset.eq_of_subset_of_card_le hPsub hcardle).symm
  have hUne : u ∉ P := by
    intro hup
    exact G.irrefl (mem_filter.mp hup).2.1
  have hUNotT : u ∉ T := by
    intro hUT
    have huTP : u ∈ T ∩ H := mem_inter.mpr ⟨hUT,hu⟩
    have : u ∈ P := by simpa [hTinter] using huTP
    exact hUne this
  have hTcontactsU : 9 ≤ bareContacts G T u := by
    have hrowcard := TwelveHighUpper.bare_row_card (G := G) u
    have hsub : bareRow G u ⊆ T.filter (Bare G u) := by
      intro v hv
      exact mem_filter.mpr ⟨hRow hv,(mem_filter.mp hv).2⟩
    have hle : (bareRow G u).card ≤ (T.filter (Bare G u)).card := card_le_card hsub
    have hrowcard9 : (bareRow G u).card = 9 := hrowcard.trans hu9
    rw [hrowcard9] at hle
    simpa [bareContacts] using hle
  have hUSpokes : spokes G H u = 5 := by
    have hCut := bare_row_cut (G := G) (H := H) u
    rw [hu9,hu4] at hCut
    omega
  have hLowU : bareContacts G (T \ H) u = 5 := by
    have hLowSet : (T \ H).filter (Bare G u) = (lows H).filter (Bare G u) := by
      ext v
      simp only [mem_filter,mem_sdiff,lows]
      constructor
      · rintro ⟨⟨hvT,hvH⟩,hvBare⟩
        exact ⟨⟨mem_univ v,hvH⟩,hvBare⟩
      · rintro ⟨⟨_,hvNotH⟩,hvBare⟩
        have hvRow : v ∈ bareRow G u := mem_filter.mpr ⟨mem_univ _,hvBare⟩
        exact ⟨⟨hRow hvRow,hvNotH⟩,hvBare⟩
    have hEq : bareContacts G (T \ H) u = spokes G H u := by
      simpa [bareContacts,spokes] using congrArg Finset.card hLowSet
    omega
  have hPGrade : ∀ v ∈ P, bareDegree G v = 10 :=
    four_nine_tens c ha hu9 hu4 hLow
  have hPSpokes (v : Fin 67) (hv : v ∈ P) : spokes G H v ≤ 5 := by
    have hbudget := grade_budget c hH ha cut ((mem_filter.mp hv).1)
    rw [hPGrade v hv] at hbudget
    omega
  have hPDeficit : 8 ≤ ∑ v ∈ T ∩ H, (7 - spokes G H v) := by
    rw [hTinter]
    have : ∀ v ∈ P, 2 ≤ 7 - spokes G H v := by
      intro v hv
      have := hPSpokes v hv
      omega
    have hs := sum_le_sum this
    rw [sum_const, smul_eq_mul, hPcard] at hs
    omega
  have hLoss := maximum_spoke_loss c hH (Or.inl ha) cut hTind (by omega)
  have hLossLe : spokeLoss G H T ≤ 13 := by omega
  have hHULower : 5 ≤ ∑ v ∈ H \ T, bareContacts G (T \ H) v := by
    have hs := single_le_sum (s := H \ T) (f := bareContacts G (T \ H))
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu,hUNotT⟩)
    rw [hLowU] at hs
    exact hs
  have hOtherNonneg : 0 ≤ ∑ v ∈ T \ H, (5 - bareDegree G v) := Nat.zero_le _
  have hExteriorNonneg : 0 ≤ ∑ v ∈ H \ T, (2 - bareContacts G T v) := Nat.zero_le _
  have hLossLower : 13 ≤ spokeLoss G H T := by
    unfold spokeLoss
    omega
  have hLossExact : spokeLoss G H T = 13 := by omega
  have hLossExpand :
      (∑ v ∈ T ∩ H, (7 - spokes G H v)) +
        (∑ v ∈ T \ H, (5 - bareDegree G v)) +
        (∑ v ∈ H \ T, (2 - bareContacts G T v)) +
        (∑ v ∈ H \ T, bareContacts G (T \ H) v) = 13 := by
    simpa [spokeLoss] using hLossExact
  have hPsumExact : (∑ v ∈ P, (7 - spokes G H v)) = 8 := by
    have hPsumUpper : (∑ v ∈ T ∩ H, (7 - spokes G H v)) ≤ 8 := by
      have hlow : 0 ≤ ∑ v ∈ T \ H, (5 - bareDegree G v) := Nat.zero_le _
      have hext : 0 ≤ ∑ v ∈ H \ T, (2 - bareContacts G T v) := Nat.zero_le _
      omega
    rw [hTinter] at hPsumUpper hPDeficit
    omega
  have hPSpokesExact (v : Fin 67) (hv : v ∈ P) : spokes G H v = 5 := by
    have hpoint (z : Fin 67) (hz : z ∈ P) : 2 ≤ 7 - spokes G H z := by
      have := hPSpokes z hz
      omega
    have hsplit := Finset.sum_erase_add (s := P)
      (f := fun z => 7 - spokes G H z) hv
    have hrest := sum_le_sum (s := P.erase v) (fun z hz => hpoint z (mem_erase.mp hz).2)
    rw [sum_const, smul_eq_mul] at hrest
    rw [card_erase_of_mem hv, hPcard] at hrest
    have hsum : (∑ z ∈ P.erase v, (7 - spokes G H z)) + (7 - spokes G H v) = 8 := by
      calc
        _ = ∑ z ∈ P, (7 - spokes G H z) := hsplit
        _ = 8 := hPsumExact
    have := hPSpokes v hv
    omega
  have hPgradeFull : ∀ v ∈ P, bareDegree G v = 10 ∧
      spokes G H v = 5 ∧ bareContacts G H v = 5 := by
    intro v hv
    have hdeg := hPGrade v hv
    have hsp := hPSpokesExact v hv
    have hrow := bare_row_cut (G := G) (H := H) v
    rw [hdeg,hsp] at hrow
    have hcontact : bareContacts G H v = 5 := by omega
    exact ⟨hdeg,hsp,hcontact⟩
  have hPsumExactT : (∑ v ∈ T ∩ H, (7 - spokes G H v)) = 8 := by
    rw [hTinter]
    exact hPsumExact
  have hExtPoint (v : Fin 67) (hv : v ∈ H \ T) :
      2 - bareContacts G T v = 0 := by
    have hterm := single_le_sum (s := H \ T) (f := fun z => 2 - bareContacts G T z)
      (fun _ _ => Nat.zero_le _) hv
    have hPsum := hPsumExactT
    have hLowU := hHULower
    have hlowNonneg : 0 ≤ ∑ z ∈ T \ H, (5 - bareDegree G z) := Nat.zero_le _
    omega
  have hExtSumZero : (∑ z ∈ H \ T, (2 - bareContacts G T z)) = 0 := by
    apply sum_eq_zero
    intro z hz
    have := hExtPoint z hz
    omega
  have hLowSumExact : (∑ z ∈ H \ T, bareContacts G (T \ H) z) = 5 := by
    have hlowNonneg : 0 ≤ ∑ z ∈ T \ H, (5 - bareDegree G z) := Nat.zero_le _
    omega
  have hLowZero (v : Fin 67) (hv : v ∈ H \ T) (hvne : v ≠ u) :
      bareContacts G (T \ H) v = 0 := by
    have hterm := single_le_sum (s := H \ T) (f := bareContacts G (T \ H))
      (fun _ _ => Nat.zero_le _) hv
    have huTerm : bareContacts G (T \ H) u = 5 := hLowU
    have huMem : u ∈ H \ T := mem_sdiff.mpr ⟨hu,hUNotT⟩
    have hsplit := Finset.sum_erase_add (s := H \ T)
      (f := bareContacts G (T \ H)) huMem
    have hEraseExact :
        (∑ z ∈ (H \ T).erase u, bareContacts G (T \ H) z) +
          bareContacts G (T \ H) u = 5 := hsplit.trans hLowSumExact
    rw [huTerm] at hEraseExact
    have hrest : (∑ z ∈ (H \ T).erase u, bareContacts G (T \ H) z) ≤ 0 := by omega
    have hvErase : v ∈ (H \ T).erase u := mem_erase.mpr ⟨hvne,hv⟩
    have hsingle := single_le_sum (s := (H \ T).erase u)
      (f := bareContacts G (T \ H)) (fun _ _ => Nat.zero_le _) hvErase
    have hle := hsingle.trans hrest
    omega
  have hOutside (v : Fin 67) (hv : v ∈ H \ insert u P) : 2 ≤ bareContacts G P v := by
    have hvH := (mem_sdiff.mp hv).1
    have hvNotIns := (mem_sdiff.mp hv).2
    have hvNotT : v ∉ T := by
      intro hvT
      have hInInter : v ∈ T ∩ H := mem_inter.mpr ⟨hvT,hvH⟩
      have hvP : v ∈ P := by simpa [hTinter] using hInInter
      exact hvNotIns (mem_insert_of_mem hvP)
    have hvHT : v ∈ H \ T := mem_sdiff.mpr ⟨hvH,hvNotT⟩
    have hContactsT : 2 ≤ bareContacts G T v := by
      have := hExtPoint v hvHT
      omega
    have hLowZero' := hLowZero v hvHT (by
      intro he
      exact hvNotIns (by simpa [he] using (Finset.mem_insert_self u P)))
    have hpart := bareContacts_partition (G := G) (I := T) (H := H) v
    have hTH : T ∩ H = P := hTinter
    have hSplit : bareContacts G T v = bareContacts G P v + bareContacts G (T \ H) v := by
      have hpart' := hpart
      rw [hTH] at hpart'
      omega
    rw [hLowZero'] at hSplit
    omega
  exact ⟨hPgradeFull,hOutside⟩

#print axioms four_nine_seed_saturates
end Erdos151.Order67.TenSlack
