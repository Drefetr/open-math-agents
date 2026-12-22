import Order67ThirteenHighThirteenPSevenNoEdges

/-!
# The one-edge induced graph on seven `(10,8)` highs is impossible

Suppose `G[P]` consists of one bare edge `a-b` together with five isolates.  For
an isolate `u`, a terminal keeps the two high bare neighbours of `u` (both
outside `P`) and selects four members of `P`.  It cannot select both `a` and `b`
because they are bare adjacent, and it cannot omit both: an omitted endpoint
would then have only its single exterior neighbour left as a selected high
contact, whereas a terminal at an isolated hub gives every omitted high exactly
two selected high contacts.

So every isolate terminal selects exactly one endpoint and omits exactly one
other isolate `v`.  The omitted isolate `v` then needs both of its exterior high
neighbours selected, forcing `H.filter (Bare G v) = H.filter (Bare G u)`.  Any
other isolate is selected, hence its exterior pair is disjoint from `u`'s pair.

Thus the same-exterior-pair relation pairs up the five isolates into `2`-element
classes, which is impossible for an odd number of vertices.  The counting is
formalised by summing the cardinalities of the fibers of
`u ↦ H.filter (Bare G u)`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_oe {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- The `P`-contacts of an endpoint of the single edge are at most one. -/
private theorem edge_endpoint_P_contacts_le_one
    {P : Finset (Fin 67)} {a b : Fin 67}
    (haP : a ∈ P) (hbP : b ∈ P) (hab : a ≠ b)
    (hEdge : ∀ u ∈ P, ∀ v ∈ P, Bare G u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    {S : Finset (Fin 67)} (hSP : S ⊆ P) :
    bareContacts G S a ≤ 1 := by
  classical
  have hsub : S.filter (Bare G a) ⊆ ({b} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxS, hax⟩ := mem_filter.mp hx
    have hxP : x ∈ P := hSP hxS
    rcases (hEdge a haP x hxP).mp hax with ⟨-, hxb⟩ | ⟨hab', -⟩
    · rw [hxb]; simp
    · exact absurd hab' hab
  have h := card_le_card hsub
  change (S.filter (Bare G a)).card ≤ 1
  simpa using h

open Classical in
/-- The outgoing high contacts of an endpoint of the single edge are at most one. -/
private theorem edge_endpoint_out_contacts_le_one
    {a b : Fin 67} (haP : a ∈ eightTenHighs G H) (hbP : b ∈ eightTenHighs G H)
    (hab : a ≠ b)
    (hEdge : ∀ u ∈ eightTenHighs G H, ∀ v ∈ eightTenHighs G H,
      Bare G u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    bareContacts G (H \ eightTenHighs G H) a ≤ 1 := by
  classical
  let P := eightTenHighs G H
  have haP' : a ∈ P := haP
  have hbP' : b ∈ P := hbP
  have hEdge' : ∀ u ∈ P, ∀ v ∈ P, Bare G u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := hEdge
  have hfilter : P.filter (Bare G a) = ({b} : Finset (Fin 67)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP, hax⟩ := mem_filter.mp hx
      rcases (hEdge' a haP' x hxP).mp hax with ⟨-, hxb⟩ | ⟨hab', -⟩
      · rw [hxb]; simp
      · exact absurd hab' hab
    · intro hx
      have hxb : x = b := mem_singleton.mp hx
      rw [hxb]
      exact mem_filter.mpr ⟨hbP', (hEdge' a haP' b hbP').mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hPcontacts : bareContacts G P a = 1 := by
    change (P.filter (Bare G a)).card = 1
    rw [hfilter]; simp
  have hout := P_out_eq_two_sub (G := G) (H := H) (u := a) haP
  change bareContacts G (H \ P) a = 2 - bareContacts G P a at hout
  change bareContacts G (H \ P) a ≤ 1
  omega

open Classical in
/-- At a terminal of an isolate `u` that omits the endpoint `b`, the contacts to
the endpoint `a` are at most one. -/
private theorem edge_terminal_contacts_endpoint_le_one
    {a b u : Fin 67} {Iu : Finset (Fin 67)}
    (haP : a ∈ eightTenHighs G H) (hbP : b ∈ eightTenHighs G H) (hab : a ≠ b)
    (hEdge : ∀ x ∈ eightTenHighs G H, ∀ y ∈ eightTenHighs G H,
      Bare G x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hbN : b ∉ Iu) :
    bareContacts G (Iu ∩ H) a ≤ 1 := by
  classical
  let P := eightTenHighs G H
  have haP' : a ∈ P := haP
  have hbP' : b ∈ P := hbP
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hEdge' : ∀ x ∈ P, ∀ y ∈ P, Bare G x y ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := hEdge
  have hdisj : Disjoint (Iu ∩ P) ((Iu ∩ H) \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  have hunion : (Iu ∩ P) ∪ ((Iu ∩ H) \ P) = Iu ∩ H := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    constructor
    · rintro (⟨hxI, hxP⟩ | ⟨⟨hxI, hxH⟩, -⟩)
      · exact ⟨hxI, hPsubH hxP⟩
      · exact ⟨hxI, hxH⟩
    · rintro ⟨hxI, hxH⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxI, hxP⟩
      · exact Or.inr ⟨⟨hxI, hxH⟩, hxP⟩
  have hsplit := bareContacts_union_disjoint (G := G) hdisj a
  rw [hunion] at hsplit
  have h1 : bareContacts G (Iu ∩ P) a = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxIP, hax⟩ := mem_filter.mp hx
    have hxP : x ∈ P := (mem_inter.mp hxIP).2
    rcases (hEdge' a haP' x hxP).mp hax with ⟨-, hxb⟩ | ⟨hab', -⟩
    · exact hbN (hxb ▸ (mem_inter.mp hxIP).1)
    · exact absurd hab' hab
  have h2 : bareContacts G ((Iu ∩ H) \ P) a ≤ 1 := by
    have hsub2 : (Iu ∩ H) \ P ⊆ H \ P := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
    have hsubf : ((Iu ∩ H) \ P).filter (Bare G a) ⊆ (H \ P).filter (Bare G a) := by
      intro x hx
      obtain ⟨hxS, hxB⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hsub2 hxS, hxB⟩
    have houtP : bareContacts G (H \ P) a ≤ 1 := by
      have := edge_endpoint_out_contacts_le_one (G := G) (H := H) haP hbP hab hEdge
      change bareContacts G (H \ P) a ≤ 1 at this
      exact this
    exact (card_le_card hsubf).trans houtP
  rw [hsplit]
  omega

open Classical in
/-- Seven `(10,8)` highs whose induced graph is a single edge plus five isolates
are impossible. -/
theorem P_seven_one_edge_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (_hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    (hp7 : (eightTenHighs G H).card = 7)
    {a b : Fin 67} (haP : a ∈ eightTenHighs G H) (hbP : b ∈ eightTenHighs G H)
    (hab : a ≠ b)
    (hEdge : ∀ u ∈ eightTenHighs G H, ∀ v ∈ eightTenHighs G H,
      Bare G u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    False := by
  classical
  let P := eightTenHighs G H
  let U := P \ ({a, b} : Finset (Fin 67))
  let g : Fin 67 → Finset (Fin 67) := fun x => H.filter (Bare G x)
  have hQ : sevenElevenHighs G H = ∅ :=
    seven_eleven_empty hG hNo14 hH hLow hSpokes hAlpha
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hUcard : U.card = 5 := by
    have hsub : ({a, b} : Finset (Fin 67)) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact haP
      · exact (mem_singleton.mp hx) ▸ hbP
    have h := card_sdiff_of_subset hsub
    rw [show ({a, b} : Finset (Fin 67)).card = 2 from card_pair hab, hp7] at h
    change U.card = 5
    omega
  have hnotab (u : Fin 67) (hu : u ∈ U) : u ≠ a ∧ u ≠ b := by
    have h := (mem_sdiff.mp hu).2
    rw [mem_insert, mem_singleton] at h
    exact ⟨fun hua => h (Or.inl hua), fun hub => h (Or.inr hub)⟩
  -- Each isolate terminal omits exactly one endpoint and one other isolate.
  have hkey : ∀ u ∈ U, ∃ v ∈ U, v ≠ u ∧ g v = g u ∧
      ∀ w ∈ U, g w = g u → w = u ∨ w = v := by
    intro u hu
    have huP : u ∈ P := (mem_sdiff.mp hu).1
    obtain ⟨hua, hub⟩ := hnotab u hu
    have hIsoU : ∀ y ∈ P, ¬ Bare G u y := by
      intro y hyP hBare
      rcases (hEdge u (by simpa only [P] using huP) y (by simpa only [P] using hyP)).mp
        hBare with ⟨rfl, -⟩ | ⟨hub', -⟩
      · exact hua rfl
      · exact hub hub'
    obtain ⟨Iu, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le huP
    have huNotIu : u ∉ Iu := eightTen_hub_not_mem T
    obtain ⟨houtEq, houtCard, hPcard⟩ :=
      isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T
    -- the two endpoints are not both selected
    have hnotBothSel : ¬ (a ∈ Iu ∧ b ∈ Iu) := by
      rintro ⟨haI, hbI⟩
      exact T.independent haI hbI hab
        ((hEdge a (by simpa only [P] using haP) b (by simpa only [P] using hbP)).mpr
          (Or.inl ⟨rfl, rfl⟩)).1
    -- the two endpoints are not both omitted
    have hnotBothOmit : ¬ (a ∉ Iu ∧ b ∉ Iu) := by
      rintro ⟨haN, hbN⟩
      have hcont : bareContacts G (Iu ∩ H) a = 2 :=
        isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T a
          (mem_erase.mpr ⟨hua.symm, mem_sdiff.mpr ⟨hPsubH (by simpa only [P] using haP), haN⟩⟩)
      have hle : bareContacts G (Iu ∩ H) a ≤ 1 :=
        edge_terminal_contacts_endpoint_le_one (G := G) (H := H)
          (a := a) (b := b) (u := u) (Iu := Iu) haP hbP hab hEdge hbN
      omega
    have hcardAB : (Iu ∩ ({a, b} : Finset (Fin 67))).card = 1 := by
      by_cases haI : a ∈ Iu
      · have hbI : b ∉ Iu := fun hbI => hnotBothSel ⟨haI, hbI⟩
        have heq : Iu ∩ ({a, b} : Finset (Fin 67)) = {a} := by
          ext x
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hxI, rfl | rfl⟩
            · simp
            · exact absurd hxI hbI
          · intro hx
            subst hx
            exact ⟨haI, by simp⟩
        rw [heq]; simp
      · have hbI : b ∈ Iu := by
          by_contra hbI
          exact hnotBothOmit ⟨haI, hbI⟩
        have heq : Iu ∩ ({a, b} : Finset (Fin 67)) = {b} := by
          ext x
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hxI, rfl | rfl⟩
            · exact absurd hxI haI
            · simp
          · intro hx
            subst hx
            exact ⟨hbI, by simp⟩
        rw [heq]; simp
    -- split `Iu ∩ P` into the endpoint part and the isolate part
    have hPabU : ({a, b} : Finset (Fin 67)) ∪ U = P := by
      ext x
      simp only [U, mem_union, mem_sdiff]
      constructor
      · rintro (hx | ⟨hxP, -⟩)
        · rcases mem_insert.mp hx with rfl | hx
          · exact haP
          · exact (mem_singleton.mp hx) ▸ hbP
        · exact hxP
      · intro hxP
        by_cases hx : x ∈ ({a, b} : Finset (Fin 67))
        · exact Or.inl hx
        · exact Or.inr ⟨hxP, hx⟩
    have hcardUsel : (Iu ∩ U).card = 3 := by
      have hdisj : Disjoint (Iu ∩ ({a, b} : Finset (Fin 67))) (Iu ∩ U) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2
      have hun : (Iu ∩ ({a, b} : Finset (Fin 67))) ∪ (Iu ∩ U) = Iu ∩ P := by
        rw [← Finset.inter_union_distrib_left, hPabU]
      have hcard := card_union_of_disjoint hdisj
      rw [hun, hPcard, hcardAB] at hcard
      omega
    -- the unique omitted isolate
    have hUerase : (U.erase u).card = 4 := by
      rw [card_erase_of_mem hu, hUcard]
    have hselSub : Iu ∩ U ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun hxu => huNotIu (hxu ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have hDcard : ((U.erase u) \ (Iu ∩ U)).card = 1 := by
      rw [card_sdiff_of_subset hselSub, hUerase, hcardUsel]
    obtain ⟨v, hvD⟩ := card_eq_one.mp hDcard
    have hvMem : v ∈ (U.erase u) \ (Iu ∩ U) := by rw [hvD]; simp
    have hvEraseU : v ∈ U.erase u := (mem_sdiff.mp hvMem).1
    have hvU : v ∈ U := (mem_erase.mp hvEraseU).2
    have hvNe : v ≠ u := (mem_erase.mp hvEraseU).1
    have hvNotIU : v ∉ Iu ∩ U := (mem_sdiff.mp hvMem).2
    have hvNotIu : v ∉ Iu := fun hvI => hvNotIU (mem_inter.mpr ⟨hvI, hvU⟩)
    have hselAll : ∀ w ∈ U, w ≠ u → w ≠ v → w ∈ Iu := by
      intro w hwU hwu hwv
      by_contra hwI
      have hwD : w ∈ (U.erase u) \ (Iu ∩ U) :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwu, hwU⟩,
          fun hwIU => hwI (mem_inter.mp hwIU).1⟩
      rw [hvD] at hwD
      exact hwv (mem_singleton.mp hwD)
    -- the omitted isolate `v` has the same exterior pair as `u`
    have hvP : v ∈ P := (mem_sdiff.mp hvU).1
    have hvH : v ∈ H := hPsubH hvP
    have hvab := hnotab v hvU
    have hIsoV : ∀ y ∈ P, ¬ Bare G v y := by
      intro y hyP hBare
      rcases (hEdge v (by simpa only [P] using hvP) y (by simpa only [P] using hyP)).mp
        hBare with ⟨rfl, -⟩ | ⟨hvb, -⟩
      · exact hvab.1 rfl
      · exact hvab.2 hvb
    have hcontV : bareContacts G (Iu ∩ H) v = 2 :=
      isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T v
        (mem_erase.mpr ⟨hvNe, mem_sdiff.mpr ⟨hvH, hvNotIu⟩⟩)
    have hHcardV : (H.filter (Bare G v)).card = 2 := P_high_contacts_eq_two hvP
    have hsubFilter : (Iu ∩ H).filter (Bare G v) ⊆ H.filter (Bare G v) := by
      intro x hx
      obtain ⟨hxIH, hxB⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_inter.mp hxIH).2, hxB⟩
    have hEqFilter : (Iu ∩ H).filter (Bare G v) = H.filter (Bare G v) := by
      apply eq_of_subset_of_card_le hsubFilter
      have hc : ((Iu ∩ H).filter (Bare G v)).card = 2 := hcontV
      rw [hHcardV, hc]
    have hsubPair : H.filter (Bare G v) ⊆ (Iu ∩ H) \ P := by
      intro x hx
      have hxIH : x ∈ Iu ∩ H := (mem_filter.mp (hEqFilter.symm ▸ hx)).1
      exact mem_sdiff.mpr ⟨hxIH, (mem_sdiff.mp (isolated_high_neighbours_outside hvP hIsoV hx)).2⟩
    have hPairEq : g v = g u := by
      have h1 : H.filter (Bare G v) = (Iu ∩ H) \ P := by
        apply eq_of_subset_of_card_le hsubPair
        rw [houtCard, hHcardV]
      change H.filter (Bare G v) = H.filter (Bare G u)
      rw [h1, houtEq]
    refine ⟨v, hvU, hvNe, hPairEq, ?_⟩
    intro w hwU hgw
    by_cases hwu : w = u
    · exact Or.inl hwu
    right
    by_contra hwv
    have hwIu : w ∈ Iu := hselAll w hwU hwu hwv
    have hdisj := isolated_exterior_pairs_disjoint huP hIsoU T hwIu
    have hgw' : H.filter (Bare G w) = H.filter (Bare G u) := hgw
    rw [hgw'] at hdisj
    have hempty : H.filter (Bare G u) = ∅ :=
      (Finset.disjoint_self_iff_empty _).mp hdisj
    have hcard0 : (H.filter (Bare G u)).card = 0 := by rw [hempty]; simp
    have hcard2 : (H.filter (Bare G u)).card = 2 := P_high_contacts_eq_two huP
    omega
  -- every fiber of `g` over its image has cardinality two
  have hfiber : ∀ u ∈ U, (U.filter (fun w => g w = g u)).card = 2 := by
    intro u hu
    obtain ⟨v, hvU, hvNe, hveq, hcl⟩ := hkey u hu
    have hset : U.filter (fun w => g w = g u) = {u, v} := by
      ext w
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hwU, hgw⟩
        rcases hcl w hwU hgw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hu, rfl⟩
        · exact ⟨hvU, hveq⟩
    rw [hset]
    exact card_pair hvNe.symm
  have hfiberImage : ∀ x ∈ U.image g, (U.filter (fun w => g w = x)).card = 2 := by
    intro x hx
    obtain ⟨u, huU, hux⟩ := mem_image.mp hx
    rw [← hux]
    exact hfiber u huU
  have hsum := Finset.card_eq_sum_card_fiberwise (s := U) (t := U.image g) (f := g)
    (fun x hx => mem_image_of_mem g hx)
  have hcongr := Finset.sum_congr rfl hfiberImage
  rw [hcongr, Finset.sum_const, smul_eq_mul] at hsum
  omega

#print axioms P_seven_one_edge_impossible

end Erdos151.Order67.ThirteenHighThirteen
