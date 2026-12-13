import Order67Generalisation09ActivePairLuna
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! Distinct external rows cannot realise adjacent pairs sharing an endpoint. -/

namespace Erdos151.Generalisation09

open Finset SimpleGraph

variable {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def row (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v z : Fin n) : Finset (Fin n) :=
  G.neighborFinset v ∩ G.neighborFinset z

private theorem safe_subset {A B : Finset (Fin n)}
    (hB : Erdos151.Generalisation08.SafeSet G B) (hAB : A ⊆ B) :
    Erdos151.Generalisation08.SafeSet G A := by
  constructor
  · intro a ha b hb c hc hTri
    exact hB.1 a (hAB ha) b (hAB hb) c (hAB hc) hTri
  · intro a ha b hb hAdj
    exact hB.2 a (hAB ha) b (hAB hb) hAdj

theorem repeated_adjacent_rows_impossible
    (hFour : G.CliqueFree 4)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    {v a b c z w : Fin n}
    (hReg : G.degree v = s)
    (ha : a ∈ G.neighborFinset v) (hb : b ∈ G.neighborFinset v)
    (hc : c ∈ G.neighborFinset v)
    (hab : G.Adj a b) (hac : G.Adj a c)
    (hzN : z ∉ G.neighborFinset v) (hwN : w ∉ G.neighborFinset v)
    (hzw : z ≠ w)
    (hzRow : row G v z = {a, b}) (hwRow : row G v w = {a, c}) : False := by
  classical
  let N := G.neighborFinset v
  let N' := N.erase a
  have haN : a ∈ N := ha
  have hzaRow : a ∈ row G v z := by rw [hzRow]; simp
  have hzbRow : b ∈ row G v z := by rw [hzRow]; simp
  have hwaRow : a ∈ row G v w := by rw [hwRow]; simp
  have hwcRow : c ∈ row G v w := by rw [hwRow]; simp
  have hza : G.Adj z a := by
    have hm : G.Adj v a ∧ G.Adj z a := by simpa [row] using hzaRow
    exact hm.2
  have hzb : G.Adj z b := by
    have hm : G.Adj v b ∧ G.Adj z b := by simpa [row] using hzbRow
    exact hm.2
  have hwa : G.Adj w a := by
    have hm : G.Adj v a ∧ G.Adj w a := by simpa [row] using hwaRow
    exact hm.2
  have hwc : G.Adj w c := by
    have hm : G.Adj v c ∧ G.Adj w c := by simpa [row] using hwcRow
    exact hm.2
  have hTriangle : G.IsNClique 3 ({a, b, z} : Finset (Fin n)) :=
    G.is3Clique_triple_iff.mpr ⟨hab, hza.symm, hzb.symm⟩
  have hNoZW (hbc : b = c) : ¬ G.Adj z w := by
    intro hAdjZW
    have hwb : G.Adj w b := by rw [hbc]; exact hwc
    have hClique : G.IsNClique 4 (insert w ({a, b, z} : Finset (Fin n))) :=
      hTriangle.insert (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hwa
        · exact hwb
        · exact hAdjZW.symm)
    exact hFour _ hClique
  have hNsafe : Erdos151.Generalisation08.SafeSet G N :=
    Erdos151.Generalisation08.neighborhood_safe_of_four_free G hFour v
  have hN'safe : Erdos151.Generalisation08.SafeSet G N' :=
    safe_subset hNsafe (erase_subset _ _)
  have hN'card : N'.card + 1 = s := by
    have hNcard : N.card = s := by
      change (G.neighborFinset v).card = s
      rw [G.card_neighborFinset_eq_degree, hReg]
    calc
      N'.card + 1 = N.card := by
        change (N.erase a).card + 1 = N.card
        rw [card_erase_of_mem haN]
        have hp : 0 < N.card := card_pos.mpr ⟨a, haN⟩
        omega
      _ = s := hNcard
  have hzContact (t : Fin n) (ht : t ∈ N') (hzt : G.Adj z t) : t = b := by
    have htN : t ∈ N := mem_of_mem_erase ht
    have hrow : t ∈ row G v z := by
      rw [row, Finset.mem_inter]
      exact ⟨htN, (G.mem_neighborFinset z t).mpr hzt⟩
    rw [hzRow] at hrow
    simp only [mem_insert, mem_singleton] at hrow
    rcases hrow with hta | htb
    · exact False.elim ((mem_erase.mp ht).1 hta)
    · exact htb
  have hwContactOld (t : Fin n) (ht : t ∈ N') (hwt : G.Adj w t) : t = c := by
    have htN : t ∈ N := mem_of_mem_erase ht
    have hrow : t ∈ row G v w := by
      rw [row, Finset.mem_inter]
      exact ⟨htN, (G.mem_neighborFinset w t).mpr hwt⟩
    rw [hwRow] at hrow
    simp only [mem_insert, mem_singleton] at hrow
    rcases hrow with hta | htc
    · exact False.elim ((mem_erase.mp ht).1 hta)
    · exact htc
  have hzNotC : b ≠ c → ¬ G.Adj z c := by
    intro hbc hzc
    have hcRow : c ∈ row G v z := by
      simp [row, hc, (G.mem_neighborFinset z c).mpr hzc]
    rw [hzRow] at hcRow
    simp only [mem_insert, mem_singleton] at hcRow
    rcases hcRow with hca | hcb
    · exact hac.ne hca.symm
    · exact hbc hcb.symm
  have hZind : ∀ t ∈ N', ∀ u ∈ N', G.Adj z t → G.Adj z u → ¬ G.Adj t u := by
    intro t ht u hu hzt hzu
    have htb := hzContact t ht hzt
    have hub := hzContact u hu hzu
    subst t
    subst u
    intro hloop
    exact hloop.ne rfl
  have hzRowContact (t : Fin n) (ht : t ∈ N) (hzt : G.Adj z t) : t = a ∨ t = b := by
    have hrow : t ∈ row G v z := by
      rw [row, Finset.mem_inter]
      exact ⟨ht, (G.mem_neighborFinset z t).mpr hzt⟩
    rw [hzRow] at hrow
    simpa only [mem_insert, mem_singleton] using hrow
  have hwRowContact (t : Fin n) (ht : t ∈ N) (hwt : G.Adj w t) : t = a ∨ t = c := by
    have hrow : t ∈ row G v w := by
      rw [row, Finset.mem_inter]
      exact ⟨ht, (G.mem_neighborFinset w t).mpr hwt⟩
    rw [hwRow] at hrow
    simpa only [mem_insert, mem_singleton] using hrow
  have hZwitness : ∀ t ∈ N', G.Adj z t → ∃ q, G.Adj z q ∧ G.Adj t q := by
    intro t ht hzt
    have htb := hzContact t ht hzt
    subst t
    exact ⟨a, hza, hab.symm⟩
  by_cases hbc : b = c
  · let N0 := N.erase b
    have hbN : b ∈ N := hb
    have hN0safe : Erdos151.Generalisation08.SafeSet G N0 :=
      safe_subset hNsafe (erase_subset _ _)
    have hN0card : N0.card + 1 = s := by
      have hNcard : N.card = s := by
        change (G.neighborFinset v).card = s
        rw [G.card_neighborFinset_eq_degree, hReg]
      calc
        N0.card + 1 = N.card := by
          change (N.erase b).card + 1 = N.card
          rw [card_erase_of_mem hbN]
          have hp : 0 < N.card := card_pos.mpr ⟨b, hbN⟩
          omega
        _ = s := hNcard
    have hzN0 : z ∉ N0 := by
      intro hz
      exact hzN (mem_of_mem_erase hz)
    have hwN0 : w ∉ N0 := by
      intro hw
      exact hwN (mem_of_mem_erase hw)
    have hzContactA (t : Fin n) (ht : t ∈ N0) (hzt : G.Adj z t) : t = a := by
      have htN : t ∈ N := mem_of_mem_erase ht
      rcases hzRowContact t htN hzt with hta | htb
      · exact hta
      · exact False.elim ((mem_erase.mp ht).1 htb)
    have hwContactA (t : Fin n) (ht : t ∈ N0) (hwt : G.Adj w t) : t = a := by
      have htN : t ∈ N := mem_of_mem_erase ht
      rcases hwRowContact t htN hwt with hta | htc
      · exact hta
      · exact False.elim ((mem_erase.mp ht).1 (by simpa [hbc] using htc))
    have hS1 : Erdos151.Generalisation08.SafeSet G (insert z N0) :=
      safe_insert_independent_contacts N0 z hN0safe hzN0
        (by
          intro t ht u hu hzt hzu htu
          have hta := hzContactA t ht hzt
          have hua := hzContactA u hu hzu
          subst t
          subst u
          exact htu.ne rfl)
        (by
          intro t ht hzt
          have hta := hzContactA t ht hzt
          subst t
          exact ⟨b, hzb, hab⟩)
    have hwS1 : w ∉ insert z N0 := by
      intro hw
      rcases mem_insert.mp hw with hwz | hwN
      · exact hzw hwz.symm
      · exact hwN0 hwN
    have hWcontact : ∀ t ∈ insert z N0, G.Adj w t → t = a := by
      intro t ht hwt
      rcases mem_insert.mp ht with htz | htN0
      · subst t
        exact False.elim (hNoZW hbc hwt.symm)
      · exact hwContactA t htN0 hwt
    have hS2 : Erdos151.Generalisation08.SafeSet G (insert w (insert z N0)) :=
      safe_insert_independent_contacts (insert z N0) w hS1 hwS1
        (by
          intro t ht u hu hwt hwu htu
          have hta := hWcontact t ht hwt
          have hua := hWcontact u hu hwu
          subst t
          subst u
          exact htu.ne rfl)
        (by
          intro t ht hwt
          have hta := hWcontact t ht hwt
          subst t
          exact ⟨b, by simpa [hbc] using hwc, hab⟩)
    have hS1card : (insert z N0).card = N0.card + 1 := card_insert_of_notMem hzN0
    have hScard : (insert w (insert z N0)).card = s + 1 := by
      rw [card_insert_of_notMem hwS1, hS1card]
      omega
    have hBound := hNoSafe (insert w (insert z N0)) hS2
    omega
  · have hS1 : Erdos151.Generalisation08.SafeSet G (insert z N') :=
      safe_insert_independent_contacts N' z hN'safe (by
        intro hz
        exact hzN (mem_of_mem_erase hz)) hZind hZwitness
    have hwS1 : w ∉ insert z N' := by
      intro hw
      rcases mem_insert.mp hw with hwz | hwN'
      · exact hzw (hwz.symm)
      · exact hwN (mem_of_mem_erase hwN')
    have hWcontact : ∀ t ∈ insert z N', G.Adj w t → t = z ∨ t = c := by
      intro t ht hwt
      rcases mem_insert.mp ht with htz | htN'
      · exact Or.inl htz
      · exact Or.inr (hwContactOld t htN' hwt)
    have hWind : ∀ t ∈ insert z N', ∀ u ∈ insert z N',
        G.Adj w t → G.Adj w u → ¬ G.Adj t u := by
      intro t ht u hu hwt hwu
      rcases hWcontact t ht hwt with htz | htc
      · subst t
        rcases hWcontact u hu hwu with huz | huc
        · subst u
          intro hloop
          exact hloop.ne rfl
        · subst u
          intro hzc
          exact hzNotC hbc hzc
      · subst t
        rcases hWcontact u hu hwu with huz | huc
        · subst u
          intro hcz
          exact hzNotC hbc hcz.symm
        · subst u
          intro hloop
          exact hloop.ne rfl
    have hWwitness : ∀ t ∈ insert z N', G.Adj w t → ∃ q, G.Adj w q ∧ G.Adj t q := by
      intro t ht hwt
      rcases hWcontact t ht hwt with htz | htc
      · subst t
        exact ⟨a, hwa, hza⟩
      · subst t
        exact ⟨a, hwa, hac.symm⟩
    have hS2 : Erdos151.Generalisation08.SafeSet G (insert w (insert z N')) :=
      safe_insert_independent_contacts (insert z N') w hS1 hwS1 hWind hWwitness
    have hS1card : (insert z N').card = N'.card + 1 :=
      card_insert_of_notMem (by intro hz; exact hzN (mem_of_mem_erase hz))
    have hScard : (insert w (insert z N')).card = s + 1 := by
      rw [card_insert_of_notMem hwS1, hS1card]
      omega
    have hBound := hNoSafe (insert w (insert z N')) hS2
    omega

#print axioms repeated_adjacent_rows_impossible

end Erdos151.Generalisation09
