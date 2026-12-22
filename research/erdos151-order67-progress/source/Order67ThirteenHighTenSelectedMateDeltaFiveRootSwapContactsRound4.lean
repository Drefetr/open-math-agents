import Order67ThirteenHighTenSelectedMateDeltaFiveSwapContactRound4
/-! The root swap gives one seven-contact and three three-contact outsiders. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H J S : Finset (Fin 67)} {v b y : Fin 67}
open Classical in
theorem thirteen_ten_root_swap_four_contacts_round4
    (hJ : G.IsIndepSet J) (hbJ : b ∈ J) (hbH : b ∉ H) (hvJ : v ∉ J)
    (hyJ : y ∉ J) (hyvne : y ≠ v) (hyv : ¬ G.Adj y v) (hyb : Bare G y b)
    (hy8 : bareContacts G J y = 8)
    (hSH : S ⊆ H) (hS2 : ∀ t ∈ S, bareContacts G J t = 2)
    (hS0low : ∀ t ∈ S, bareContacts G (J \ H) t = 0)
    (hSv : ∀ t ∈ S, Bare G v t) :
    let I := insert v (J.erase b)
    y ∉ I ∧ bareContacts G I y = 7 ∧
      S ⊆ univ \ I ∧ ∀ t ∈ S, bareContacts G I t = 3 := by
  let I := insert v (J.erase b)
  have hyvBare : ¬ Bare G y v := fun h => hyv h.1
  have hYchange := (thirteen_ten_swap_bare_contact_changes_round4 (G := G) (t := y) hbJ hvJ).1 hyb hyvBare
  change bareContacts G I y + 1 = bareContacts G J y at hYchange
  have hY7 : bareContacts G I y = 7 := by omega
  have hyI : y ∉ I := by simp [I,hyJ,hyvne]
  have hbLow : b ∈ J \ H := mem_sdiff.mpr ⟨ hbJ,hbH⟩
  have hSnotJ (t : Fin 67) (ht : t ∈ S) : t ∉ J := by
    intro htJ
    have hempty : J.filter (Bare G t) = ∅ := by
      ext q
      constructor
      · intro hq
        have htq := (mem_filter.mp hq).2
        exact False.elim (hJ htJ (mem_filter.mp hq).1 htq.1.ne htq.1)
      · intro hq; simp at hq
    have hc := hS2 t ht
    change (J.filter (Bare G t)).card = 2 at hc
    rw [hempty] at hc
    simp at hc
  have hSnoB (t : Fin 67) (ht : t ∈ S) : ¬ Bare G t b := by
    intro htb
    have hbF : b ∈ (J \ H).filter (Bare G t) := mem_filter.mpr ⟨ hbLow,htb⟩
    have hp : 0 < bareContacts G (J \ H) t := card_pos.mpr ⟨ b,hbF⟩
    have h0 := hS0low t ht
    omega
  have hSout : S ⊆ univ \ I := by
    intro t ht
    have hvt := hSv t ht
    have htv : t ≠ v := Ne.symm hvt.1.ne
    have htJ := hSnotJ t ht
    apply mem_sdiff.mpr
    refine ⟨ mem_univ _,?_⟩
    simp [I,htv,htJ]
  have hEach (t : Fin 67) (ht : t ∈ S) : bareContacts G I t = 3 := by
    have hvt := hSv t ht
    have htv : Bare G t v := ⟨ hvt.1.symm,fun ⟨ q,hqt,hqv⟩ => hvt.2 ⟨ q,hqv,hqt⟩⟩
    have hc := (thirteen_ten_swap_bare_contact_changes_round4 (G := G) (t := t) hbJ hvJ).2 (hSnoB t ht) htv
    change bareContacts G I t = bareContacts G J t + 1 at hc
    have h2 := hS2 t ht
    omega
  exact ⟨ hyI,hY7,hSout,hEach⟩
#print axioms thirteen_ten_root_swap_four_contacts_round4
end
end Erdos151.Order67.ElevenHighThirteen
