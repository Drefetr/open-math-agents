import Order67G11ThirdChoice
import Order67G11ForkCount
import Order67G11TwentyFivePhysical

namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core Third
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

noncomputable def hits (G : SimpleGraph (Fin 67)) :=
  (five G).filter fun x => highBareContacts G x = 3

noncomputable def pay (G : SimpleGraph (Fin 67)) (x v : Fin 67) :=
  (if v ∈ highSet G ∧ Bare G x v then 3 else 0) + (if rich G x v then 2 else 0)

noncomputable def richSet (G : SimpleGraph (Fin 67)) :=
  univ.filter fun v => 12 ≤ bareDegree G v

theorem rich_le (G : SimpleGraph (Fin 67)) :
    (richSet G).card ≤ (Band.heavySet G).card := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (show 11 ≤ 12 by decide).trans (mem_filter.mp hv).2⟩

theorem pick_rich (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (F : Finset (Fin 67)) (sub : F ⊆ five G) (ne : F.Nonempty) :
    ∃ x ∈ F, F.card * (univ.filter (rich G x)).card ≤ 5*(richSet G).card := by
  let f := fun x => (univ.filter (rich G x)).card
  obtain ⟨x,hx,best⟩ := exists_min_image F f ne
  have lo := sum_le_sum best
  rw [sum_const,smul_eq_mul] at lo
  have hi : (∑ x ∈ F, f x) ≤ 5*(richSet G).card := by
    simp only [f,card_filter]
    rw [sum_comm]
    have upper (y : Fin 67) (_ : y ∈ univ) :
        (∑ x ∈ F, if rich G x y then 1 else 0) ≤ if y ∈ richSet G then 5 else 0 := by
      rw [← card_filter]
      by_cases b12 : 12 ≤ bareDegree G y
      · rw [if_pos (show y ∈ richSet G from mem_filter.mpr ⟨mem_univ _,b12⟩)]
        refine le_trans ?_ (show bareDegree G y - highBareContacts G y ≤ 5 by
          have := anchor_twelve_limit h4 cap (X y)
          omega)
        rw [show bareDegree G y - highBareContacts G y =
          ((univ.filter (Bare G y)) \ ((highSet G).filter (Bare G y))).card from
            (card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))).symm]
        apply card_le_card
        intro v hv
        obtain ⟨vf,b,_⟩ := mem_filter.mp hv
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,low_bare_flip G b⟩,fun h => ?_⟩
        have := (mem_filter.mp (mem_filter.mp h).1).2
        have := (mem_filter.mp (sub vf)).2
        omega
      simp [rich,b12,richSet]
    have t := sum_le_sum upper
    rw [← sum_filter,sum_const,smul_eq_mul,show univ.filter (· ∈ richSet G) =
      richSet G by ext; simp] at t
    exact t.trans (by omega)
  exact ⟨x,hx,lo.trans hi⟩

theorem cheap_rich (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (ne : (hits G).Nonempty) :
    ∃ x ∈ five G, (∑ v, pay G x v) ≤ (if 5*(richSet G).card < 3*(hits G).card then 13 else 15) := by
  obtain ⟨x,hx,k⟩ := pick_rich h4 cap X (hits G) (filter_subset _ _) ne
  obtain ⟨fx,t⟩ := mem_filter.mp hx
  refine ⟨x,fx,?_⟩
  unfold pay
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      show univ.filter (fun v => v ∈ highSet G ∧ Bare G x v) = (highSet G).filter (Bare G x)
        by ext; simp]
  change highBareContacts G x * 3 + (univ.filter (rich G x)).card * 2 ≤ _
  split
  · next many =>
    have l : (univ.filter (rich G x)).card ≤ 2 := by
      by_contra! big
      have := Nat.mul_le_mul_left (hits G).card big
      omega
    omega
  have richsub : (univ.filter (rich G x)).card ≤ highBareContacts G x := by
    apply card_le_card
    intro v hv
    obtain ⟨_,b,r⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,b⟩
  omega

#print axioms cheap_rich
end Erdos151.Order67.G11.Frontier.Transfer.Fork