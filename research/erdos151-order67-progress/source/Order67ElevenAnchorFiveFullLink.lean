import Order67ElevenAnchorGlobalRecords
import Order67ElevenAnchorSurvivor

/-! The full-link record gives a safe replacement in the actual graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenFiveFullLinkRecord : List (Nat × Nat) :=
  [(1, 31), (1, 31)] ++ List.replicate 9 (3, 0)

private theorem eleven_five_full_link_other : ∀ k : Fin 11, k ≠ 0 → k ≠ 1 →
    ∀ j : Fin 5, (elevenRecordAt elevenFiveFullLinkRecord k).2.testBit j.val = false := by
  decide +kernel

open Classical in
theorem eleven_anchor_five_full_link_record_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin 5 ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67)))
    (hFull : (List.ofFn fun k : Fin 11 =>
      ((privateGroup (G := G) I (g k).1).card, elevenAnchorLinkMask f (g k).1)) =
        elevenFiveFullLinkRecord) : False := by
  have hMask (k : Fin 11) : elevenAnchorLinkMask f (g k).1 =
      (elevenRecordAt elevenFiveFullLinkRecord k).2 := by
    have h := congrArg (fun recs => (elevenRecordAt recs k).2) hFull
    fin_cases k <;> simpa [elevenRecordAt] using h
  have hne : (g 0).1 ≠ (g 1).1 := by
    intro heq
    have : (0 : Fin 11) = 1 := g.injective (Subtype.ext heq)
    contradiction
  apply eleven_anchor_full_link_survivor_impossible hG hNo14 hI hSize
    (g 0).property (g 1).property hne f
  · intro j
    rw [hMask 0]
    fin_cases j <;> decide
  · intro a ha h0 h1 j
    obtain ⟨k, hk⟩ := g.surjective ⟨a, ha⟩
    have hVal : (g k).1 = a := congrArg Subtype.val hk
    have hne0 : k ≠ 0 := fun h => h0 (hVal.symm.trans (congrArg (fun x => (g x).1) h))
    have hne1 : k ≠ 1 := fun h => h1 (hVal.symm.trans (congrArg (fun x => (g x).1) h))
    rw [← hVal, hMask]
    exact eleven_five_full_link_other k hne0 hne1 j

end Erdos151.Order67
