import Order67ThirteenHighTenSelectedMateDeltaFiveSparseLowNonbareRound4
/-! The forced non-bare edge lands in the retained row and has a common witness. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K J : Finset (Fin 67)} {v w p x q y a b l : Fin 67}
open Classical in
theorem thirteen_ten_w_selected_nonbare_located_round4
    (hK : G.IsIndepSet K) (hI : G.IsIndepSet (insert v (J.erase b) : Finset (Fin 67))) (hwK : w ∈ K) (hlK : l ∈ K)
    (hpPure : PureAt G p) (hvl : Bare G v l)
    (hJshape : J = insert x (insert q ((bareRow G y).erase a)))
    (hPair : (x = w ∨ x = p) ∧ (q = w ∨ q = p))
    (hWitness : ∃ t ∈ insert v (J.erase b), G.Adj l t ∧ ¬ Bare G l t) :
    ∃ t ∈ ((bareRow G y).erase a).erase b,
      G.Adj l t ∧ ¬ Bare G l t ∧
      ∃ c, G.Adj c l ∧ G.Adj c t ∧ ¬ G.Adj c y ∧ ¬ G.Adj c v ∧
        c ∉ K ∧ c ∉ insert v (J.erase b) := by
  obtain ⟨ t,htI,hlt,hNot⟩ := hWitness
  have hFlip (r s : Fin 67) (h : Bare G r s) : Bare G s r :=
    ⟨ h.1.symm,fun ⟨ c,hcs,hcr⟩ => h.2 ⟨ c,hcr,hcs⟩⟩
  have htV : t ≠ v := by
    intro he; subst t
    exact hNot (hFlip v l hvl)
  have htW : t ≠ w := by
    intro he; subst t
    exact hK hlK hwK hlt.ne hlt
  have htP : t ≠ p := by
    intro he; subst t
    exact hNot (hFlip p l (hpPure l hlt.symm))
  have htJb : t ∈ J.erase b := by
    rcases mem_insert.mp htI with he | he
    · exact False.elim (htV he)
    · exact he
  have htb := (mem_erase.mp htJb).1
  have htJ := (mem_erase.mp htJb).2
  rw [hJshape] at htJ
  have htRow : t ∈ (bareRow G y).erase a := by
    rcases mem_insert.mp htJ with he | htJ
    · subst t
      rcases hPair.1 with he | he
      · exact False.elim (htW he)
      · exact False.elim (htP he)
    rcases mem_insert.mp htJ with he | htJ
    · subst t
      rcases hPair.2 with he | he
      · exact False.elim (htW he)
      · exact False.elim (htP he)
    · exact htJ
  have hyt := (mem_filter.mp (mem_of_mem_erase htRow)).2
  have hCommon : ∃ c, G.Adj c l ∧ G.Adj c t := by
    by_contra hn
    exact hNot ⟨ hlt,hn⟩
  obtain ⟨ c,hcl,hct⟩ := hCommon
  have hcy : ¬ G.Adj c y := fun h => hyt.2 ⟨ c,h,hct⟩
  have hcv : ¬ G.Adj c v := fun h => hvl.2 ⟨ c,h,hcl⟩
  have hcK : c ∉ K := by
    intro hcK; exact hK hcK hlK hcl.ne hcl
  have hcI : c ∉ insert v (J.erase b) := by
    intro hcI; exact hI hcI htI hct.ne hct
  exact ⟨ t,mem_erase.mpr ⟨ htb,htRow⟩,hlt,hNot,c,hcl,hct,hcy,hcv,hcK,hcI⟩
#print axioms thirteen_ten_w_selected_nonbare_located_round4
end
end Erdos151.Order67.ElevenHighThirteen
