import Order67ThirteenHighTenFourRetained

/-! A low with exactly two row contacts cannot join a costly high and a low with two private neighbours. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a i v : Fin 67}

theorem private_choice (hG : G.CliqueFree 4) (loc : OrdinaryLocal G J) (ij : i∈J)
    (np : ¬OrdinaryPrivateAt G J i v) (vi : G.Adj v i)
    (pair : ∃ p q, OrdinaryPrivateAt G J i p ∧ OrdinaryPrivateAt G J i q ∧ p≠q ∧ p∉H ∧ q∉H) :
    ∃ p, OrdinaryPrivateAt G J i p ∧ p≠v ∧ ¬G.Adj v p ∧ p∉H := by
  obtain ⟨p,q,hp,hq,pq,ph,qh⟩ := pair
  have adj := loc.2 i ij p q hp hq pq
  have pv : p≠v := fun e => np (e ▸ hp)
  have qv : q≠v := fun e => np (e ▸ hq)
  by_cases vp : G.Adj v p
  · by_cases vq : G.Adj v q
    · have cl : G.IsNClique 1 ({q} : Finset (Fin 67)) := by
        refine ⟨?_,by simp⟩
        intro r hr t ht ne
        exact (ne ((mem_singleton.mp hr).trans (mem_singleton.mp ht).symm)).elim
      have two := cl.insert (a:=p) (fun z hz => (mem_singleton.mp hz).symm ▸ adj)
      have three := two.insert (a:=v) (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption)
      exact (hG _ (three.insert (a:=i) (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact vi.symm
        · exact hp.2.1.symm
        · exact hq.2.1.symm))).elim
    exact ⟨q,hq,qv,vq,qh⟩
  exact ⟨p,hp,pv,vp,ph⟩

theorem mixed_swap (c : ManyHigh.Context G H) (ha : G.indepNum=10)
    (gx : bareDegree G x=10) (dx : bareContacts G H x=5)
    (row : J=bareRow G x) (aj : a∈J∩H) (ij : i∈J \ H)
    (cost : (∑ z∈J∩H,bareDegree G z)≤38+bareDegree G a)
    (vj : v∉J) (vh : v∉H) (va : G.Adj v a) (vi : G.Adj v i)
    (only : (J.filter (G.Adj v)).card≤2)
    (pair : ∃ p q, OrdinaryPrivateAt G J i p ∧ OrdinaryPrivateAt G J i q ∧ p≠q ∧ p∉H ∧ q∉H) : False := by
  have ji : G.IsIndepSet J := row.symm ▸ TwelveHighUpper.bare_row_independent x
  have js : J.card=10 := by rw [row,TwelveHighUpper.bare_row_card,gx]
  have loc := ordinary_local_of_maximum_independent ji (js.trans ha.symm)
  obtain ⟨aJ,ah⟩ := mem_inter.mp aj
  obtain ⟨iJ,ih⟩ := mem_sdiff.mp ij
  have ai : a≠i := fun h => ih (h ▸ ah)
  have notpriv : ¬OrdinaryPrivateAt G J i v := fun h => h.2.2 a aJ ai va
  obtain ⟨p,hp,pv,np,ph⟩ := private_choice c.fourFree loc iJ notpriv vi pair
  let R := (J.erase a).erase i
  have rs : R.card=8 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ai.symm,iJ⟩),card_erase_of_mem aJ,js]
  have rj : R⊆J := (erase_subset _ _).trans (erase_subset _ _)
  have sees : J.filter (G.Adj v)={a,i} := by
    have sub : ({a,i} : Finset (Fin 67))⊆J.filter (G.Adj v) :=
      insert_subset (mem_filter.mpr ⟨aJ,va⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨iJ,vi⟩))
    apply (eq_of_subset_of_card_le sub _).symm
    simpa [ai] using only
  have pvR : p∉R := fun h => hp.1 (rj h)
  have vvR : v∉R := fun h => vj (rj h)
  let T := insert v (insert p R)
  have pi := indep_insert_of_misses (ji.mono rj) (x:=p)
    (fun z hz => hp.2.2 z (rj hz) (mem_erase.mp hz).1)
  have ti : G.IsIndepSet T := indep_insert_of_misses pi (x:=v) (by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact np
    intro vz
    have h : z∈J.filter (G.Adj v) := mem_filter.mpr ⟨rj m,vz⟩
    rw [sees,mem_insert,mem_singleton] at h
    exact h.elim (mem_erase.mp (mem_erase.mp m).2).1 (mem_erase.mp m).1)
  have ts : T.card=10 := by
    unfold T
    rw [card_insert_of_notMem (by simp [pv.symm,vvR]),card_insert_of_notMem pvR,rs]
  have eq : T∩H=(J∩H).erase a := by
    ext z
    simp only [T,R,mem_inter,mem_erase,mem_insert]
    grind
  have high : (J∩H).card=5 := by rw [row]; exact (ManyHigh.bare_row_cut (G:=G) (H:=H) x).2.trans dx
  have four : (T∩H).card=4 := by rw [eq,card_erase_of_mem aj,high]
  have full (z) (hz : z∈R) : Bare G x z := (mem_filter.mp (show z∈bareRow G x by rw [←row]; exact rj hz)).2
  have rt : R⊆T := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have xt : x∉T := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<R.card by omega)
    exact fun h => ti h (rt hz) (full z hz).1.ne (full z hz).1
  have seen : R.card≤bareContacts G T x := card_le_card fun z hz => mem_filter.mpr ⟨rt hz,full z hz⟩
  have big := four_retained_high c ha ti ts four xt
  rw [eq] at big
  have := sum_erase_add (J∩H) (bareDegree G) aj
  omega

#print axioms private_choice
#print axioms mixed_swap
end Erdos151.Order67.TenSlack
