import Order67ThirteenHighTenNineMissing

/-! Directed high-pair losses bound the size of mixed fibres. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x i p : Fin 67}

theorem NineRow.mate_loss (r : NineRow G H J x) (il : i∈J \ H)
    (S : Finset (Fin 67)) (sub : S⊆matesAt G H J i) (k : Nat)
    (sparse : ∀ u∈S, k≤((S.erase u).filter fun v => ¬G.Adj u v).card) :
    S.card*k≤∑ a∈J∩H,slotLoss G H J a := by
  obtain ⟨f,inj,hit⟩ := r.mate_map (mem_sdiff.mp il).1
  have fs : S.image f⊆J∩H := by
    intro z hz
    obtain ⟨u,m,rfl⟩ := mem_image.mp hz
    exact (hit u (sub m)).1
  have pt (u) (hu : u∈S) : k≤ slotLoss G H J (f u) := by
    let R := (S.erase u).filter fun v => ¬G.Adj u v
    have rt : R⊆matesAt G H J i := (filter_subset _ _).trans ((erase_subset _ _).trans sub)
    have rn : R.card=(R.image f).card := (card_image_of_injOn (inj.mono (show (R : Set (Fin 67))⊆matesAt G H J i from rt))).symm
    have km : k≤(R.image f).card := (sparse u hu).trans_eq rn
    obtain ⟨uj,_,au,pu⟩ := hit u (sub hu)
    have info (v) (hv : v∈R) : f v≠f u :=
      fun e => (mem_erase.mp (mem_filter.mp hv).1).1 (inj (rt hv) (sub hu) e)
    apply km.trans
    apply r.absent_bound uj
    · intro z hz
      obtain ⟨v,m,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨info v m,(hit v (rt m)).1⟩
    intro z hz
    obtain ⟨v,m,rfl⟩ := mem_image.mp hz
    obtain ⟨vj,_,av,pv⟩ := hit v (rt m)
    exact r.mixed_missing il uj vj (info v m).symm (mate_data (sub hu)).1 (mate_data (rt m)).1
      (mem_erase.mp (mem_filter.mp m).1).1.symm (mem_filter.mp m).2 au av pu pv
  have small := sum_le_sum pt
  rw [sum_const,smul_eq_mul] at small
  have bound := sum_le_sum_of_subset (f:=slotLoss G H J) fs
  rw [sum_image (inj.mono (show (S : Set (Fin 67))⊆matesAt G H J i from sub))] at bound
  exact small.trans bound

theorem NineRow.mate_common (r : NineRow G H J x) (il : i∈J \ H)
    (few : (∑ a∈J∩H,slotLoss G H J a)≤5) (pi : G.Adj p i)
    (S : Finset (Fin 67)) (sub : S⊆matesAt G H J i) (star : ∀ u∈S,G.Adj u p) : S.card≤2 := by
  by_contra! big
  have sparse (u) (hu : u∈S) : 2≤((S.erase u).filter fun v => ¬G.Adj u v).card := by
    have all (v) (hv : v∈S.erase u) : ¬G.Adj u v := by
      obtain ⟨vu,m⟩ := mem_erase.mp hv
      intro uv
      have cl : G.IsNClique 1 ({v} : Finset (Fin 67)) := by
        refine ⟨?_,by simp⟩
        intro z hz w hw ne
        exact (ne ((mem_singleton.mp hz).trans (mem_singleton.mp hw).symm)).elim
      have two := cl.insert (a:=u) (fun z hz => (mem_singleton.mp hz).symm ▸ uv)
      have three := two.insert (a:=p) (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact (star _ hu).symm
        exact (star _ m).symm)
      exact r.ctx.fourFree _ (three.insert (a:=i) (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact pi.symm
        · exact (mate_data (sub hu)).2.1.symm
        exact (mate_data (sub m)).2.1.symm))
    rw [filter_eq_self.mpr all,card_erase_of_mem hu]
    omega
  have := r.mate_loss il S sub 2 sparse
  omega

theorem NineRow.mate_sparse (r : NineRow G H J x) (il : i∈J \ H)
    (few : (∑ a∈J∩H,slotLoss G H J a)≤5) :
    (matesAt G H J i).card≤2*(2-(privateLows G H J i).card) := by
  let M := matesAt G H J i
  have sm := r.low_mate_bound il
  by_cases pos : 0<(privateLows G H J i).card
  · obtain ⟨p,hp⟩ := card_pos.mp pos
    have := r.mate_common il few (mem_private_lows hp).2.2.1 M Subset.rfl (fun _ h => r.mate_private il h hp)
    unfold M at *
    omega
  suffices M.card≤4 by unfold M at *; omega
  by_contra! big
  have sparse (u) (hu : u∈M) : 2≤((M.erase u).filter fun v => ¬G.Adj u v).card := by
    have small := r.mate_common il few (mate_data hu).2.1 ((M.erase u).filter (G.Adj u))
      ((filter_subset _ _).trans (erase_subset _ _)) (fun _ h => (mem_filter.mp h).2.symm)
    have := card_filter_add_card_filter_not (s:=M.erase u) (G.Adj u)
    have := card_erase_of_mem hu
    omega
  have := r.mate_loss il M Subset.rfl 2 sparse
  omega

#print axioms NineRow.mate_loss
#print axioms NineRow.mate_common
#print axioms NineRow.mate_sparse
end Erdos151.Order67.TenSlack
