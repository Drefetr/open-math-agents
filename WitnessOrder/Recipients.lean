import WitnessOrder.Payers

/-!
# Payments into a degree-eight link

Each proper surviving set sends at least two edges to the rest of
the link. Its boundary positions of degree ten can each send only
one. Selection of any one position is allowed, and excludes it.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


def sources (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :=
  H.filter fun y => 10 ≤ Q.degree y ∧ degIn Q (lights Q H) y + 9 ≤ Q.degree y

def fee (Q : SimpleGraph (Fin n)) (y : Fin n) := if Q.degree y = 10 then 2 else 3

theorem source_sub (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :
    sources Q H ⊆ heavy Q H := by
  intro y hy
  obtain ⟨t,h,_⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨t,by omega⟩

theorem Stable.supports (s : Stable Q H A) (hy : y ∈ A) (hi : 10 ≤ Q.degree y) :
    y ∈ sources Q H := by
  have inc : lights Q H ⊆ H \ A := by
    intro i t
    refine mem_sdiff.mpr ⟨(mem_filter.mp t).1,fun u => ?_⟩
    have := (mem_filter.mp (s.heavy_sub u)).2
    have := (mem_filter.mp t).2
    omega
  have := deg_mono Q inc y
  have b := s.pay y hy
  unfold wt at b
  exact mem_filter.mpr ⟨s.sub hy,hi,by omega⟩

theorem Stable.boundary (s : Stable Q H A) (hy : y ∈ A)
    (edge : 0 < degIn Q (H \ A) y) : y ∈ sources Q H := by
  have b := s.pay y hy
  unfold wt at b
  exact s.supports hy (by omega)

theorem Stable.only_source (s : Stable Q H A) (cut : 2 ≤ cutMass Q A (H \ A))
    (miss : v ∉ A) (unique : ∀ z ∈ sources Q H, z = v ∨ z = y) :
    y ∈ sources Q H ∧ 11 ≤ Q.degree y ∧ y ≠ v := by
  have zero (z) (hz : z ∈ A) (ne : z ≠ y) : into Q (H \ A) z = 0 := by
    have t : ¬ 0 < degIn Q (H \ A) z := by
      intro h
      have eq := (unique z (s.boundary hz h)).resolve_right ne
      exact miss (eq ▸ hz)
    rw [valence]
    omega
  have hy : y ∈ A := by
    by_contra no
    have t : cutMass Q A (H \ A) = 0 := sum_eq_zero fun z hz =>
      zero z hz fun eq => no (eq ▸ hz)
    omega
  unfold cutMass at cut
  rw [sum_eq_single_of_mem y hy zero,valence] at cut
  have b := s.pay y hy
  unfold wt at b
  exact ⟨s.boundary hy (by omega),by omega,fun eq => miss (eq ▸ hy)⟩

theorem source_inside (Q : SimpleGraph (Fin n)) (H : Finset (Fin n)) :
    sources Q H ⊆ H := filter_subset _ _

theorem eight_charge (k : Q.CliqueFree 4) (m : Minimal Q) (dx : Q.degree x = 8)
    (surv : Survives Q (Q.neighborFinset x)) :
    6 ≤ ∑ y ∈ sources Q (Q.neighborFinset x), fee Q y := by
  let H := Q.neighborFinset x
  have hx : x ∈ sites Q := mem_sites.mpr (Q.mem_support.mp
    ((Q.degree_pos_iff_mem_support x).mp (by omega)))
  have elim (v) (hv : v ∈ H) (y) (only : ∀ z ∈ sources Q H, z = v ∨ z = y) :
      y ∈ sources Q H ∧ 11 ≤ Q.degree y ∧ y ≠ v := by
    obtain ⟨A,s,ne,miss⟩ := surv v hv
    exact s.only_source (eight_cut k m hx dx s.sub ne ⟨v,mem_sdiff.mpr ⟨hv,miss⟩⟩) miss only
  by_cases many : 3 ≤ (sources Q H).card
  · have h (i) (_ : i ∈ sources Q H) : 2 ≤ fee Q i := by unfold fee; split <;> decide
    have le := sum_le_sum h
    rw [sum_const,smul_eq_mul] at le
    exact le_trans (by omega) le
  have two : (sources Q H).card = 2 := by
    by_contra ne
    have l : (sources Q H).card ≤ 1 := by omega
    by_cases h : (sources Q H).Nonempty
    · obtain ⟨v,hv⟩ := h
      exact (elim v (source_inside Q H hv) v fun z hz =>
        .inl (card_le_one.mp l _ hz _ hv)).2.2 rfl
    obtain ⟨v,hv⟩ := mem_sites.mp hx
    exact (elim v ((mem_neighborFinset _ _ _).mpr hv) v
      fun z hz => (h ⟨z,hz⟩).elim).2.2 rfl
  obtain ⟨i,j,ne,pair⟩ := card_eq_two.mp two
  have ii : i ∈ sources Q H := by simp [pair]
  have jj : j ∈ sources Q H := by simp [pair]
  have di := (elim j (source_inside Q H jj) i (by simp [pair,or_comm])).2.1
  have dj := (elim i (source_inside Q H ii) j (by simp [pair])).2.1
  change 6 ≤ ∑ y ∈ sources Q H, fee Q y
  simp [pair,ne,fee,show Q.degree i ≠ 10 from by omega,show Q.degree j ≠ 10 from by omega]

/-- With no nines, equality requires exactly two sources and
neither source can have degree ten. -/
theorem equality_sources (k : Q.CliqueFree 4) (m : Minimal Q) (dx : Q.degree x = 8)
    (surv : Survives Q (Q.neighborFinset x))
    (no : ∀ y ∈ Q.neighborFinset x, Q.degree y ≠ 9)
    (small : (∑ y ∈ sources Q (Q.neighborFinset x), fee Q y) ≤ 6) :
    (sources Q (Q.neighborFinset x)).card = 2 ∧
    ∀ y ∈ sources Q (Q.neighborFinset x), 11 ≤ Q.degree y := by
  let H := Q.neighborFinset x
  let S := sources Q H
  have hx : x ∈ sites Q := mem_sites.mpr (Q.mem_support.mp
    ((Q.degree_pos_iff_mem_support x).mp (by omega)))
  have step (v) (hv : v ∈ H) :
      ∃ A, Stable Q H A ∧ A.Nonempty ∧ v ∉ A ∧ A ⊆ S := by
    obtain ⟨A,s,ne,miss⟩ := surv v hv
    exact ⟨A,s,ne,miss,fun y hy => s.supports hy (by
      have up := (mem_filter.mp (s.heavy_sub hy)).2
      have := no y (s.sub hy)
      omega)⟩
  change (∑ y ∈ S, fee Q y) ≤ 6 at small
  have lower (i) (_ : i ∈ S) : 2 ≤ fee Q i := by unfold fee; split <;> decide
  have le := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at le
  have two : 2 ≤ S.card := by
    have h : S.Nonempty := by
      obtain ⟨v,hv⟩ := mem_sites.mp hx
      obtain ⟨A,_,⟨i,hi⟩,_,sub⟩ := step v ((mem_neighborFinset _ _ _).mpr hv)
      exact ⟨i,sub hi⟩
    obtain ⟨v,hv⟩ := h
    obtain ⟨A,_,⟨i,hi⟩,miss,sub⟩ := step v (source_inside Q H hv)
    by_contra! low
    exact miss ((card_le_one.mp (by omega : S.card ≤ 1) _ (sub hi) _ hv) ▸ hi)
  by_cases smallS : S.card = 2
  · refine ⟨smallS,fun y hy => ?_⟩
    change y ∈ S at hy
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (S.erase y).card by rw [card_erase_of_mem hy]; omega)
    obtain ⟨other,t⟩ := mem_erase.mp hv
    obtain ⟨A,s,ne,miss,_⟩ := step v (source_inside Q H t)
    have cut := eight_cut k m hx dx s.sub ne ⟨v,mem_sdiff.mpr ⟨source_inside Q H t,miss⟩⟩
    exact (s.only_source cut miss (y := y) (by
      intro z hz
      by_cases h : z = v
      · exact .inl h
      right
      exact card_le_one.mp (show (S.erase v).card ≤ 1 by rw [card_erase_of_mem t]; omega)
        _ (mem_erase.mpr ⟨h,hz⟩) _ (mem_erase.mpr ⟨other.symm,hy⟩))).2.1
  exfalso
  have three : S.card = 3 := by omega
  have ten (y) (hy : y ∈ S) : Q.degree y = 10 := by
    by_contra ne
    have strict := sum_lt_sum lower ⟨y,hy,by simp [fee,ne]⟩
    rw [sum_const,smul_eq_mul] at strict
    omega
  have force {v i j} (hv : v ∈ S) (pair : ∀ u ∈ S, u = v ∨ u = i ∨ u = j) :
      Q.Adj i j := by
    obtain ⟨A,s,⟨u,hu⟩,miss,sub⟩ := step v (source_inside Q H hv)
    have both (t) (ht : t ∈ A) := (pair t (sub ht)).resolve_left (fun e => miss (e ▸ ht))
    have need : 2 ≤ degIn Q H u := two_link m x _ (s.sub hu)
    have lim := s.pay u hu
    rw [wt,ten u (sub hu)] at lim
    have part := deg_split Q s.sub u
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.filter (Q.Adj u)).card from
      show 0 < degIn Q A u by omega)
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    rcases both u hu with ui|uj
    · rcases both z hz with zi|zj
      · exact (e.ne (ui.trans zi.symm)).elim
      · exact ui ▸ zj ▸ e
    · rcases both z hz with zi|zj
      · exact uj ▸ zi ▸ e.symm
      · exact (e.ne (uj.trans zj.symm)).elim
  obtain ⟨i,j,l,ij,il,jl,tr⟩ := card_eq_three.mp three
  have ia : i ∈ S := by simp [tr]
  have b : j ∈ S := by simp [tr]
  have c : l ∈ S := by simp [tr]
  have r : Q.Adj i j := force c (by
    intro z hz
    simp only [tr,mem_insert,mem_singleton] at hz
    exact hz.elim (fun e => .inr (.inl e)) (fun g => g.elim (fun e => .inr (.inr e)) Or.inl))
  have t : Q.Adj j l := force ia (by simp [tr])
  have u : Q.Adj l i := force b (by
    intro z hz
    simp only [tr,mem_insert,mem_singleton] at hz
    exact hz.elim (fun e => .inr (.inr e)) (fun g => g.elim Or.inl (fun e => .inr (.inl e))))
  exact tf_link k (Subset.refl H) i j l (source_inside Q H ia) (source_inside Q H b)
    (source_inside Q H c) ⟨r,t,u⟩

/-- If every high position can pay and all have degree at most twelve,
equality in the preceding inequality requires a forbidden link. -/
theorem strict_eight {R : SimpleGraph (Fin 67)} {a : Fin 67} (k : R.CliqueFree 4)
    (m : Minimal R) (dx : R.degree a = 8) (surv : Survives R (R.neighborFinset a))
    (eq : heavy R (R.neighborFinset a) = sources R (R.neighborFinset a))
    (hi : ∀ y ∈ R.neighborFinset a, R.degree y ≤ 12) :
    6 < ∑ y ∈ sources R (R.neighborFinset a), fee R y := by
  let H := R.neighborFinset a
  let S := sources R H
  have hx : a ∈ sites R := mem_sites.mpr (R.mem_support.mp
    ((R.degree_pos_iff_mem_support a).mp (by omega)))
  have step (v) (hv : v ∈ H) :
      ∃ A, Stable R H A ∧ A.Nonempty ∧ v ∉ A ∧ A ⊆ S := by
    obtain ⟨A,s,ne,miss⟩ := surv v hv
    exact ⟨A,s,ne,miss,s.heavy_sub.trans (show heavy R _ ⊆ S from eq.subset)⟩
  by_contra! small
  change (∑ y ∈ S, fee R y) ≤ 6 at small
  have lower (i) (_ : i ∈ S) : 2 ≤ fee R i := by unfold fee; split <;> decide
  have le := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at le
  have two : 2 ≤ S.card := by
    have h : S.Nonempty := by
      obtain ⟨v,hv⟩ := mem_sites.mp hx
      obtain ⟨A,_,⟨i,hi⟩,_,sub⟩ := step v ((mem_neighborFinset _ _ _).mpr hv)
      exact ⟨i,sub hi⟩
    obtain ⟨v,hv⟩ := h
    obtain ⟨A,_,⟨i,hi⟩,miss,sub⟩ := step v (source_inside R H hv)
    by_contra! low
    exact miss ((card_le_one.mp (by omega : S.card ≤ 1) _ (sub hi) _ hv) ▸ hi)
  have no (i) (hi : i ∈ H) : R.degree i ≠ 9 := by
    intro h
    have t : i ∈ heavy R H := mem_filter.mpr ⟨hi,h.ge⟩
    have b : i ∈ S := eq.subset t
    have := (mem_filter.mp b).2.1
    omega
  have smallS : S.card = 2 := (equality_sources k m dx surv no small).1
  have eqH : heavy R (R.neighborFinset a) = S := eq
  obtain ⟨y,h,d⟩ := (eight_profile k m dx).2.2 (by rw [eqH]; exact smallS)
  have ys : y ∈ S := eqH ▸ h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (S.erase y).card by rw [card_erase_of_mem ys]; omega)
  obtain ⟨other,t⟩ := mem_erase.mp hv
  obtain ⟨A,s,⟨i,hi'⟩,miss,sub⟩ := step v (source_inside R H t)
  have one : A ⊆ {y} := by
    intro j hj
    have z : j ∈ S.erase v := mem_erase.mpr ⟨fun eq => miss (eq ▸ hj),sub hj⟩
    exact mem_singleton.mpr (card_le_one.mp
      (show (S.erase v).card ≤ 1 by rw [card_erase_of_mem t]; omega) _ z _
      (mem_erase.mpr ⟨other.symm,ys⟩))
  have hy : y ∈ A := (mem_singleton.mp (one hi')) ▸ hi'
  have zero : degIn R A y = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
    fun j hj => (mem_filter.mp hj).2.ne (mem_singleton.mp (one (mem_filter.mp hj).1)).symm)
  have t := deg_split R s.sub y
  have pay := s.pay y hy
  unfold wt at pay
  have up := hi y (s.sub hy)
  change 4 ≤ degIn R H y at d
  omega

end
end Erdos151.GeneralLower.Order27
