import FourExits

namespace Erdos151.Adaptive.Component.Five
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q G : SimpleGraph (Fin n)} {x a b c d e i j v w : Fin n}
  {L R K : Finset (Fin n)}

/-- Crossing edges of a single minimal witness, oriented from L to R.
    The trigger x belongs to neither side. -/
def edges (Q : SimpleGraph (Fin n)) (L R : Finset (Fin n)) :=
  (L ×ˢ R).filter fun p => Q.Adj p.1 p.2

theorem edge : (i,j) ∈ edges Q L R ↔ i ∈ L ∧ j ∈ R ∧ Q.Adj i j := by
  simp [edges,and_assoc]

structure Split (Q : SimpleGraph (Fin n)) (x : Fin n) (L R : Finset (Fin n)) : Prop where
  free : Q.CliqueFree 4
  minimal : Minimal Q
  offL : x ∉ L
  offR : x ∉ R
  apart : ∀ ⦃u⦄, u ∈ L → u ∈ R → False
  cover : ∀ u, u = x ∨ u ∈ L ∨ u ∈ R
  few : (edges Q L R).card ≤ 4
  left : ∀ u, ∃ i j, (i,j) ∈ edges Q L R ∧ i ≠ u
  right : ∀ u, ∃ i j, (i,j) ∈ edges Q L R ∧ j ≠ u

theorem Split.swap (s : Split Q x L R) : Split Q x R L := by
  refine ⟨s.free,s.minimal,s.offR,s.offL,fun _ h k => s.apart k h,
    fun u => (s.cover u).imp_right Or.symm,?_,?_,?_⟩
  · apply le_trans _ s.few
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj,ij⟩ := edge.mp h
    exact edge.mpr ⟨hj,hi,ij.symm⟩
  · intro u
    obtain ⟨i,j,h,ne⟩ := s.right u
    obtain ⟨hi,hj,ij⟩ := edge.mp h
    exact ⟨j,i,edge.mpr ⟨hj,hi,ij.symm⟩,ne⟩
  · intro u
    obtain ⟨i,j,h,ne⟩ := s.left u
    obtain ⟨hi,hj,ij⟩ := edge.mp h
    exact ⟨j,i,edge.mpr ⟨hj,hi,ij.symm⟩,ne⟩

theorem thirds (m : Minimal Q) (ij : Q.Adj i j) :
    ∃ u v, u ≠ v ∧ Q.Adj i u ∧ Q.Adj j u ∧ Q.Adj i v ∧ Q.Adj j v := by
  obtain ⟨u,hu,v,hv,ne,ju,jv⟩ := two_iff.mp
    (two_link m i j ((mem_neighborFinset _ _ _).mpr ij))
  exact ⟨u,v,ne,(mem_neighborFinset _ _ _).mp hu,ju,(mem_neighborFinset _ _ _).mp hv,jv⟩

theorem exhaust {α : Type} {S : Finset α} {p q r t : α} (few : S.card ≤ 4)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (pq : p ≠ q) (pr : p ≠ r) (pt : p ≠ t) (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
    {y} (hy : y ∈ S) : y = p ∨ y = q ∨ y = r ∨ y = t := by
  have sub : ({p,q,r,t} : Finset α) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have card : ({p,q,r,t} : Finset α).card = 4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals simp [pq,pr,pt,qr,qt,rt]
  rw [← eq_of_subset_of_card_le sub (by omega)] at hy
  simpa only [mem_insert,mem_singleton] using hy

/-- Three crossings at v would leave just one edge wc off v. Its two
    thirds must be x and v, excluding xv. The other two edges at v
    would then each need both remaining neighbours, giving a K₄. -/
theorem Split.no_three (s : Split Q x L R) (vl : v ∈ L) (ar : a ∈ R) (br : b ∈ R) (dr : d ∈ R)
    (va : Q.Adj v a) (vb : Q.Adj v b) (vd : Q.Adj v d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : False := by
  obtain ⟨w,c,wc,wv⟩ := s.left v
  obtain ⟨wl,cr,adj⟩ := edge.mp wc
  have all {i j} (h : (i,j) ∈ edges Q L R) :
      i = v ∧ (j = a ∨ j = b ∨ j = d) ∨ i = w ∧ j = c := by
    have f := exhaust s.few (edge.mpr ⟨vl,ar,va⟩) (edge.mpr ⟨vl,br,vb⟩)
      (edge.mpr ⟨vl,dr,vd⟩) wc (by simp [ab]) (by simp [ad]) (by simp [Ne.symm wv])
      (by simp [bd]) (by simp [Ne.symm wv]) (by simp [Ne.symm wv]) h
    simp only [Prod.mk.injEq] at f
    tauto
  have ends (z) (wz : Q.Adj w z) (cz : Q.Adj c z) : z = x ∨ z = v := by
    rcases s.cover z with rfl|zl|zr
    · exact Or.inl rfl
    · exact Or.inr ((all (edge.mpr ⟨zl,cr,cz.symm⟩)).elim And.left
        (fun h => (wz.ne h.1.symm).elim))
    · rcases all (edge.mpr ⟨wl,zr,wz⟩) with h|h
      · exact (wv h.1).elim
      exact (cz.ne h.2.symm).elim
  obtain ⟨u,t,ut,wu,cu,wt,ct⟩ := thirds s.minimal adj
  have both : (u = x ∧ t = v) ∨ (u = v ∧ t = x) := by
    have := ends u wu cu
    have := ends t wt ct
    grind
  have pack : Q.Adj x w ∧ Q.Adj x c ∧ Q.Adj v w ∧ Q.Adj v c := by
    rcases both with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨wu.symm,cu.symm,wt.symm,ct.symm⟩
    · exact ⟨wt.symm,ct.symm,wu.symm,cu.symm⟩
  obtain ⟨xw,xc,vw,vc⟩ := pack
  have vx : ¬ Q.Adj v x := fun h => graphCliqueFour_false s.free h vw vc xw adj xc.symm
  have third {i z} (ri : i ∈ R) (ne : i ≠ c) (vz : Q.Adj v z) (iz : Q.Adj i z) :
      z = a ∨ z = b ∨ z = d := by
    rcases s.cover z with rfl|zl|zr
    · exact (vx vz).elim
    · rcases all (edge.mpr ⟨zl,ri,iz.symm⟩) with h|h
      · exact (vz.ne h.1.symm).elim
      exact (ne h.2).elim
    · exact (all (edge.mpr ⟨vl,zr,vz⟩)).elim And.right (fun h => (wv h.1.symm).elim)
  have dense {i} (ri : i ∈ R) (vi : Q.Adj v i) (ne : i ≠ c) :
      ∀ j, (j = a ∨ j = b ∨ j = d) → i ≠ j → Q.Adj i j := by
    obtain ⟨p,q,pq,vp,ip,vq,iq⟩ := thirds s.minimal vi
    have hp := third ri ne vp ip
    have hq := third ri ne vq iq
    have hi := (all (edge.mpr ⟨vl,ri,vi⟩)).elim And.right (fun h => (wv h.1.symm).elim)
    intro j hj ij
    have : j = p ∨ j = q := by
      have := ip.ne
      have := iq.ne
      grind
    exact this.elim (fun h => h.symm ▸ ip) (fun h => h.symm ▸ iq)
  have connect {i j} (ri : i ∈ R) (rj : j ∈ R) (vi : Q.Adj v i) (vj : Q.Adj v j)
      (hi : i = a ∨ i = b ∨ i = d) (hj : j = a ∨ j = b ∨ j = d) (ij : i ≠ j) : Q.Adj i j := by
    by_cases h : i = c
    · exact (dense rj vj (by grind) i hi ij.symm).symm
    exact dense ri vi h j hj ij
  exact graphCliqueFour_false s.free va vb vd
    (connect ar br va vb (by simp) (by simp) ab)
    (connect br dr vb vd (by simp) (by simp) bd)
    (connect ar dr va vd (by simp) (by simp) ad).symm

#print axioms Split.no_three
end
end Erdos151.Adaptive.Component.Five
