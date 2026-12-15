import Order67G11PureAnchorCapacity

/-! A private group of size three has at least seven contacts into
two disjoint triangles when every cross edge has comparable anchor sets. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z w : V}

private theorem only_at (tight : ((P G x y).filter (G.Adj z)).card = 1) {p q : V} (hp : p ∈ P G x y) (zp : G.Adj z p)
    (hq : q ∈ P G x y) (zq : G.Adj z q) : q = p := by
  obtain ⟨u,e⟩ := card_eq_one.mp tight
  have p' : p ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hp,zp⟩
  have q' : q ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hq,zq⟩
  rw [e,mem_singleton] at p' q'
  exact q'.trans p'.symm

theorem shared_contact_at (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (hz : z ∈ Z G x) (hw : w ∈ Z G x) (ne : z ≠ w) (hy : y ∈ full G x)
    (tz : ((P G x y).filter (G.Adj z)).card = 1)
    (tw : ((P G x y).filter (G.Adj w)).card = 1) {p : V}
    (hp : p ∈ P G x y) (zp : G.Adj z p) (wp : G.Adj w p) :
    G.Adj z w ∧ ¬ A G x z ⊆ A G x w := by
  have sy : y ∈ S G x := (mem_filter.mp hy).1
  have zw : G.Adj z w := by
    by_contra no
    let B := (P G x y).erase p ∪ ({z,w} : Finset V)
    have zz (a) (ha : a ∈ (P G x y).erase p) : ¬ G.Adj z a :=
      fun za => (mem_erase.mp ha).1
        (only_at tz hp zp (mem_of_mem_erase ha) za)
    have ww (a) (ha : a ∈ (P G x y).erase p) : ¬ G.Adj w a :=
      fun wa => (mem_erase.mp ha).1
        (only_at tw hp wp (mem_of_mem_erase ha) wa)
    have ind : G.IsIndepSet B := by
      intro a ha b hb diff e
      change a ∈ B at ha
      change b ∈ B at hb
      simp only [B,mem_union,mem_insert,mem_singleton] at ha hb
      rcases ha with h|rfl|rfl <;> rcases hb with g|rfl|rfl
      · exact private_independent G x y (mem_of_mem_erase h) (mem_of_mem_erase g) diff e
      · exact zz _ h e.symm
      · exact ww _ h e.symm
      · exact zz _ g e
      · exact e.ne rfl
      · exact no e
      · exact ww _ g e
      · exact no e.symm
      · exact e.ne rfl
    have free : Safe G ((S G x).erase y ∪ B) := by
      refine safe_union_of_independent ?_ ind ?_
      · intro a ha b hb
        exact independent pure (mem_of_mem_erase ha) (mem_of_mem_erase hb)
      intro a ha b hb
      simp only [B,mem_union,mem_insert,mem_singleton] at hb
      rcases hb with h|rfl|rfl
      · exact (private_contact (mem_of_mem_erase h)).2 a ha
      · exact zero_contact (mem_of_mem_erase ha) hz
      · exact zero_contact (mem_of_mem_erase ha) hw
    have sub : ({z,w} : Finset V) ⊆ Z G x := insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr hw⟩
    have dis : Disjoint ((S G x).erase y) B :=
      disjoint_union_right.mpr ⟨(disjoint_P G x y).mono (erase_subset _ _) (erase_subset _ _),
        (disjoint_Z G x).mono (erase_subset _ _) sub⟩
    have num := cap _ free
    rw [card_union_of_disjoint dis] at num
    unfold B at num
    rw [card_union_of_disjoint ((P_disjoint_Z sy).mono (erase_subset p _) sub),
      card_erase_of_mem hp,card_erase_of_mem sy,full_size pure cap hy,r,card_S,d] at num
    simp [ne] at num
  refine ⟨zw,fun incl => ?_⟩
  obtain ⟨q,hq,zq,h⟩ := protect pure cap hz hy
  obtain rfl := only_at tz hp zp hq zq
  rcases h with bare|⟨a,ha,za,pa⟩
  · exact bare.2 ⟨w,zw.symm,wp⟩
  have aw := (mem_filter.mp (incl (mem_filter.mpr ⟨mem_of_mem_erase ha,za.symm⟩))).2
  apply h4 _ ((G.is3Clique_triple_iff.mpr ⟨zw,zp,wp⟩).insert (a := a) ?_)
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact za.symm
  · exact aw
  · exact pa.symm

theorem horizontal_count (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11) (p : Fin 6 ↪ V)
    (hz : ∀ i, p i ∈ Z G x)
    (hor : ∀ i j : Fin 6, i ≠ j → i.val / 3 = j.val / 3 → G.Adj (p i) (p j))
    (major : 7 ≤ (full G x).card)
    (dense : ∀ i, 5 ≤ rZ G x (p i) + (A G x (p i)).card)
    (cross : ∀ i j : Fin 6, i.val / 3 ≠ j.val / 3 → G.Adj (p i) (p j) →
      A G x (p i) ⊆ A G x (p j) ∨ A G x (p j) ⊆ A G x (p i)) : False := by
  let F := fun (i : Fin 6) (a : V) => ((P G x a).filter (G.Adj (p i))).card
  have top (i : Fin 6) : ∑ y ∈ full G x, F i y ≤ 8 := by
    unfold F
    have := private_capacity h4 cap x (p i)
    have := dense i
    omega
  have lower (y) (hy : y ∈ full G x) : 7 ≤ ∑ i, F i y := by
    by_contra! cheap
    have unique (i : Fin 6) : F i y = 1 := by
      rw [← add_sum_erase _ _ (mem_univ i)] at cheap
      have rest := sum_le_sum (s:=univ.erase i)
        (fun j _ => show 1 ≤ F j y from has_contact pure cap (hz j) hy)
      rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin] at rest
      have : 1 ≤ F i y := has_contact pure cap (hz i) hy
      omega
    have pick (i : Fin 6) : ∃ q ∈ P G x y, G.Adj (p i) q := by
      obtain ⟨q,hq,adj,_⟩ := protect pure cap (hz i) hy
      exact ⟨q,hq,adj⟩
    choose q mem adj using pick
    have diff (i j : Fin 6) (ij : i.val / 3 ≠ j.val / 3) : q i ≠ q j := by
      intro eq
      have ne : p i ≠ p j := p.injective.ne (by rintro rfl; exact ij rfl)
      have jq : G.Adj (p j) (q i) := eq.symm ▸ adj j
      have h := shared_contact_at h4 pure cap d (hz i) (hz j) ne hy
        (unique i) (unique j) (mem i) (adj i) jq
      have g := shared_contact_at h4 pure cap d (hz j) (hz i) ne.symm hy
        (unique j) (unique i) (mem i) jq (adj i)
      exact (cross _ _ ij h.1).elim h.2 g.2
    have two (i j k : Fin 6) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
        (e : i.val/3 = j.val/3) (f : i.val/3 = k.val/3) :
        2 ≤ ({q i,q j,q k} : Finset V).card := by
      by_contra! small
      have same := card_le_one.mp (show ({q i,q j,q k} : Finset V).card ≤ 1 by omega)
      have u : q i = q j := same _ (by simp) _ (by simp)
      have v : q i = q k := same _ (by simp) _ (by simp)
      have tri := G.is3Clique_triple_iff.mpr
        ⟨hor i j ij e,hor i k ik f,hor j k jk (e.symm.trans f)⟩
      apply h4 _ (tri.insert (a:=q i) ?_)
      intro z hz'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with rfl|rfl|rfl
      · exact (adj i).symm
      · rw [u]; exact (adj j).symm
      · rw [v]; exact (adj k).symm
    let L : Finset V := {q 0,q 1,q 2}
    let R : Finset V := {q 3,q 4,q 5}
    have dis : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro z l r
      simp only [L,R,mem_insert,mem_singleton] at l r
      rcases l with l|l|l <;> rcases r with r|r|r <;>
        exact diff _ _ (by decide) (l.symm.trans r)
    have sub : L ∪ R ⊆ P G x y := by
      intro z h
      simp only [L,R,mem_union,mem_insert,mem_singleton] at h
      rcases h with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> exact mem _
    have size := card_le_card sub
    rw [card_union_of_disjoint dis,full_size pure cap hy,r,d] at size
    have : 2 ≤ L.card := two 0 1 2 (by decide) (by decide) (by decide) rfl rfl
    have : 2 ≤ R.card := two 3 4 5 (by decide) (by decide) (by decide) rfl rfl
    omega
  have a := sum_le_sum lower
  have b := sum_le_sum (s:=univ) (fun i _ => top i)
  rw [sum_const,smul_eq_mul,sum_comm] at a
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  omega

#print axioms horizontal_count
end Erdos151.Order67.G11.PureAnchor
