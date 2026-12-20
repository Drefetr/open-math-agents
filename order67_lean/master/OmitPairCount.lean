import order67_lean.master.Omit

/-! Each triangle contributes at most one unordered conflict to the
graph on eligible labels. The two orientations are counted explicitly. -/
namespace Erdos151.Order67.Master.Omit
open Reduction Exterior41
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open private face_mem from order67_lean.master.OmitCount

variable {Q : Host} {x y z : V} {p q : Edge} {c : Paint}

private def majority (c : Paint) (f : Face) : Edge × Edge :=
  let x := f.1
  let y := f.2.1
  let z := f.2.2
  if c y z = c z x then (key z y,key z x)
  else if c z x = c x y then (key x y,key x z) else (key y x,key y z)

private theorem majority_sorted (good : Good Q c) (t : Tri Q x y z)
    (hp : key x y ∈ eligible Q c) (hq : key x z ∈ eligible Q c) (lt : y < z) :
    ∃ f ∈ faces Q, majority c f = (key x y,key x z) ∨ majority c f = (key x z,key x y) := by
  have h₁ := safe_edge good t hp
  have h₂ := safe_edge good t.rotate.rotate (show key z x ∈ eligible Q c by rw [key_swap];exact hq)
  have same := (show ∀ a b c : Bool, b ≠ c → a ≠ b → c = a by decide) _ _ _ h₁ h₂
  by_cases a : x < y
  · exact ⟨_,face_mem t a lt,.inl (by simp only [majority,if_neg h₁,if_pos same])⟩
  by_cases b : z < x
  · exact ⟨_,face_mem t.rotate lt b,.inr (by simp only [majority,if_pos same])⟩
  have xt : y < x := lt_of_le_of_ne (le_of_not_gt a) (fun e => Q.loopless x (e ▸ t.1))
  have tx : x < z := lt_of_le_of_ne (le_of_not_gt b) (fun e => Q.loopless z (e ▸ t.2.2))
  have u : Tri Q y x z := ⟨Q.symm t.1,Q.symm t.2.2,Q.symm t.2.1⟩
  have l : c x z ≠ c z y := by rw [good.1 x z,good.1 z y];exact Ne.symm h₁
  have r : c z y ≠ c y x := by rw [good.1 z y,good.1 y x];exact Ne.symm h₂
  exact ⟨_,face_mem u xt tx,.inl (by simp only [majority,if_neg l,if_neg r])⟩

private theorem covered (good : Good Q c) (hp : p ∈ eligible Q c)
    (hq : q ∈ eligible Q c) (pq : conflict Q p q) :
    ∃ f ∈ faces Q, majority c f = (p,q) ∨ majority c f = (q,p) := by
  obtain ⟨x,y,z,t,rfl,rfl⟩ := pq
  rcases lt_trichotomy y z with lt|eq|gt
  · exact majority_sorted good t hp hq lt
  · exact False.elim (Q.loopless z (eq ▸ t.2.1))
  have u : Tri Q x z y := ⟨Q.symm t.2.2,Q.symm t.2.1,Q.symm t.1⟩
  obtain ⟨f,hf,h⟩ := majority_sorted good u hq hp gt
  exact ⟨f,hf,h.symm⟩

theorem conflict_count (good : Good Q c) {A : Finset Edge} (sub : A ⊆ eligible Q c) :
    (∑ x ∈ A, (A.filter (conflict Q x)).card) ≤ 2 * (faces Q).card := by
  let F := (A ×ˢ A).filter fun t => conflict Q t.1 t.2
  have count : F.card = ∑ x ∈ A, (A.filter (conflict Q x)).card := by
    unfold F
    simp only [Finset.card_filter,Finset.sum_product]
  let L := (faces Q).image (majority c)
  let R := (faces Q).image (fun t => (majority c t).swap)
  have inc : F ⊆ L ∪ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp mem
    obtain ⟨f,hf,eq|eq⟩ := covered good (sub hx) (sub hy) e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hf,eq⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hf,by simp [eq]⟩)
  have a := Finset.card_le_card inc
  have b := Finset.card_union_le L R
  have l : L.card ≤ (faces Q).card := Finset.card_image_le
  have r : R.card ≤ (faces Q).card := Finset.card_image_le
  omega

end Erdos151.Order67.Master.Omit
