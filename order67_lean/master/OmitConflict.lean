import order67_lean.master.OmitCount

/-! Two edge labels conflict exactly when they share a triangle.
A three-clique of such labels either forms a star with all three
chords, or consists of the edges of one original triangle. -/
namespace Erdos151.Order67.Master.Omit
open Reduction Exterior41
set_option maxRecDepth 10000

def conflict (Q : Host) (p q : Edge) : Prop :=
  ∃ x y z, Tri Q x y z ∧ p = key x y ∧ q = key x z

variable {Q : Host} {x y z : V} {p q r : Edge} {c : Paint}

private theorem ne (e : Q.adj x y) : x ≠ y := fun h => Q.loopless y (h ▸ e)

private theorem incident (h : conflict Q (key x y) r) :
    (∃ w, Tri Q x y w ∧ r = key x w) ∨ (∃ w, Tri Q y x w ∧ r = key y w) := by
  obtain ⟨a,b,w,t,e,f⟩ := h
  rcases key_eq e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨w,t,f⟩
  · exact .inr ⟨w,t,f⟩

theorem conflict_symm (h : conflict Q p q) : conflict Q q p := by
  obtain ⟨x,y,z,t,rfl,rfl⟩ := h
  exact ⟨x,z,y,⟨Q.symm t.2.2,Q.symm t.2.1,Q.symm t.1⟩,rfl,rfl⟩

theorem conflict_irrefl (Q : Host) (p : Edge) : ¬ conflict Q p p := by
  rintro ⟨x,y,z,t,rfl,h⟩
  rcases key_eq h with ⟨_,e⟩ | ⟨e,_⟩
  · exact ne t.2.1 e
  · exact ne t.2.2 e.symm

theorem conflict_triangle_free (k : K4Free Q) (good : Good Q c)
    (hp : p ∈ eligible Q c) (hq : q ∈ eligible Q c) (hr : r ∈ eligible Q c)
    (pq : conflict Q p q) (pr : conflict Q p r) : ¬ conflict Q q r := by
  intro qr
  obtain ⟨x,y,z,t,rfl,rfl⟩ := pq
  rcases incident pr with ⟨w,a,wa⟩|⟨w,a,wa⟩ <;>
    rcases incident qr with ⟨u,b,ub⟩|⟨u,b,ub⟩
  · rcases key_eq (wa.symm.trans ub) with ⟨_,rfl⟩|⟨e,_⟩
    · exact k x y z w t.1 (Q.symm t.2.2) (Q.symm a.2.2)
        ⟨t.2.1,b.2.1,Q.symm a.2.1⟩
    exact ne b.2.2 e.symm
  · rcases key_eq (wa.symm.trans ub) with ⟨e,_⟩|⟨_,e⟩
    · exact ne t.2.2 e.symm
    rw [wa,e] at qr
    exact conflict_irrefl Q _ qr
  · rcases key_eq (wa.symm.trans ub) with ⟨e,_⟩|⟨_,e⟩
    · exact ne t.1 e.symm
    exact ne a.2.1 e.symm
  · rcases key_eq (wa.symm.trans ub) with ⟨e,_⟩|⟨_,e⟩
    · exact ne t.2.1 e
    rw [wa,e] at hr
    rw [key_swap x z] at hq
    have h₁ := safe_edge good t hp
    have h₂ := safe_edge good t.rotate hr
    have h₃ := safe_edge good t.rotate.rotate hq
    exact (show ∀ x y z : Bool, y ≠ z → z ≠ x → x ≠ y → False by decide)
      _ _ _ h₁ h₂ h₃

theorem choose_omissions (k : K4Free Q) (good : Good Q c) {L : Int}
    (h : L ≤ edges Q - triangles Q) :
    ∃ A : Finset Edge, A ⊆ eligible Q c ∧ omitGain L ≤ A.card ∧
      ∀ p ∈ A, ∀ q ∈ A, ¬ conflict Q p q :=
  omission_independent (R := conflict Q) (fun h => conflict_symm h) (conflict_irrefl Q)
    (fun _ hp _ hq _ hr => conflict_triangle_free k good hp hq hr)
    (h.trans (eligible_size Q c))

end Erdos151.Order67.Master.Omit
