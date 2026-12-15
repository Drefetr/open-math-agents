import Order67G11CoreExcessLight

/-! If exactly two vertices have degree nine, every codegree-four edge
at a degree-eight vertex goes to one of them. It forces the other edge too. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y a b : Fin n}

structure Hubs (G Q : SimpleGraph (Fin n)) (a b : Fin n) : Prop where
  core : Critical G Q
  cert : Nonempty Certificates
  ne : a ≠ b
  da : Q.degree a = 9
  db : Q.degree b = 9
  rest : ∀ v ∈ active Q, v ≠ a → v ≠ b → Q.degree v = 8

def Both (Q : SimpleGraph (Fin n)) (a b x : Fin n) :=
  Q.Adj a x ∧ Q.Adj b x ∧ cd Q a x = 4 ∧ cd Q b x = 4

def Charged (Q : SimpleGraph (Fin n)) (a b v : Fin n) :=
  Q.Adj a v ∧ Q.Adj b v ∧ ¬Both Q a b v ∧ ∃ x, Both Q a b x ∧ Q.Adj v x

namespace Hubs
variable (h : Hubs G Q a b)
include h

theorem swap : Hubs G Q b a :=
  ⟨h.core,h.cert,h.ne.symm,h.db,h.da,fun _ t p q => h.rest _ t q p⟩

theorem act : a ∈ active Q :=
  mem_filter.mpr ⟨mem_univ _,h.da.symm ▸ (by decide : 0 < 9)⟩

theorem chart : Nonempty (Chart Q a 9) := by
  obtain ⟨c⟩ := h.cert
  exact chart_exists h.core h.act h.da le_rfl c.u c.hu

theorem light (hv : Q.degree v = 8) : Light Q v := by
  obtain ⟨c⟩ := h.cert
  exact light_of_eight c h.core hv

theorem ends (hv : Q.degree v = 8) (vx : Q.Adj v x) (four : cd Q v x = 4) :
    x = a ∨ x = b := by
  by_contra! bad
  exact DegreeEight.no_codegree_four_core8 Q h.core.four h.core.oma_bad h.core.oma_del
    vx hv (h.rest x (active_of_adj vx) bad.1 bad.2)
    ((DegreeEight.link_degree_eq_filter Q v ⟨x,vx⟩).trans four)

theorem both (hv : Q.degree v = 8) (vx : Q.Adj v x) (four : 4 ≤ cd Q v x) :
    Both Q a b v := by
  obtain ⟨p,y,ne,vy,q⟩ := (h.light hv).mate x vx four
  have ex (z) (hz : z = a ∨ z = b) (hz' : z ≠ x) : z = y := by
    have := h.ends hv vx p
    have := h.ends hv vy q
    grind
  have atZ (z) (hz : z = a ∨ z = b) : Q.Adj z v ∧ cd Q z v = 4 := by
    rcases eq_or_ne z x with rfl|u
    · exact ⟨vx.symm,(cd_symm Q _ _).trans p⟩
    · rw [ex z hz u]
      exact ⟨vy.symm,(cd_symm Q _ _).trans q⟩
  obtain ⟨av,f⟩ := atZ a (.inl rfl)
  obtain ⟨bv,g⟩ := atZ b (.inr rfl)
  exact ⟨av,bv,f,g⟩

theorem apart (f : Both Q a b v) :
    ¬Q.Adj a b ∧ Twins Q v a b ∧ ∀ z, Shared Q v a b z → cd Q v z = 2 := by
  obtain ⟨av,bv,p,q⟩ := f
  have hv := h.rest v (active_of_adj av) av.ne.symm bv.ne.symm
  exact (h.light hv).pair a b av.symm bv.symm h.ne
    ((cd_symm Q _ _).trans p) ((cd_symm Q _ _).trans q)

theorem low (av : Q.Adj a v) (bv : Q.Adj b v) (no : ¬Both Q a b v)
    (vx : Q.Adj v x) (bx : Both Q a b x) : score Q v ≤ 22 := by
  have hv := h.rest v (active_of_adj av) av.ne.symm bv.ne.symm
  apply (h.light hv).loss (fun _ e c => no (h.both hv e c.ge)) x vx
  exact (cd_symm Q v x).trans ((h.apart bx).2.2 v ⟨vx.symm,av,bv⟩)

theorem unique (av : Q.Adj a v) (bv : Q.Adj b v) (no : ¬Both Q a b v)
    (vx : Q.Adj v x) (bx : Both Q a b x) (vy : Q.Adj v y) (by' : Both Q a b y) :
    x = y := by
  by_contra ne
  have hv := h.rest v (active_of_adj av) av.ne.symm bv.ne.symm
  obtain ⟨p,q⟩ := (h.light hv).converse a b av.symm bv.symm h.ne
    ⟨x,y,ne,⟨vx,bx.1,bx.2.1⟩,⟨vy,by'.1,by'.2.1⟩,
      (cd_symm Q v x).trans ((h.apart bx).2.2 v ⟨vx.symm,av,bv⟩),
      (cd_symm Q v y).trans ((h.apart by').2.2 v ⟨vy.symm,av,bv⟩)⟩
  exact no ⟨av,bv,(cd_symm Q _ _).trans p,(cd_symm Q _ _).trans q⟩

end Hubs
end Erdos151.Order67.G11Core.Excess
