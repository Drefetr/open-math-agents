import HostData
import ActualPrice

/-! Transfer from one unsigned finite construction to the conclusion
on every run, every terminal signing and both sides. -/
namespace Price58.Walk
open Finset Sum
variable {U V : Type} [DecidableEq V] [DecidableEq U] [Fintype U]
  {h C : ℕ} {D : Design V h} {G : Graph (U ⊕ Fin 3)}

namespace Host
variable (p : Host D G C)

include p in
theorem k4 : FourFreeOn G univ := by
  intro x _ y _ z _ w _ xy xz xw yz yw zw
  have mx : Marked G x y := ⟨xy,z,G.symm xz,G.symm yz⟩
  have mz : Marked G z w := ⟨zw,x,xz,xw⟩
  exact p.four _ (p.only _ _ mx) _ (p.only _ _ mx.symm) _ (p.only _ _ mz)
    _ (p.only _ _ mz.symm) xy xz xw yz yw zw

def three : Three G where
  roots := roots U
  core := p.M.disjSum univ
  three := three_roots U
  inside := disjSum_mono (empty_subset _) Subset.rfl
  independent := p.free
  only := p.only
  good := p.start.old_good _
  bad := by
    rintro (x|a) hx
    · exact False.elim (left_old x hx)
    · exact one_bad p.only (fun s i => (p.signals.five s true p.positive i).bad) a
  surplus := p.surplus

end Host

/-- A common orientation for all three actual links, with minimality
and the counts expressed on unordered pairs of the actual labels. -/
def Ten (G : Graph (U ⊕ Fin 3)) : Prop :=
  (∀ a x, Marked G (inr a) (inl x) ↔ ∃ y, rim G a x y) ∧
  ∀ (s : Signing G) (b : Bool), ∃ flip, ∀ a, ∃ d : DoubleFive (s.side b) (rim G a),
    d.flip = flip ∧ Inconsistent (s.side b) (rim G a) ∧
    (∀ t, (d.clauses t).card = 5 ∧
      ∀ x y, ({x,y} : Finset U) ∈ d.clauses t ↔ rim G a x y ∧ ((s.side b).adj x y ↔ t = true)) ∧
    ∀ x y, rim G a x y →
      ¬ Inconsistent (s.side b) (fun u v => rim G a u v ∧ ¬ SamePair u v x y)

/-- The complete intended conclusion. The witnesses for pair and star
precede the universal quantifiers over signings and sides. -/
def Target (G : Graph (U ⊕ Fin 3)) (C h r : ℕ) : Prop :=
  h < r ∧ FourFreeOn G univ ∧ (∀ t, Safe G t → t.card ≤ C) ∧
  (∃ t, Safe G t ∧ t.card = C) ∧ G.Free (roots U) ∧ (roots U).card = 3 ∧
  ¬ Signable G ∧ ¬ Signable (frozen G univ) ∧ Nonempty (Signing G) ∧
  Run G C univ (univ \ roots U) 3 2 ∧
  (∀ T n f, Run G C univ T n f → T = univ \ roots U ∧ n = 3 ∧ f = 2) ∧ Ten G ∧
  ∃ c L R, (∀ y ∈ L, Bare G (inl c) (inl y)) ∧
    ∀ (s : Signing G) (b : Bool), (s.side b).ActualPrice C h r c L R

theorem Host.target [Fintype V] (p : Host D G C) (rank : Ranked D) :
    Target G C h D.S.card := by
  obtain ⟨bad,allbad,run,uniqueRun⟩ := p.three.execution C
  have o := p.outer p.start true
  obtain ⟨c,L,R,first,uniform⟩ := grouped_transfer o rank (p.start.triangleFree true)
  have price (s : Signing G) (b : Bool) : (s.side b).Price C h D.S.card c L R :=
    uniform (p.grouped s b) rfl (p.outer s b) (s.triangleFree b)
  obtain ⟨t,free,size⟩ := first.2.1
  refine ⟨D.large,p.k4,safe_bound o rank (p.safeData p.start true),
    ⟨t.disjSum ∅,p.start.safe (b := true) free,by simp [size]⟩,p.free,three_roots U,
    bad,allbad,⟨p.start⟩,run,uniqueRun,⟨full_link p.free,?_⟩,c,L,R,?_,
    fun s b => (price s b).actual⟩
  · intro s b
    refine ⟨decide (s.c p.signals.u p.signals.v ≠ b),?_⟩
    intro a
    let d := p.signals.five s b p.positive a
    exact ⟨d,rfl,d.bad,fun t => ⟨d.five t,fun x y => d.clauses_iff x y t⟩,
      fun _ _ e => d.minimal e⟩
  · intro y hy
    exact p.start.both ((price p.start true).2.2.2.2.2.2.1 y hy)
      ((price p.start false).2.2.2.2.2.2.1 y hy)

def Realised (D : Design V h) (m : ℕ) : Prop :=
  ∃ (U : Type) (_ : DecidableEq U) (_ : Fintype U) (G : Graph (U ⊕ Fin 3)),
    Nonempty (Host D G (D.S.card * m))

def Achieved (h r m : ℕ) : Prop :=
  ∃ (U : Type) (_ : DecidableEq U) (_ : Fintype U) (G : Graph (U ⊕ Fin 3)),
    Target G (r * m) h r

/-- All the index data are supplied. Only unsigned host realization remains. -/
theorem reduction (h : ℕ) :
    ∃ k : ℕ, h < k ∧ ∃ D : Design (Finset (Fin (3*k+1))) h,
      IsCube k D ∧ Ranked D ∧ h < D.S.card ∧
      ∀ m, Realised D m → Achieved h D.S.card m := by
  obtain ⟨k,hk,D,cube,rank⟩ := unbounded_design h
  refine ⟨k,hk,D,cube,rank,D.large,?_⟩
  rintro m ⟨U,dec,fin,G,⟨p⟩⟩
  exact ⟨U,dec,fin,G,p.target rank⟩

/-- Conditional all-budgets statement. The premise is the remaining
construction problem, with no price or execution conclusion assumed. -/
theorem unbounded_host
    (realise : ∀ h : ℕ, 0 < h → ∀ k : ℕ, h < k →
      ∀ D : Design (Finset (Fin (3*k+1))) h, IsCube k D → Ranked D →
        ∃ m₀, ∀ m ≥ m₀, Realised D m) :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m := by
  intro h pos
  obtain ⟨k,hk,D,cube,rank,large,transfer⟩ := reduction h
  obtain ⟨m₀,build⟩ := realise h pos k hk D cube rank
  exact ⟨_,large,m₀,fun m hm => transfer m (build m hm)⟩

end Price58.Walk
