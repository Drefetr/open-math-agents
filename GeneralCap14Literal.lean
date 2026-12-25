import GeneralCap14SmallScalar

/-!
# Why completion cannot substitute for the actual cap

We do not assume that an order with H n ≤ 14 occurs in 85 through 97.
The sharp obstruction to the scalar estimate with a literal cap is
already a maximal triangle-free graph, with empty retained links.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem complete_extension (tf : G.CliqueFree 3) :
    ∃ F : SimpleGraph (Fin n), G ≤ F ∧ F.CliqueFree 3 ∧ Complete F := by
  let candidates := {F : SimpleGraph (Fin n) | G ≤ F ∧ F.CliqueFree 3}
  have start : candidates.Nonempty := ⟨G,le_rfl,tf⟩
  obtain ⟨F,⟨sub,free⟩,mx⟩ := candidates.toFinite.exists_maximal start
  refine ⟨F,sub,free,?_⟩
  intro x y ne miss
  by_contra gap
  let J := F ⊔ SimpleGraph.edge x y
  have inc : F ≤ J := le_sup_left
  have common {z} (xz : J.Adj x z) (yz : J.Adj y z) : False := by
    have nx := xz.ne.symm
    have ny := yz.ne.symm
    apply gap
    exact ⟨z,by simpa [J,sup_adj,edge_adj,nx,ny] using xz,
      by simpa [J,sup_adj,edge_adj,nx,ny] using yz⟩
  have old {a b c} (ab : J.Adj a b) (ac : J.Adj a c) (bc : J.Adj b c) : F.Adj a b := by
    rcases (sup_adj ..).mp ab with e | e
    · exact e
    rcases (edge_adj ..).mp e with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
    · exact (common ac bc).elim
    · exact (common bc ac).elim
  have good : J.CliqueFree 3 := by
    intro T t
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp t
    exact free _ (F.is3Clique_triple_iff.mpr ⟨old ab ac bc,old ac ab bc.symm,
      old bc ab.symm ac.symm⟩)
  have back : J ≤ F := mx (show J ∈ candidates from ⟨sub.trans inc,good⟩) inc
  have xy : J.Adj x y := (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))
  exact miss (back xy)

/-- The minimum triangle-free independence number is attained on a
complete host in the sense of the reduction. All its edges are bare. -/
theorem complete_at_H (n : ℕ) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧ Complete F ∧ graphCap F (H n) := by
  let sizes := {k : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ S, G.IsNIndepSet k S}
  have bound : BddAbove sizes := by
    refine ⟨n,?_⟩
    intro k h
    obtain ⟨S,ind⟩ := h ⊥ (cliqueFree_bot (by decide : 2 ≤ 3))
    simpa [ind.card_eq] using card_le_univ S
  have tooBig : ¬ ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ S, G.IsNIndepSet (H n + 1) S := by
    intro h
    exact (Nat.not_succ_le_self (H n)) (le_csSup bound (show H n + 1 ∈ sizes from h))
  push Not at tooBig
  obtain ⟨G,tf,no⟩ := tooBig
  obtain ⟨F,sub,free,done⟩ := complete_extension tf
  refine ⟨F,free,done,(graphCap_iff_order67Cap ..).mpr ?_⟩
  intro S safe
  by_contra! large
  obtain ⟨T,incl,size⟩ := exists_subset_card_eq (s := S) (show H n + 1 ≤ S.card by omega)
  refine no T ⟨?_,size⟩
  intro x hx y hy _ adj
  exact safe.2 x (incl hx) y (incl hy) ⟨sub adj, fun ⟨z,zx,zy⟩ =>
    free _ (F.is3Clique_triple_iff.mpr ⟨zx,zy,sub adj⟩)⟩

theorem empty_retention (tf : G.CliqueFree 3) :
    ∃ L : Links G (fun _ => 0), Retained L := by
  have off (x y) : ¬ (markedGraph G).Adj x y := by
    rintro ⟨xy,z,zx,zy⟩
    exact tf _ (G.is3Clique_triple_iff.mpr ⟨zx,zy,xy⟩)
  have empty (x) : graphDegree (markedGraph G) x = 0 := by
    simp [graphDegree,off]
  let L : Links G (fun _ => 0) := {
    F := fun _ => ⊥
    onLink := fun _ _ _ e => False.elim e
    extendsLink := fun _ _ _ a b c =>
      (tf _ (G.is3Clique_triple_iff.mpr ⟨a,b,c⟩)).elim
    free := fun _ _ _ _ h => h.1
    minDegree := fun _ _ e => (off _ _ e).elim
    maxDegree := fun _ _ e => (off _ _ e).elim
    floor := fun y => by
      rw [empty,show linkFloor 0 0 = 0 by decide]
      exact Nat.zero_le _
  }
  have zero : gcount (fun _ : Fin n => False) = 0 := by simp [gcount,graphSupport]
  refine ⟨L,fun v => ⟨fun _ => False,zero,fun _ h => h.elim,fun {_ _} h => h.elim⟩,?_⟩
  intro v
  refine ⟨fun _ => False,zero,?_⟩
  change Saturated (⊥ : SimpleGraph (Fin n)) ((markedGraph G).Adj v) _
  exact ⟨fun {_ _} h => False.elim h,fun _ _ _ h => h.1,fun {_ _} h => (off _ _ h).elim,
    fun _ h => (off _ _ h).elim,fun _ h => h.elim,fun {_ _} h => h.elim,
    fun x => by simp [graphDegree]⟩

/-- With the literal cap, even imposing completion, no signing and full
retention admits a counterexample exactly when H n ≤ 14. The reverse
direction constructs a triangle-free example from this hypothesis. -/
theorem literal_failure_iff (lo : 85 ≤ n) (hi : n ≤ 97) :
    (∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ graphCap G 14 ∧ Complete G ∧
      NoSigning G ∧ (∃ L : Links G (fun _ => 0), Retained L) ∧
      (((n+1)*(n-27) : ℕ) : ℤ) < 28*X14 G + 18*D14 G) ↔ H n ≤ 14 := by
  constructor
  · rintro ⟨G,h4,cap,_,_,_,fails⟩
    have good : Colourable G := by
      by_contra bad
      exact fails.not_ge ((scalar_iff_noncolourable lo hi h4 cap).mpr bad)
    obtain ⟨S,sz,safe⟩ := safe_of_colourable good
    exact sz ▸ (graphCap_iff_order67Cap ..).mp cap S safe
  intro low
  obtain ⟨G,tf,done,small⟩ := complete_at_H n
  have h4 : G.CliqueFree 4 := tf.mono (by decide)
  have cap : graphCap G 14 := fun S h => (small S h).trans low
  have good : Colourable G := by
    refine ⟨fun _ _ => false, fun _ _ => rfl,?_⟩
    intro x y z xy yz zx
    exact (tf _ (G.is3Clique_triple_iff.mpr ⟨xy.1,zx.1.symm,yz.1⟩)).elim
  refine ⟨G,h4,cap,done,?_,empty_retention tf,colourable_scalar_fails lo hi h4 cap good⟩
  rintro _ _ _ _ ⟨x,y,z,xy,xz,yz,_⟩
  exact tf _ (G.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)

/-- This equivalence decides no new Ramsey value. -/
theorem literal_universal_iff (lo : 85 ≤ n) (hi : n ≤ 97) :
    (∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → graphCap G 14 →
      28*X14 G + 18*D14 G ≤ (((n+1)*(n-27) : ℕ) : ℤ)) ↔ 15 ≤ H n := by
  constructor
  · intro all
    by_contra! low
    obtain ⟨G,h4,cap,_,_,_,bad⟩ := (literal_failure_iff lo hi).mpr (by omega)
    exact bad.not_ge (all G h4 cap)
  intro high G h4 cap
  apply (scalar_iff_noncolourable lo hi h4 cap).mpr
  intro good
  obtain ⟨S,size,safe⟩ := safe_of_colourable good
  have := (graphCap_iff_order67Cap ..).mp cap S safe
  omega

end Erdos151.GeneralLower.PaidDeletion.DirectBand
