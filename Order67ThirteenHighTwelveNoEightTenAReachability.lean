import Order67ThirteenHighTwelveNoEightAllNineTenASupport

/-! Reachability below the four-neighbour vertex transports omission across all probe sides. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

theorem bareExceptPair_symm {G : SimpleGraph (Fin 67)} {x y a b : Fin 67}
    (h : bareExceptPair G x y a b) : bareExceptPair G x y b a := by
  refine ⟨flipBare h.1, ?_⟩
  intro he
  exact h.2 (he.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))

def bareGraphExceptPair (G : SimpleGraph (Fin 67)) (P : Finset (Fin 67)) (x y : Fin 67) :
    SimpleGraph {v : Fin 67 // v ∈ P} where
  Adj a b := bareExceptPair G x y a.val b.val
  symm := ⟨fun _ _ h => bareExceptPair_symm h⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

open Classical in
theorem agreement_along_crossed_walks {V : Type*} {K : SimpleGraph V} {S T : V → Prop}
    (hS : ∀ a b, K.Adj a b → (S a ↔ ¬ S b)) (hT : ∀ a b, K.Adj a b → (T a ↔ ¬ T b))
    {a b : V} (hReach : K.Reachable a b) : (S a ↔ T a) ↔ (S b ↔ T b) := by
  obtain ⟨p⟩ := hReach
  induction p with
  | nil => rfl
  | @cons u v w hEdge _ ih =>
      have hs := hS u v hEdge
      have ht := hT u v hEdge
      tauto

open Classical in
theorem ten_a_reachable_supports_impossible
    {G : SimpleGraph (Fin 67)} {P A R : Finset (Fin 67)} {x y z : Fin 67}
    (hxP : x ∈ P) (hyP : y ∈ P) (hxy : Bare G x y)
    (hxR : x ∉ R) (hyR : y ∉ R)
    (hRA : ∀ a ∈ P, a ∈ R → a ∈ A)
    (hR : ∀ a ∈ P, ∀ b ∈ P, bareExceptPair G x y a b → (a ∈ R ↔ b ∉ R))
    (hRz : ∀ r ∈ P, Bare G z r → r ∉ R)
    (hN : ∀ a ∈ P, ∃ b ∈ P, bareExceptPair G x y a b)
    (hProbe : ∀ a ∈ A, ∃ S : Finset (Fin 67), a ∉ S ∧
      (∀ u ∈ P, ∀ v ∈ P, bareExceptPair G x y u v → (u ∈ S ↔ v ∉ S)) ∧
      (z ∈ S → (x ∉ S ∧ y ∉ S) ∧ ∀ r ∈ P, Bare G z r → r ∉ S) ∧
      (z ∉ S → (x ∈ S → Bare G y z) ∧ (y ∈ S → Bare G x z))) : False := by
  let V := {v : Fin 67 // v ∈ P}
  let K := bareGraphExceptPair G P x y
  let X : V := ⟨x, hxP⟩
  let Y : V := ⟨y, hyP⟩
  let attached (u : V) : Prop := ∃ r : V, Bare G z r.val ∧ K.Reachable r u
  have hAttach (u : V) (huz : Bare G u.val z) : attached u :=
    ⟨u, flipBare huz, SimpleGraph.Reachable.refl _⟩
  have hForce (u : V) (huR : u.val ∉ R) (hu : attached u) :
      ∃ S : Finset (Fin 67), u.val ∈ S ∧ (x ∈ S → Bare G y z) ∧ (y ∈ S → Bare G x z) := by
    obtain ⟨r, hzr, hReach⟩ := hu
    obtain ⟨a, haP, hra⟩ := hN r.val r.property
    have hrR := hRz r.val r.property hzr
    have haR := (hR a haP r.val r.property (bareExceptPair_symm hra)).mpr hrR
    have haA := hRA a haP haR
    obtain ⟨S, haS, hS, hSZ, hSNoZ⟩ := hProbe a haA
    have hzS : z ∉ S := by
      intro h
      have hrS := (hSZ h).2 r.val r.property hzr
      exact haS ((hS a haP r.val r.property (bareExceptPair_symm hra)).mpr hrS)
    let v : V := ⟨a, haP⟩
    have hEdge : K.Adj v r := bareExceptPair_symm hra
    have he := agreement_along_crossed_walks (K := K) (S := fun w : V => w.val ∈ R) (T := fun w : V => w.val ∈ S)
      (fun a b h => hR a.val a.property b.val b.property h)
      (fun a b h => hS a.val a.property b.val b.property h) (hEdge.reachable.trans hReach)
    change (a ∈ R ↔ a ∈ S) ↔ (u.val ∈ R ↔ u.val ∈ S) at he
    have huS : u.val ∈ S := by tauto
    exact ⟨S, huS, (hSNoZ hzS).1, (hSNoZ hzS).2⟩
  have hxAttach (h : attached X) : False := by
    obtain ⟨S, hxS, hSx, _⟩ := hForce X hxR h
    have hyz := hSx hxS
    obtain ⟨T, hyT, _, hTy⟩ := hForce Y hyR (hAttach Y hyz)
    have hxz := hTy hyT
    exact hxy.2 ⟨z, hxz.1.symm, hyz.1.symm⟩
  have hNotX : ¬ Bare G x z := fun b => hxAttach (hAttach X b)
  have hNotY : ¬ Bare G y z := by
    intro b
    obtain ⟨T, hyT, _, hTy⟩ := hForce Y hyR (hAttach Y b)
    exact hNotX (hTy hyT)
  obtain ⟨a, haP, hxa⟩ := hN x hxP
  have haR := (hR a haP x hxP (bareExceptPair_symm hxa)).mpr hxR
  obtain ⟨S, haS, hS, hSZ, hSNoZ⟩ := hProbe a (hRA a haP haR)
  have hxS : x ∉ S := by
    by_cases hzS : z ∈ S
    · exact (hSZ hzS).1.1
    · exact fun h => hNotY ((hSNoZ hzS).1 h)
  exact haS ((hS a haP x hxP (bareExceptPair_symm hxa)).mpr hxS)

#print axioms ten_a_reachable_supports_impossible
end Erdos151.Order67.RankTwelveCrossing
