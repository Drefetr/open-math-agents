import HostData
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.Pi

/-!
Amplification for a proper map to five labels. Only the source graph
has a clique restriction. Each stage keeps the full bipartite power
and attaches an induced copy along every combinatorial line.
-/

namespace Price58.R6
open Finset Combinatorics

namespace Partite70

variable {U : Type}

/-- Data for one oriented pair of distinct labels. -/
private structure Stage (U : Type) where
  G : Graph U
  f : U → Fin 5
  a : Fin 5
  b : Fin 5
  ne : a ≠ b
  proper : ∀ x y, G.adj x y → f x ≠ f y

namespace Stage
variable (P : Stage U) {ι : Type}

private abbrev shared (t : Fin 5) := t = P.a ∨ t = P.b

private abbrev Letter :=
  {e : U × U // P.G.adj e.1 e.2 ∧ P.f e.1 = P.a ∧ P.f e.2 = P.b}

/-- Two full word spaces, and one private copy of each remaining vertex per line. -/
private abbrev Vertex (ι : Type) :=
  {w : Fin 5 × (ι → U) // P.shared w.1 ∧ ∀ i, P.f (w.2 i) = w.1} ⊕
  (Line P.Letter ι × {x : U // ¬ P.shared (P.f x)})

private def label : P.Vertex ι → Fin 5
  | .inl w => w.val.1
  | .inr p => P.f p.2.val

private def readAt (i : ι) : P.Vertex ι → U
  | .inl w => w.val.2 i
  | .inr p => p.2.val

private def tag : P.Vertex ι → Option (Line P.Letter ι)
  | .inl _ => none
  | .inr p => some p.1

private def endpoint (t : Fin 5) (e : P.Letter) : U :=
  if t = P.a then e.val.1 else e.val.2

private theorem endpoint_label {t : Fin 5} (ht : P.shared t) (e : P.Letter) :
    P.f (P.endpoint t e) = t := by
  rcases ht with h|h
  · simp [endpoint,h,e.property.2.1]
  · simp [endpoint,h,P.ne.symm,e.property.2.2]

private def word (l : Line P.Letter ι) (x : U) (i : ι) : U :=
  ((l.idxFun i).map (P.endpoint (P.f x))).getD x

private theorem word_label (l : Line P.Letter ι) (x : U) (hx : P.shared (P.f x)) (i : ι) :
    P.f (P.word l x i) = P.f x := by
  unfold word
  cases l.idxFun i with
  | none => rfl
  | some e => exact P.endpoint_label hx e

private def copy (l : Line P.Letter ι) (x : U) : P.Vertex ι :=
  if h : P.shared (P.f x) then
    .inl ⟨(P.f x, P.word l x),h,P.word_label l x h⟩
  else .inr (l,⟨x,h⟩)

private theorem label_copy (l : Line P.Letter ι) (x : U) : P.label (P.copy l x) = P.f x := by
  unfold copy
  split <;> rfl

private theorem read_copy (l : Line P.Letter ι) (x : U) (hx : P.shared (P.f x)) (i : ι) :
    P.readAt i (P.copy l x) = P.word l x i := by
  rw [copy, dif_pos hx]
  rfl

/-- The same variable coordinate recovers *all* vertices of this copy. -/
private theorem recover (l : Line P.Letter ι) (i : ι) (hi : l.idxFun i = none) (x : U) :
    P.readAt i (P.copy l x) = x := by
  by_cases hx : P.shared (P.f x)
  · rw [P.read_copy l x hx, word, hi]
    rfl
  · rw [copy, dif_neg hx]
    rfl

private theorem injective (l : Line P.Letter ι) : Function.Injective (P.copy l) := by
  obtain ⟨i,hi⟩ := l.proper
  exact Function.LeftInverse.injective (P.recover l i hi)

private theorem private_tag (l : Line P.Letter ι) (x : U) (h : ¬ P.shared (P.f x)) :
    P.tag (P.copy l x) = some l := by
  rw [copy, dif_neg h]
  rfl

private theorem word_adj (l : Line P.Letter ι) {x y : U}
    (hx : P.shared (P.f x)) (hy : P.shared (P.f y)) (e : P.G.adj x y) (i : ι) :
    P.G.adj (P.word l x i) (P.word l y i) := by
  have ne := P.proper x y e
  unfold word
  cases l.idxFun i with
  | none => exact e
  | some d =>
    rcases hx with h|h <;> rcases hy with k|k
    · exact False.elim (ne (h.trans k.symm))
    · simpa [endpoint,h,k,P.ne.symm] using d.property.1
    · simpa [endpoint,h,k,P.ne.symm] using P.G.symm d.property.1
    · exact False.elim (ne (h.trans k.symm))

/-- The explicit label inequality also rules out loops. On the two
shared fibres only the coordinatewise test is used. -/
private def power (ι : Type) : Graph (P.Vertex ι) where
  adj s t := P.label s ≠ P.label t ∧
    (if P.shared (P.label s) ∧ P.shared (P.label t) then
       ∀ i, P.G.adj (P.readAt i s) (P.readAt i t)
     else
       ∃ (l : Line P.Letter ι) (x y : U), P.copy l x = s ∧ P.copy l y = t ∧ P.G.adj x y)
  symm := by
    intro s t e
    refine ⟨e.1.symm,?_⟩
    have edge := e.2
    split <;> rename_i h
    · rw [if_pos h.symm] at edge
      exact fun i => P.G.symm (edge i)
    · rw [if_neg (fun k => h k.symm)] at edge
      obtain ⟨l,x,y,hx,hy,a⟩ := edge
      exact ⟨l,y,x,hy,hx,P.G.symm a⟩
  loop := fun _ e => e.1 rfl

private theorem proper_power {s t : P.Vertex ι} (e : (P.power ι).adj s t) :
    P.label s ≠ P.label t := e.1

private theorem off_power {s t : P.Vertex ι} (h : ¬ (P.shared (P.label s) ∧ P.shared (P.label t)))
    (e : (P.power ι).adj s t) :
    ∃ (l : Line P.Letter ι) (x y : U), P.copy l x = s ∧ P.copy l y = t ∧ P.G.adj x y := by
  have edge := e.2
  rw [if_neg h] at edge
  exact edge

private theorem unique_line {l m : Line P.Letter ι} {x y : U}
    (h : ¬ P.shared (P.f x)) (eq : P.copy m y = P.copy l x) : m = l := by
  have e := congrArg P.label eq
  rw [P.label_copy,P.label_copy] at e
  have k := congrArg P.tag eq
  rw [P.private_tag l x h,P.private_tag m y (e.symm ▸ h)] at k
  exact Option.some.inj k

private theorem induced (l : Line P.Letter ι) (x y : U) :
    (P.power ι).adj (P.copy l x) (P.copy l y) ↔ P.G.adj x y := by
  constructor
  · intro e
    by_cases h : P.shared (P.f x) ∧ P.shared (P.f y)
    · have edge := e.2
      rw [P.label_copy,P.label_copy,if_pos h] at edge
      obtain ⟨i,hi⟩ := l.proper
      simpa only [P.recover l i hi] using edge i
    · obtain ⟨m,u,v,hu,hv,uv⟩ := P.off_power (by rw [P.label_copy,P.label_copy]; exact h) e
      have eq : m = l := by
        by_cases hx : P.shared (P.f x)
        · exact P.unique_line (fun hy => h ⟨hx,hy⟩) hv
        · exact P.unique_line hx hu
      subst m
      rwa [← P.injective l hu,← P.injective l hv]
  · intro e
    refine ⟨by rw [P.label_copy,P.label_copy]; exact P.proper _ _ e,?_⟩
    rw [P.label_copy,P.label_copy]
    split
    · rename_i h
      intro i
      rw [P.read_copy l x h.1,P.read_copy l y h.2]
      exact P.word_adj l h.1 h.2 e i
    · exact ⟨l,x,y,rfl,rfl,e⟩

/-- An edge incident to a private vertex can only come from its own line. -/
private theorem neighbor {l : Line P.Letter ι} {x : U} {t : P.Vertex ι}
    (h : ¬ P.shared (P.f x)) (e : (P.power ι).adj (P.copy l x) t) :
    ∃ y, P.copy l y = t := by
  obtain ⟨m,u,v,hu,hv,_⟩ := P.off_power (fun k => h (by
    simpa only [P.label_copy] using k.1)) e
  rw [P.unique_line h hu] at hv
  exact ⟨v,hv⟩

private theorem four [Fintype U] [Fintype (P.Vertex ι)] (h4 : Walk.FourFreeOn P.G univ) :
    Walk.FourFreeOn (P.power ι) univ := by
  let H := P.power ι
  have private_case (s t u v : P.Vertex ι) (hs : ¬ P.shared (P.label s))
      (st : H.adj s t) (su : H.adj s u) (sv : H.adj s v)
      (tu : H.adj t u) (tv : H.adj t v) (uv : H.adj u v) : False := by
    obtain ⟨l,x,y,rfl,rfl,xy⟩ := P.off_power (fun k => hs k.1) st
    rw [P.label_copy] at hs
    obtain ⟨z,rfl⟩ := P.neighbor hs su
    obtain ⟨w,rfl⟩ := P.neighbor hs sv
    exact h4 x (mem_univ _) y (mem_univ _) z (mem_univ _) w (mem_univ _) xy
      ((P.induced l _ _).mp su) ((P.induced l _ _).mp sv)
      ((P.induced l _ _).mp tu) ((P.induced l _ _).mp tv) ((P.induced l _ _).mp uv)
  intro x _ y _ z _ w _ xy xz xw yz yw zw
  by_cases hx : P.shared (P.label x)
  · by_cases hy : P.shared (P.label y)
    · by_cases hz : P.shared (P.label z)
      · have a := P.proper_power xy
        have b := P.proper_power xz
        have c := P.proper_power yz
        rcases hx with h|h <;> rcases hy with k|k <;> rcases hz with j|j <;>
          first | exact a (h.trans k.symm) | exact b (h.trans j.symm) | exact c (k.trans j.symm)
      · exact private_case z x y w hz (H.symm xz) (H.symm yz) zw xy xw yw
    · exact private_case y x z w hy (H.symm xy) yz yw xz xw zw
  · exact private_case x y z w hx xy xz xw yz yw zw

private def endpointWord {t : Fin 5} (ht : P.shared t) (w : ι → P.Letter) : P.Vertex ι :=
  .inl ⟨(t,fun i => P.endpoint t (w i)),ht,fun i => P.endpoint_label ht (w i)⟩

/-- Every input to the word colouring is an actual edge of the power,
including words which do not use any particular prescribed line. -/
private def wordEdge (w : ι → P.Letter) :
    {p : P.Vertex ι × P.Vertex ι // (P.power ι).adj p.1 p.2} := by
  have ha : P.shared P.a := Or.inl rfl
  have hb : P.shared P.b := Or.inr rfl
  refine ⟨(P.endpointWord ha w,P.endpointWord hb w),P.ne,?_⟩
  split
  · intro i
    change P.G.adj (P.endpoint P.a (w i)) (P.endpoint P.b (w i))
    simpa [endpoint,P.ne.symm] using (w i).property.1
  · rename_i h
    exact False.elim (h ⟨ha,hb⟩)

private theorem endpointWord_copy (l : Line P.Letter ι) (e : P.Letter) {t : Fin 5}
    (ht : P.shared t) : P.endpointWord ht (l e) = P.copy l (P.endpoint t e) := by
  have h := P.endpoint_label ht e
  rw [copy,dif_pos (show P.shared (P.f (P.endpoint t e)) from h.symm ▸ ht)]
  apply congrArg Sum.inl
  apply Subtype.ext
  apply Prod.ext
  · exact h.symm
  · funext i
    change P.endpoint t (l e i) = P.word l (P.endpoint t e) i
    cases hi : l.idxFun i <;> simp [word,hi,h]

private theorem mono
    (hj : ∀ C : (ι → P.Letter) → Bool, ∃ l : Line P.Letter ι, l.IsMono C)
    (c : P.Vertex ι → P.Vertex ι → Bool) (sym : ∀ s t, c s t = c t s) :
    ∃ (l : Line P.Letter ι) (k : Bool), ∀ x y, P.G.adj x y →
      SamePair (P.f x) (P.f y) P.a P.b → c (P.copy l x) (P.copy l y) = k := by
  have ha : P.shared P.a := Or.inl rfl
  have hb : P.shared P.b := Or.inr rfl
  obtain ⟨l,k,h⟩ := hj (fun w => c (P.wordEdge w).val.1 (P.wordEdge w).val.2)
  have oriented (x y : U) (xy : P.G.adj x y) (hx : P.f x = P.a) (hy : P.f y = P.b) :
      c (P.copy l x) (P.copy l y) = k := by
    let d : P.Letter := ⟨(x,y),xy,hx,hy⟩
    have eq : c (P.endpointWord ha (l d)) (P.endpointWord hb (l d)) = k := h d
    rw [P.endpointWord_copy,P.endpointWord_copy] at eq
    simpa [endpoint, P.ne.symm, d] using eq
  refine ⟨l,k,?_⟩
  rintro x y xy (⟨hx,hy⟩ | ⟨hx,hy⟩)
  · exact oriented x y xy hx hy
  · exact (sym _ _).trans (oriented y x (P.G.symm xy) hy hx)

end Stage
end Partite70

open Partite70

/-- One step, including the edgeless case. Colours are constrained on both
orientations of the chosen pair. The graph precedes the colouring. -/
theorem amplify_pair {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) (f : U → Fin 5)
    (h4 : Walk.FourFreeOn G univ) (hf : ∀ x y, G.adj x y → f x ≠ f y)
    (a b : Fin 5) (hab : a ≠ b) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V) (g : V → Fin 5),
      Walk.FourFreeOn H univ ∧ (∀ s t, H.adj s t → g s ≠ g t) ∧
      ∀ c : V → V → Bool, (∀ s t, c s t = c t s) →
        ∃ e : U → V, Function.Injective e ∧ (∀ x, g (e x) = f x) ∧
          (∀ x y, H.adj (e x) (e y) ↔ G.adj x y) ∧
          ∃ k : Bool, ∀ x y, G.adj x y → SamePair (f x) (f y) a b → c (e x) (e y) = k := by
  classical
  let P : Stage U := ⟨G,f,a,b,hab,hf⟩
  by_cases nonempty : Nonempty P.Letter
  · obtain ⟨ι,fin,hj⟩ := Line.exists_mono_in_high_dimension P.Letter Bool
    let : Fintype (Line P.Letter ι) :=
      Fintype.ofInjective Line.idxFun (fun _ _ h => Line.ext h)
    refine ⟨P.Vertex ι,inferInstance,inferInstance,P.power ι,P.label,P.four h4,
      fun _ _ e => P.proper_power e,?_⟩
    intro c sym
    obtain ⟨l,k,h⟩ := P.mono hj c sym
    exact ⟨P.copy l,P.injective l,P.label_copy l,P.induced l,k,h⟩
  · refine ⟨U,inferInstance,inferInstance,G,f,h4,hf,?_⟩
    intro c _
    refine ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => Iff.rfl,false,?_⟩
    rintro x y xy (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact False.elim (nonempty ⟨⟨(x,y),xy,hx,hy⟩⟩)
    · exact False.elim (nonempty ⟨⟨(y,x),G.symm xy,hy,hx⟩⟩)

/-- Iterate in an arbitrary order. Pull back the *same* colouring through
the last copy before choosing the copy for the remaining pairs. -/
private theorem amplify_set {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) (f : U → Fin 5)
    (h4 : Walk.FourFreeOn G univ) (hf : ∀ x y, G.adj x y → f x ≠ f y)
    (s : Finset (Fin 5 × Fin 5)) (lt : ∀ p ∈ s, p.1 < p.2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V) (g : V → Fin 5),
      Walk.FourFreeOn H univ ∧ (∀ x y, H.adj x y → g x ≠ g y) ∧
      ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
        ∃ e : U → V, Function.Injective e ∧ (∀ x, g (e x) = f x) ∧
          (∀ x y, H.adj (e x) (e y) ↔ G.adj x y) ∧
          ∀ p ∈ s, ∃ k : Bool, ∀ x y, G.adj x y → SamePair (f x) (f y) p.1 p.2 →
            c (e x) (e y) = k := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨U,inferInstance,inferInstance,G,f,h4,hf,fun _ _ =>
      ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => Iff.rfl,by simp⟩⟩
  | @insert p s _ ih =>
    obtain ⟨V,finV,decV,H,g,k4,hg,old⟩ := ih (fun q h => lt q (mem_insert_of_mem h))
    obtain ⟨W,finW,decW,K,j,free,hj,last⟩ :=
      amplify_pair H g k4 hg p.1 p.2 (lt p (mem_insert_self ..)).ne
    refine ⟨W,finW,decW,K,j,free,hj,?_⟩
    intro c sym
    obtain ⟨u,injU,labU,indU,k,hu⟩ := last c sym
    obtain ⟨v,injV,labV,indV,hv⟩ := old (fun x y => c (u x) (u y)) (fun x y => sym _ _)
    refine ⟨u ∘ v,injU.comp injV,fun x => (labU _).trans (labV x),
      fun x y => (indU _ _).trans (indV x y),?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · refine ⟨k,?_⟩
      intro x y xy pair
      exact hu (v x) (v y) ((indV x y).mpr xy) (by rw [labV,labV]; exact pair)
    · exact hv q h

/-- All ten unordered pairs. The palette is total and symmetric, also
when one or more label pairs carry no edges. -/
theorem amplify {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) (f : U → Fin 5)
    (h4 : Walk.FourFreeOn G univ) (hf : ∀ x y, G.adj x y → f x ≠ f y) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V) (g : V → Fin 5),
      Walk.FourFreeOn H univ ∧ (∀ x y, H.adj x y → g x ≠ g y) ∧
      ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
        ∃ e : U → V, Function.Injective e ∧ (∀ x, g (e x) = f x) ∧
          (∀ x y, H.adj (e x) (e y) ↔ G.adj x y) ∧
          ∃ d : Fin 5 → Fin 5 → Bool, (∀ a b, d a b = d b a) ∧
            ∀ x y, G.adj x y → c (e x) (e y) = d (f x) (f y) := by
  classical
  let pairs := univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)
  obtain ⟨V,fin,dec,H,g,free,hg,h⟩ :=
    amplify_set G f h4 hf pairs (fun _ hp => (mem_filter.mp hp).2)
  refine ⟨V,fin,dec,H,g,free,hg,?_⟩
  intro c sym
  obtain ⟨e,inj,lab,ind,mono⟩ := h c sym
  have palette (a b : Fin 5) : ∃ k : Bool, a < b →
      ∀ x y, G.adj x y → SamePair (f x) (f y) a b → c (e x) (e y) = k := by
    by_cases lt : a < b
    · obtain ⟨k,hk⟩ := mono (a,b) (mem_filter.mpr ⟨mem_univ _,lt⟩)
      exact ⟨k,fun _ => hk⟩
    · exact ⟨false,fun hab => False.elim (lt hab)⟩
  choose d hd using palette
  refine ⟨e,inj,lab,ind,fun a b => d (min a b) (max a b),?_,?_⟩
  · intro a b
    dsimp only
    rw [min_comm, max_comm]
  · intro x y xy
    dsimp only
    rcases lt_or_gt_of_ne (hf _ _ xy) with lt|gt
    · rw [min_eq_left lt.le,max_eq_right lt.le]
      exact hd _ _ lt x y xy (Or.inl ⟨rfl,rfl⟩)
    · rw [min_eq_right gt.le,max_eq_left gt.le]
      exact hd _ _ gt x y xy (Or.inr ⟨rfl,rfl⟩)

end Price58.R6
