import order67_lean.master.CensusEntries

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

theorem list_map_bijective_perm {m : Nat} (f g : Fin m → Fin m)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    ((List.finRange m).map f).Perm (List.finRange m) := by
  have hnd : ((List.finRange m).map f).Nodup :=
    List.Pairwise.map f (fun i j ne e => by
      have := congrArg g e
      simp only [hfg] at this
      exact ne this) (List.nodup_finRange m)
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
  intro x
  constructor
  · intro hx
    exact List.mem_finRange x
  · intro hx
    exact List.mem_map.mpr ⟨g x, List.mem_finRange _, hgf x⟩

theorem count_comp {m : Nat} {P : Fin m → Prop} (f g : Fin m → Fin m)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    count (fun i : Fin m => P (f i)) = count P := by
  have hperm := list_map_bijective_perm f g hfg hgf
  have hfilt := hperm.filter (fun x => decide (P x))
  have hmap : List.filter (fun x => decide (P x)) ((List.finRange m).map f) =
      List.map f (List.filter (fun i => decide (P (f i))) (List.finRange m)) := by
    rw [List.filter_map]
    rfl
  rw [hmap] at hfilt
  have hlen := hfilt.length_eq
  rw [List.length_map] at hlen
  simpa [count] using hlen

theorem count_comp' {m : Nat} {P : Fin m → Prop} (f g : Fin m → Fin m)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    count (fun i : Fin m => P (g i)) = count P := by
  exact count_comp g f hgf hfg

structure Bijection (m : Nat) where
  f : Fin m → Fin m
  g : Fin m → Fin m
  left : ∀ i, g (f i) = i
  right : ∀ i, f (g i) = i

def relabel {m : Nat} (e : Bijection m) (X : Graph (Fin m)) : Graph (Fin m) where
  adj i j := X.adj (e.f i) (e.f j)
  symm := by intro i j h; exact X.symm h
  loopless := by intro i h; exact X.loopless (e.f i) h

theorem relabel_k4free {m : Nat} {X : Graph (Fin m)} (e : Bijection m)
    (hk : K4Free X) : K4Free (relabel e X) := by
  intro v a b c hva hvb hvc t
  exact hk (e.f v) (e.f a) (e.f b) (e.f c) hva hvb hvc t

theorem relabel_saturated {m : Nat} {X : Graph (Fin m)} (e : Bijection m)
    (hs : Saturated X) : Saturated (relabel e X) := by
  refine ⟨relabel_k4free e hs.1, ?_⟩
  intro Y hkY subZY
  let P : Graph (Fin m) :=
    { adj := fun a b => Y.adj (e.g a) (e.g b)
      symm := by intro a b h; exact Y.symm h
      loopless := by intro a h; exact Y.loopless (e.g a) h }
  have hkP : K4Free P := by
    intro v a b c hva hvb hvc t
    exact hkY (e.g v) (e.g a) (e.g b) (e.g c) hva hvb hvc t
  have subXP : Sub X P := by
    intro a b hX
    have hZ : (relabel e X).adj (e.g a) (e.g b) := by
      change X.adj (e.f (e.g a)) (e.f (e.g b))
      rw [e.right a, e.right b]
      exact hX
    exact subZY hZ
  have subPX := hs.2 P hkP subXP
  intro i j hY
  have hP : X.adj (e.f i) (e.f j) := subPX (by
    change Y.adj (e.g (e.f i)) (e.g (e.f j))
    rw [e.left i, e.left j]
    exact hY)
  change X.adj (e.f i) (e.f j)
  exact hP

theorem relabel_ordinary {m : Nat} {X : Graph (Fin m)} (e : Bijection m)
    (hc : OrdinaryCap X) : OrdinaryCap (relabel e X) := by
  intro S tf
  have hcount := count_comp' (P := S) e.f e.g e.left e.right
  have hcap : count (fun v => S (e.g v)) ≤ 7 := hc _ (by
    intro v a b hv ha hb tri
    exact tf (e.g v) (e.g a) (e.g b) hv ha hb ⟨
      by change X.adj (e.f (e.g v)) (e.f (e.g a)); rw [e.right v, e.right a]; exact tri.1,
      by change X.adj (e.f (e.g a)) (e.f (e.g b)); rw [e.right a, e.right b]; exact tri.2.1,
      by change X.adj (e.f (e.g b)) (e.f (e.g v)); rw [e.right b, e.right v]; exact tri.2.2⟩)
  rw [← hcount]
  exact hcap

theorem relabel_label {m : Nat} {X : Graph (Fin m)} (e : Bijection m)
    {r : Rows} (hl : Nonempty (Label (relabel e X) r)) :
    Nonempty (Label X r) := by
  obtain ⟨L⟩ := hl
  -- L.f maps row positions to vertices of relabel e X; compose with e.f
  have hf_inj : ∀ i j, e.f i = e.f j → i = j := by
    intro i j h
    have := congrArg e.g h
    simpa [e.left] using this
  refine ⟨⟨fun i => e.f (L.f i), ?_, ?_, ?_⟩⟩
  · intro i j h
    exact L.inj i j (hf_inj _ _ h)
  · intro j
    obtain ⟨k, hk⟩ := L.onto (e.g j)
    refine ⟨k, ?_⟩
    change e.f (L.f k) = j
    rw [hk, e.right j]
  · intro i j h
    apply L.adj i j
    exact h

theorem relabel_degree {m : Nat} (e : Bijection m) (X : Graph (Fin m)) (u : Fin m) :
    count ((relabel e X).adj u) = count (X.adj (e.f u)) := by
  change count (fun w : Fin m => X.adj (e.f u) (e.f w)) = count (X.adj (e.f u))
  exact count_comp e.f e.g e.left e.right

end Erdos151.Order67.Master.Region14
