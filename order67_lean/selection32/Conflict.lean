import order67_lean.selection32.Comparisons
import order67_lean.selection32.Single

/-! Label the marked crossings at their active ends. The labels realise a
triangle-free conflict graph. Each chord retains its prescribed bit. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33
open scoped Classical
noncomputable section

namespace Conflict

def tally (R : V → V → Prop) : Int :=
  total fun u => total fun v => keep (R u v) 1

structure Labels (R : V → V → Prop) where
  L : Set67
  left : V → V
  right : V → V
  tag : V → V → V
  valid : ∀ i, L i → R (left i) (right i)
  hit : ∀ u v, R u v → L (tag u v) ∧ left (tag u v) = u ∧ right (tag u v) = v
  unique : ∀ i, L i → tag (left i) (right i) = i
  account : ∀ p : V → Bool, (Link.size L p : Int) =
    tally (fun u v => R u v ∧ p (tag u v) = true)

def Cross (G : Host) (u v : V) := active G u ∧ outside G v ∧ (marked G).adj u v

variable {G : Host} {R : V → V → Prop}

def outer (d : Labels (Cross G)) : Host where
  adj i j := d.left i = d.left j ∧ G.adj (d.right i) (d.right j)
  symm := fun h => ⟨h.1.symm,G.symm h.2⟩
  loopless := fun _ h => G.loopless _ h.2

def graph (d : Labels (Cross G)) : Host where
  adj i j := (d.left i = d.left j ∧ G.adj (d.right i) (d.right j)) ∨
    (d.right i = d.right j ∧ G.adj (d.left i) (d.left j))
  symm := fun h => h.imp (fun e => ⟨e.1.symm,G.symm e.2⟩) (fun e => ⟨e.1.symm,G.symm e.2⟩)
  loopless := fun _ h => h.elim (fun e => G.loopless _ e.2) (fun e => G.loopless _ e.2)

def chord (d : Labels (Cross G)) (a b : Paint) (i j : V) :=
  if d.left i = d.left j then b (d.right i) (d.right j) else a (d.left i) (d.left j)

theorem triangleFree (k : K4Free G) (d : Labels (Cross G)) :
    WitnessCore.TriangleFreeOn (graph d) d.L := by
  intro i j l hi hj hl t
  have a := (d.valid i hi).2.2.1
  have b := (d.valid j hj).2.2.1
  have c := (d.valid l hl).2.2.1
  rcases t with ⟨⟨e,f⟩|⟨e,f⟩,⟨g,h⟩|⟨g,h⟩,⟨r,s⟩|⟨r,s⟩⟩
  · exact k _ _ _ _ a (e.symm ▸ b) (r ▸ c) ⟨f,h,s⟩
  · exact G.loopless _ ((e.trans g) ▸ s)
  · exact G.loopless _ ((r.trans e) ▸ h)
  · exact G.loopless _ ((g.trans r) ▸ f)
  · exact G.loopless _ ((g.trans r) ▸ f)
  · exact G.loopless _ ((r.trans e) ▸ h)
  · exact G.loopless _ ((e.trans g) ▸ s)
  · exact k _ _ _ _ (G.symm a) (G.symm (e.symm ▸ b)) (G.symm (r ▸ c)) ⟨f,h,s⟩

theorem Labels.card (d : Labels R) : (count d.L : Int) = tally R := by
  simpa [Link.size] using d.account (fun _ => true)

theorem tally_cross (G : Host) : tally (Cross G) = crossings G := by
  unfold tally crossings mass into
  apply total_congr
  intro u
  rw [← indicator, take_out]
  apply total_congr
  intro v
  by_cases hu : active G u
  · rw [show keep (active G u) _ = _ from if_pos hu]
    exact congrArg (fun p => keep p 1) (propext ⟨fun e => e.2, fun e => ⟨hu,e⟩⟩)
  · simp [keep,Cross,hu]

private def omitPair (R : V → V → Prop) (x y u v : V) : Prop :=
  R u v ∧ ¬ (u = x ∧ v = y)

private theorem singleton (x : V) (c : Int) : total (fun u => keep (u = x) c) = c := by
  rw [total_keep, count_singleton]
  simp

private theorem tally_omit (R : V → V → Prop) (x y : V) :
    tally R = tally (omitPair R x y) + keep (R x y) 1 := by
  have one : total (fun u => total fun v =>
      keep (u = x) (keep (v = y) (keep (R x y) 1))) = keep (R x y) 1 := by
    simp only [← take_out, singleton]
  unfold tally
  rw [← one, ← total_add]
  apply total_congr
  intro u
  rw [← total_add]
  apply total_congr
  intro v
  by_cases a : u = x <;> by_cases b : v = y <;> simp [keep, omitPair, a, b]

private theorem extend {x y : V} (h : R x y) (d : Labels (omitPair R x y))
    {z : V} (hz : ¬ d.L z) : Nonempty (Labels R) := by
  let L := fun i => i = z ∨ d.L i
  let f := fun u v => if u = x ∧ v = y then z else d.tag u v
  refine ⟨⟨L, fun i => if i = z then x else d.left i,
    fun i => if i = z then y else d.right i, f, ?_, ?_, ?_, ?_⟩⟩
  · rintro i (rfl | hi)
    · simpa using h
    · have ne : i ≠ z := fun e => hz (e ▸ hi)
      simpa [ne] using (d.valid i hi).1
  · intro u v hu
    by_cases t : u = x ∧ v = y
    · rcases t with ⟨rfl,rfl⟩
      simp [f,L]
    obtain ⟨ok,a,b⟩ := d.hit u v ⟨hu,t⟩
    have ne : d.tag u v ≠ z := fun e => hz (e ▸ ok)
    simp [f,L,t,ok,ne,a,b]
  · rintro i (rfl | hi)
    · simp [f]
    · have ne : i ≠ z := fun e => hz (e ▸ hi)
      simp [ne, f, (d.valid i hi).2, d.unique i hi]
  · intro p
    have split : (Link.size L p : Int) = Link.size d.L p + keep (p z = true) 1 := by
      unfold Link.size
      rw [← indicator, ← indicator, ← singleton z (keep (p z = true) 1), ← total_add]
      apply total_congr
      intro i
      by_cases e : i = z <;> simp [L,e,keep,hz]
    rw [split,d.account,tally_omit (fun u v => R u v ∧ p (f u v) = true) x y]
    have eq : omitPair (fun u v => R u v ∧ p (f u v) = true) x y =
        (fun u v => omitPair R x y u v ∧ p (d.tag u v) = true) := by
      funext u v
      by_cases t : u = x ∧ v = y
      · simp [omitPair,t]
      · simp [omitPair,t,f]
    rw [eq]
    simp [h,f]

/-- Erase a single pair and restore it at an unused label. The bookkeeping
works for every mask on these labels, including ones chosen only later. -/
theorem label (R : V → V → Prop) (small : tally R ≤ 7) : Nonempty (Labels R) := by
  suffices ∀ n : Nat, n ≤ 7 → ∀ S, tally S ≤ (n : Int) → Nonempty (Labels S) from
    this 7 (by decide) R small
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro n7 S hs
    by_cases nonempty : ∃ x y, S x y
    · obtain ⟨x,y,h⟩ := nonempty
      have eq := tally_omit S x y
      rw [show keep (S x y) 1 = 1 from if_pos h] at eq
      have pos : 0 ≤ tally (omitPair S x y) := by
        unfold tally
        apply Int.le_trans (Int.le_of_eq total_zero.symm)
        apply total_le
        intro u
        rw [indicator]
        exact Int.natCast_nonneg _
      obtain ⟨d⟩ := ih (n-1) (by omega) (by omega) (omitPair S x y) (by omega)
      have free : ∃ z, ¬ d.L z := by
        apply Classical.byContradiction
        intro all
        have le : count (fun _ : V => True) ≤ count d.L :=
          count_mono (fun z _ => Classical.byContradiction fun no => all ⟨z,no⟩)
        rw [count_all] at le
        have := d.card
        omega
      obtain ⟨z,hz⟩ := free
      exact extend h d hz
    · have no (x y) : ¬ S x y := fun e => nonempty ⟨x,y,e⟩
      refine ⟨⟨fun _ => False, id, id, fun u _ => u, fun _ h => h.elim,
        fun x y h => (no x y h).elim, fun _ h => h.elim, ?_⟩⟩
      intro p
      unfold Link.size
      rw [← indicator]
      simp [keep,tally,no]

theorem labels_cross (bound : crossings G ≤ 7) : Nonempty (Labels (Cross G)) :=
  label _ (by rw [tally_cross]; exact bound)

theorem card_cross (d : Labels (Cross G)) : (count d.L : Int) = crossings G :=
  d.card.trans (tally_cross G)

theorem chord_symm (d : Labels (Cross G)) {a b : Paint}
    (ha : ∀ u v, a u v = a v u) (hb : ∀ u v, b u v = b v u) :
    ∀ i j, chord d a b i j = chord d a b j i := by
  intro i j
  by_cases eq : d.left i = d.left j
  · simpa [chord,eq] using hb (d.right i) (d.right j)
  · simpa [chord,eq,Ne.symm eq] using ha (d.left i) (d.left j)

theorem bip_four (k : K4Free G) (d : Labels (Cross G)) (few : crossings G ≤ 4) :
    Link.Bip (graph d) d.L := by
  have eq := card_cross d
  have tf := triangleFree k d
  apply Classical.byContradiction
  intro nb
  obtain ⟨p,_,_,bad⟩ := Link.defect tf (by omega) nb
  have h1 := bad.two tf nb
  have h2 := bad.three tf nb
  have h3 := Link.partition d.L p
  omega

theorem single (k : K4Free G) (d : Labels (Cross G)) (bound : crossings G ≤ 7)
    {a b : Paint} (ha : ∀ u v, a u v = a v u) (hb : ∀ u v, b u v = b v u) :
    ∃ p : V → Bool, Link.size d.L p ≤ (count d.L + 1) / 2 ∧
      ∀ i j, d.L i → d.L j → (graph d).adj i j →
      ¬ (p i = chord d a b i j ∧ chord d a b i j = p j) :=
  single_extension (triangleFree k d) (by have := card_cross d; omega) _
    (chord_symm d ha hb)

end Conflict
end
end Erdos151.Order67.Selection32
