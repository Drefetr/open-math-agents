import SpectrumCuts
import SpectrumFixed

/-! Interpolation uses strictly positive integer copies at interior points.
    The denominator is free. No assumption on the spacing of feasible counts
    and no division or rounding in the checker is needed. -/
namespace Erdos151.Cap21.Limit.Spectrum
open Erdos151.PriceCheck.Paired.Live
open LiveCell Maximum

variable {b : Layers.Branch} {f : Fork.Support} {h a : ℕ} {D E T W : ℤ}

/-- Keep total crossing mass T before imposing the divisibility test. -/
def Batch (b : Layers.Branch) (f : Fork.Support) (h a : ℕ) (D T : ℤ) : Prop :=
  ∃ L U, firstUnit D L (First.root f) ∧ (∀ sharp, jointEight b f h a 177 D L U sharp) ∧
    bareMass L U = T

theorem Batch.add (p : Batch b f h a D T) (q : Batch b f h a E W) :
    Batch b f h a (D+E) (T+W) := by
  obtain ⟨L,U,left,pl,rfl⟩ := p
  obtain ⟨R,V,right,pr,rfl⟩ := q
  have first := first_append left right
  exact ⟨_,_,first,fun sharp => eight_join (pl sharp) (pr sharp) first,crossing_sum L R U V⟩

section
variable {P : ℤ → ℤ → Prop}
    (add : ∀ {d t e w}, P d t → P e w → P (d+e) (t+w))

include add in
theorem copies (p : P D T) (m : ℕ) : P ((m+1 : ℤ)*D) ((m+1 : ℤ)*T) := by
  induction m with
  | zero => simpa using p
  | succ m ih =>
    rw [Nat.cast_succ,add_mul _ 1 D,add_mul _ 1 T,one_mul,one_mul]
    exact add ih p

include add in
theorem scale (p : P D T) (k : ℤ) (hk : 0 < k) : P (k*D) (k*T) := by
  rw [show k = ((k-1).toNat:ℤ)+1 by omega]
  exact copies add p _
end

theorem Batch.copies (p : Batch b f h a D T) (m : ℕ) :
    Batch b f h a ((m+1 : ℤ)*D) ((m+1 : ℤ)*T) :=
  Spectrum.copies Batch.add p m

theorem Batch.scale (p : Batch b f h a D T) (k : ℤ) (hk : 0 < k) :
    Batch b f h a (k*D) (k*T) :=
  Spectrum.scale Batch.add p k hk

theorem batch_iff (X : ℕ) :
    Fixed b f h a X ↔ ∃ d : ℤ, 0 < d ∧ Batch b f h a d (d*X) := by
  constructor
  · rintro ⟨d,L,U,unit,all⟩
    exact ⟨d,(all false).1.live.1.1.1.2.1.1,L,U,unit,fun s => (all s).1,(all false).2⟩
  · rintro ⟨d,_,L,U,unit,all,cross⟩
    exact ⟨d,L,U,unit,fun s => ⟨all s,cross⟩⟩

/-- Any condition on denominator and total mass that is closed under
    addition admits integer interpolation with a common denominator.
    The condition may include further linear equalities. -/
theorem interpolate (P : ℤ → ℤ → Prop)
    (add : ∀ {d t e w}, P d t → P e w → P (d+e) (t+w))
    {d e : ℤ} {lo hi : ℕ} (pd : 0 < d) (pe : 0 < e)
    (u : P d (d*lo)) (v : P e (e*hi)) :
    ∃ N : ℤ, 0 < N ∧ ∀ X : ℕ, lo ≤ X → X ≤ hi → P N (N*X) := by
  by_cases sep : lo < hi
  · have pos : 0 < (hi:ℤ)-lo := by omega
    refine ⟨e*((hi:ℤ)-lo)*d,mul_pos (mul_pos pe pos) pd,?_⟩
    intro X low high
    rcases low.eq_or_lt with rfl | l
    · rw [mul_assoc _ d]
      exact scale add u _ (mul_pos pe pos)
    rcases high.eq_or_lt with rfl | r
    · rw [show e*((X:ℤ)-lo)*d = d*((X:ℤ)-lo)*e by ring,mul_assoc _ e]
      exact scale add v _ (mul_pos pd pos)
    have a₀ : 0 < e*((hi:ℤ)-X) := mul_pos pe (by omega)
    have a₁ : 0 < d*((X:ℤ)-lo) := mul_pos pd (by omega)
    have combined := add (scale add u _ a₀) (scale add v _ a₁)
    rw [show e*((hi:ℤ)-X)*d + d*((X:ℤ)-lo)*e = e*((hi:ℤ)-lo)*d by ring,
        show e*((hi:ℤ)-X)*(d*lo) + d*((X:ℤ)-lo)*(e*hi) =
          e*((hi:ℤ)-lo)*d*X by ring] at combined
    exact combined
  · refine ⟨d,pd,?_⟩
    intro X low high
    rw [show X = lo by omega]
    exact u

/-- The two endpoints share their integer survivor counts and first host.
    They may have different denominators, hosts, tags and live assignments. -/
theorem common {lo hi : ℕ} (left : Fixed b f h a lo) (right : Fixed b f h a hi) :
    ∃ N : ℤ, 0 < N ∧ ∀ X : ℕ, lo ≤ X → X ≤ hi → Batch b f h a N (N*X) := by
  obtain ⟨d,pd,u⟩ := (batch_iff lo).mp left
  obtain ⟨e,pe,v⟩ := (batch_iff hi).mp right
  exact interpolate (Batch b f h a) Batch.add pd pe u v

theorem between {lo hi X : ℕ} (left : Fixed b f h a lo) (right : Fixed b f h a hi)
    (low : lo ≤ X) (high : X ≤ hi) : Fixed b f h a X := by
  obtain ⟨N,pos,all⟩ := common left right
  exact (batch_iff X).mpr ⟨N,pos,all X low high⟩

#print axioms Batch.add
#print axioms Batch.scale
#print axioms interpolate
#print axioms common
#print axioms between
end Erdos151.Cap21.Limit.Spectrum
