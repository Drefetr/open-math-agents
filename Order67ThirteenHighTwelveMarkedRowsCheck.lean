import Order67ThirteenHighTwelveCutEnumeration

/-! Exhaust sorted rows with a prescribed number of initial zero masks, retaining the actual row list. -/
namespace Erdos151.Order67.RankTwelveSupport

def markedRowsCheck (menu : List Nat) (found : Nat → Bool) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, zeros, rev => if zeros = 0 then found (packMasks rev.reverse) else true
  | n+1, first, zeros, rev =>
    if zeros > 0 then markedRowsCheck menu found n 0 (zeros-1) (0::rev)
    else menu.all (fun v => if first ≤ v ∧ v ≠ 0 then markedRowsCheck menu found n v 0 (v::rev) else true)

theorem markedRowsCheck_covers (menu : List Nat) (found : Nat → Bool) (rows : List Nat)
    (first : Nat) (rev : List Nat) (hOrder : rows.Pairwise (· ≤ ·))
    (hFirst : ∀ v ∈ rows, first ≤ v) (hMenu : ∀ v ∈ rows, v ≠ 0 → v ∈ menu)
    (hCheck : markedRowsCheck menu found rows.length first (rows.count 0) rev = true) :
    found (packMasks (rev.reverse++rows)) = true := by
  induction rows generalizing first rev with
  | nil => simpa [markedRowsCheck] using hCheck
  | cons z zs ih =>
    obtain ⟨hNext,hTail⟩ := List.pairwise_cons.mp hOrder
    have hTailMenu : ∀ t ∈ zs, t ≠ 0 → t ∈ menu := fun t ht => hMenu t (by simp [ht])
    have hEq : (z::rev).reverse++zs = rev.reverse++z::zs := by simp
    rw [← hEq]
    apply ih z (z::rev) hTail hNext hTailMenu
    by_cases hz : z = 0
    · subst z
      simpa [List.count_cons,markedRowsCheck] using hCheck
    · have hNot : 0 ∉ zs := fun h0 => hz (Nat.eq_zero_of_le_zero (hNext _ h0))
      have hNone : zs.count 0 = 0 := List.count_eq_zero.mpr hNot
      have hAll : menu.all (fun v => if first ≤ v ∧ v ≠ 0 then
          markedRowsCheck menu found zs.length v 0 (v::rev) else true) = true := by
        simpa [List.count_cons,hz,hNone,markedRowsCheck] using hCheck
      have hv := List.all_eq_true.mp hAll z (hMenu z (by simp) hz)
      simpa [hFirst z (by simp),hz,hNone] using hv

#print axioms markedRowsCheck_covers
end Erdos151.Order67.RankTwelveSupport
