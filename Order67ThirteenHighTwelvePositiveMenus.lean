import Order67ThirteenHighTwelveMarkedRowsCheck
import Order67ThirteenHighTwelvePackedLookup
import Order67ThirteenHighTwelvePositivePacked

/-! Every admissible sorted three-mark list occurs in the numerical menu, including its three zero rows. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def rootCompatibleMask (r core u v : Nat) : Bool :=
  v.testBit u && !anyBelow (fun i => v.testBit i && decide ((packedMask core i &&& v) ≠ 0)) r

def PositiveRootRows (r core u : Nat) (rows : List Nat) : Prop :=
  rows.length = 13-r ∧ rows.Pairwise (· ≤ ·) ∧
  (∀ v ∈ rows, v < 2^r ∧ (v = 0 ∨ rootCompatibleMask r core u v = true)) ∧ rows.count 0 = 3

def positiveRowMenu (r core u : Nat) : List Nat :=
  (List.range (2^r)).filter (rootCompatibleMask r core u)

def positiveGroupReplay (r core u inside picks : Nat) : Bool :=
  positiveTraceRejected (packedCutRows r core inside) (7 <<< r) u (packedSteps 10 picks)

theorem positive_menu_covers {r core u : Nat} {found : Nat → Bool} {rows : List Nat}
    (hRows : PositiveRootRows r core u rows)
    (hCover : markedRowsCheck (positiveRowMenu r core u) found (13-r) 0 3 [] = true) :
    found (packMasks rows) = true := by
  obtain ⟨hL,hPair,hAll,hCount⟩ := hRows
  apply markedRowsCheck_covers (positiveRowMenu r core u) found rows 0 [] hPair (fun _ _ => Nat.zero_le _)
  · intro v hv hn
    obtain ⟨hB,hOK⟩ := hAll v hv
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hB,hOK.resolve_left hn⟩
  · rwa [hL,hCount]

set_option maxHeartbeats 1500000 in
theorem positive_group_covered {r core u : Nat} (blocks : List (List (Nat × Nat)))
    (hCover : markedRowsCheck (positiveRowMenu r core u) (packedFound blocks) (13-r) 0 3 [] = true)
    (hChecked : ∀ block ∈ blocks, block.all (fun t => positiveGroupReplay r core u t.1 t.2) = true)
    {rows : List Nat} (hr : PositiveRootRows r core u rows) :
    ∃ trace, positiveTraceRejected (packedCutRows r core (packMasks rows)) (7 <<< r) u trace = true := by
  have hF : packedFound blocks (packMasks rows) = true := positive_menu_covers (found := packedFound blocks) hr hCover
  obtain ⟨p,hp⟩ := packedFound_sound (blocks := blocks) (s := packMasks rows) hF
  obtain ⟨block,hb,hp⟩ := List.mem_flatten.mp hp
  have hc := List.all_eq_true.mp (hChecked block hb) (packMasks rows,p) hp
  exact ⟨packedSteps 10 p,hc⟩

#print axioms positive_menu_covers
#print axioms positive_group_covered
end Erdos151.Order67.RankTwelveSupport
