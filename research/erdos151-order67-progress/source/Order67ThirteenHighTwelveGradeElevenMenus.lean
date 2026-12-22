import Order67ThirteenHighTwelvePositiveMenus
import Order67ThirteenHighTwelveGradeElevenTrace

/-! Exact sorted row coverage for the one- and two-mark grade-eleven replay. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def MarkedRootRows (q r core u : Nat) (rows : List Nat) : Prop :=
  rows.length = 13-r ∧ rows.Pairwise (· ≤ ·) ∧
  (∀ v ∈ rows, v < 2^r ∧ (v = 0 ∨ rootCompatibleMask r core u v = true)) ∧ rows.count 0 = q

def elevenGroupReplay (q r core u inside picks : Nat) : Bool :=
  gradeElevenTraceRejected (packedCutRows r core inside) ((2^q-1) <<< r) u (packedSteps 16 picks)

theorem eleven_menu_covers {q r core u : Nat} {found : Nat → Bool} {rows : List Nat}
    (hRows : MarkedRootRows q r core u rows)
    (hCover : markedRowsCheck (positiveRowMenu r core u) found (13-r) 0 q [] = true) :
    found (packMasks rows) = true := by
  obtain ⟨hL,hPair,hAll,hCount⟩ := hRows
  apply markedRowsCheck_covers (positiveRowMenu r core u) found rows 0 [] hPair (fun _ _ => Nat.zero_le _)
  · intro v hv hn
    obtain ⟨hB,hOK⟩ := hAll v hv
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hB,hOK.resolve_left hn⟩
  · rwa [hL,hCount]

set_option maxHeartbeats 1500000 in
theorem eleven_group_covered {q r core u : Nat} (blocks : List (List (Nat × Nat)))
    (hCover : markedRowsCheck (positiveRowMenu r core u) (packedFound blocks) (13-r) 0 q [] = true)
    (hChecked : ∀ block ∈ blocks, block.all (fun t => elevenGroupReplay q r core u t.1 t.2) = true)
    {rows : List Nat} (hr : MarkedRootRows q r core u rows) :
    ∃ trace, gradeElevenTraceRejected (packedCutRows r core (packMasks rows)) ((2^q-1) <<< r) u trace = true := by
  have hF : packedFound blocks (packMasks rows) = true := eleven_menu_covers (found := packedFound blocks) hr hCover
  obtain ⟨p,hp⟩ := packedFound_sound (blocks := blocks) (s := packMasks rows) hF
  obtain ⟨block,hb,hp⟩ := List.mem_flatten.mp hp
  have hc := List.all_eq_true.mp (hChecked block hb) (packMasks rows,p) hp
  exact ⟨packedSteps 16 p,hc⟩

#print axioms eleven_menu_covers
#print axioms eleven_group_covered
end Erdos151.Order67.RankTwelveSupport
