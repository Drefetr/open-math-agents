import Order67ThirteenHighThirteenPSevenPathUnused

/-!
# The exterior neighbours of the path endpoints

The unique exterior high neighbour of each endpoint lies in the two unused
outside vertices `{w,z}`: the four `R` twin vertices have no high bare edge to
either endpoint.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
variable {a b v : Fin 67}

open Classical in
/-- The exterior neighbours `w_a,w_b` of the two path endpoints both belong to
the two unused outside vertices `{w,z}`. -/
theorem path_endpoint_neighbours_in_unused
    (C : PathThreeConfig G H a b v)
    {u j k l r s t m w z : Fin 67}
    (hS_eq : pathIsolates G H a b v = {u, j, k, l})
    (hUeq : ((H \ eightTenHighs G H) \
      (({r, s} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67)))) = {w, z})
    (hsubR : H.filter (Bare G r) ⊆ (({u, j} : Finset (Fin 67)) ∪ {w, z}))
    (hsubS : H.filter (Bare G s) ⊆ (({u, j} : Finset (Fin 67)) ∪ {w, z}))
    (hsubT : H.filter (Bare G t) ⊆ (({k, l} : Finset (Fin 67)) ∪ {w, z}))
    (hsubM : H.filter (Bare G m) ⊆ (({k, l} : Finset (Fin 67)) ∪ {w, z})) :
    (∃ wa ∈ ({w, z} : Finset (Fin 67)),
        Bare G a wa ∧
        (∀ x ∈ H \ eightTenHighs G H, Bare G a x → x = wa)) ∧
      (∃ wb ∈ ({w, z} : Finset (Fin 67)),
        Bare G b wb ∧
        (∀ x ∈ H \ eightTenHighs G H, Bare G b x → x = wb)) := by
  classical
  have haH : a ∈ H := (mem_filter.mp C.aP).1
  have hbH : b ∈ H := (mem_filter.mp C.bP).1
  have huS : u ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hjS : j ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hkS : k ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hlS : l ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  obtain ⟨hja, hjb, hjv⟩ := pathIsolates_not_mem (G := G) (H := H) hjS
  obtain ⟨hka, hkb, hkv⟩ := pathIsolates_not_mem (G := G) (H := H) hkS
  obtain ⟨hla, hlb, hlv⟩ := pathIsolates_not_mem (G := G) (H := H) hlS
  have haNotUJ : a ∉ ({u, j} : Finset (Fin 67)) := by
    intro hx
    rcases mem_insert.mp hx with h | hx
    · exact hua h.symm
    · exact hja (mem_singleton.mp hx).symm
  have haNotKL : a ∉ ({k, l} : Finset (Fin 67)) := by
    intro hx
    rcases mem_insert.mp hx with h | hx
    · exact hka h.symm
    · exact hla (mem_singleton.mp hx).symm
  have hwNotP : w ∉ eightTenHighs G H := by
    have hw : w ∈ ({w, z} : Finset (Fin 67)) := by simp
    rw [← hUeq, mem_sdiff] at hw
    exact (mem_sdiff.mp hw.1).2
  have hzNotP : z ∉ eightTenHighs G H := by
    have hz : z ∈ ({w, z} : Finset (Fin 67)) := by simp
    rw [← hUeq, mem_sdiff] at hz
    exact (mem_sdiff.mp hz.1).2
  have haNotWZ : a ∉ ({w, z} : Finset (Fin 67)) := by
    intro hx
    rcases mem_insert.mp hx with h | hx
    · exact hwNotP (h ▸ C.aP)
    · exact hzNotP ((mem_singleton.mp hx) ▸ C.aP)
  have hbNotUJ : b ∉ ({u, j} : Finset (Fin 67)) := by
    intro hx
    rcases mem_insert.mp hx with h | hx
    · exact hub h.symm
    · exact hjb (mem_singleton.mp hx).symm
  have hbNotKL : b ∉ ({k, l} : Finset (Fin 67)) := by
    intro hx
    rcases mem_insert.mp hx with h | hx
    · exact hkb h.symm
    · exact hlb (mem_singleton.mp hx).symm
  have hbNotWZ : b ∉ ({w, z} : Finset (Fin 67)) := by
    intro hx
    rcases mem_insert.mp hx with h | hx
    · exact hwNotP (h ▸ C.bP)
    · exact hzNotP ((mem_singleton.mp hx) ▸ C.bP)
  have hpair4 : ({r, s, t, m} : Finset (Fin 67)) =
      (({r, s} : Finset (Fin 67)) ∪ ({t, m} : Finset (Fin 67))) := by
    ext x
    simp only [mem_insert, mem_singleton, mem_union]
    tauto
  have haNotBare (e : Fin 67) (tw : Finset (Fin 67))
      (hsub : H.filter (Bare G e) ⊆ tw ∪ {w, z}) (hnot : a ∉ tw) :
      ¬ Bare G e a := by
    intro hB
    have hmem : a ∈ H.filter (Bare G e) := mem_filter.mpr ⟨haH, hB⟩
    rcases mem_union.mp (hsub hmem) with h | h
    · exact hnot h
    · exact haNotWZ h
  have hbNotBare (e : Fin 67) (tw : Finset (Fin 67))
      (hsub : H.filter (Bare G e) ⊆ tw ∪ {w, z}) (hnot : b ∉ tw) :
      ¬ Bare G e b := by
    intro hB
    have hmem : b ∈ H.filter (Bare G e) := mem_filter.mpr ⟨hbH, hB⟩
    rcases mem_union.mp (hsub hmem) with h | h
    · exact hnot h
    · exact hbNotWZ h
  -- endpoint `a`
  obtain ⟨wa, hwaHP, hwaB, hwaUniq⟩ :=
    path_endpoint_exterior C C.aP (path_endpoint_P_filter C)
  have hwaNotR : wa ∉ ({r, s, t, m} : Finset (Fin 67)) := by
    intro hR
    rw [hpair4] at hR
    rcases mem_union.mp hR with hRS | hTM
    · rcases mem_insert.mp hRS with h | hS
      · rw [h] at hwaB
        exact haNotBare r {u, j} hsubR haNotUJ (bare_symm_twin hwaB)
      · rw [mem_singleton.mp hS] at hwaB
        exact haNotBare s {u, j} hsubS haNotUJ (bare_symm_twin hwaB)
    · rcases mem_insert.mp hTM with h | hM
      · rw [h] at hwaB
        exact haNotBare t {k, l} hsubT haNotKL (bare_symm_twin hwaB)
      · rw [mem_singleton.mp hM] at hwaB
        exact haNotBare m {k, l} hsubM haNotKL (bare_symm_twin hwaB)
  have hwaWZ : wa ∈ ({w, z} : Finset (Fin 67)) := by
    have hcover : wa ∈ (({r, s, t, m} : Finset (Fin 67)) ∪ {w, z}) := by
      by_cases hR : wa ∈ ({r, s, t, m} : Finset (Fin 67))
      · exact mem_union_left _ hR
      · have hmemU : wa ∈ ((H \ eightTenHighs G H) \
            ({r, s, t, m} : Finset (Fin 67))) := mem_sdiff.mpr ⟨hwaHP, hR⟩
        rw [hpair4, hUeq] at hmemU
        exact mem_union_right _ hmemU
    rcases mem_union.mp hcover with hR | hWZ
    · exact absurd hR hwaNotR
    · exact hWZ
  -- endpoint `b`
  obtain ⟨wb, hwbHP, hwbB, hwbUniq⟩ :=
    path_endpoint_exterior C C.bP (path_endpoint_b_P_filter C)
  have hwbNotR : wb ∉ ({r, s, t, m} : Finset (Fin 67)) := by
    intro hR
    rw [hpair4] at hR
    rcases mem_union.mp hR with hRS | hTM
    · rcases mem_insert.mp hRS with h | hS
      · rw [h] at hwbB
        exact hbNotBare r {u, j} hsubR hbNotUJ (bare_symm_twin hwbB)
      · rw [mem_singleton.mp hS] at hwbB
        exact hbNotBare s {u, j} hsubS hbNotUJ (bare_symm_twin hwbB)
    · rcases mem_insert.mp hTM with h | hM
      · rw [h] at hwbB
        exact hbNotBare t {k, l} hsubT hbNotKL (bare_symm_twin hwbB)
      · rw [mem_singleton.mp hM] at hwbB
        exact hbNotBare m {k, l} hsubM hbNotKL (bare_symm_twin hwbB)
  have hwbWZ : wb ∈ ({w, z} : Finset (Fin 67)) := by
    have hcover : wb ∈ (({r, s, t, m} : Finset (Fin 67)) ∪ {w, z}) := by
      by_cases hR : wb ∈ ({r, s, t, m} : Finset (Fin 67))
      · exact mem_union_left _ hR
      · have hmemU : wb ∈ ((H \ eightTenHighs G H) \
            ({r, s, t, m} : Finset (Fin 67))) := mem_sdiff.mpr ⟨hwbHP, hR⟩
        rw [hpair4, hUeq] at hmemU
        exact mem_union_right _ hmemU
    rcases mem_union.mp hcover with hR | hWZ
    · exact absurd hR hwbNotR
    · exact hWZ
  exact ⟨⟨wa, hwaWZ, hwaB, hwaUniq⟩, ⟨wb, hwbWZ, hwbB, hwbUniq⟩⟩

#print axioms path_endpoint_neighbours_in_unused

end Erdos151.Order67.ThirteenHighThirteen
