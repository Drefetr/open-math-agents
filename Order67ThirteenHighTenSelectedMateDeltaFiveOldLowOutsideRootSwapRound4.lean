import Order67ThirteenHighTenSelectedMateDeltaFiveUniqueFullLowRowRound4
open Finset SimpleGraph
namespace Erdos151.Order67.ElevenHighThirteen
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K J : Finset (Fin 67)} {v x q y a b : Fin 67}
open Classical in
theorem thirteen_ten_original_low_vertices_outside_root_swap_round4
    (hK : G.IsIndepSet K) (hyK : y ∈ K) (hvH : v ∈ H) (hxH : x ∈ H) (hqH : q ∈ H)
    (hJshape : J = insert x (insert q ((bareRow G y).erase a))) :
    ∀ l ∈ K \ H, l ∉ insert v (J.erase b) := by
  intro l hl hI
  have hlK := (mem_sdiff.mp hl).1
  have hlH := (mem_sdiff.mp hl).2
  rcases mem_insert.mp hI with he | hI
  · subst l; exact hlH hvH
  have hlJ := mem_of_mem_erase hI
  rw [hJshape] at hlJ
  rcases mem_insert.mp hlJ with he | hlJ
  · subst l; exact hlH hxH
  rcases mem_insert.mp hlJ with he | hlJ
  · subst l; exact hlH hqH
  have hyl := (mem_filter.mp (mem_of_mem_erase hlJ)).2
  exact hK hyK hlK hyl.1.ne hyl.1
#print axioms thirteen_ten_original_low_vertices_outside_root_swap_round4
end
end Erdos151.Order67.ElevenHighThirteen
