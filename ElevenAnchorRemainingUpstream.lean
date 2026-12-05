import ElevenAnchorCatalogueUpstream

/-! Assemble the catalogue and graph exclusions into the exact coverage child. -/
namespace Erdos151.Order67.Submission

theorem eleven_anchor_remaining_shapes_upstream : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.main
    eleven_projected_catalogue_upstream eleven_physical_exclusions_upstream (by decide +kernel)

end Erdos151.Order67.Submission

#print axioms Erdos151.Order67.Submission.eleven_anchor_remaining_shapes_upstream
