import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat19_0 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3153, 2377, 3393, 2105, 2609, 2217, 2721, 2441, 3601, 2441, 4954845078932309320728764, 2105, 2609, 2377, 3393, 2137, 3153, 2377, 3393, 2105, 2609, 1981930379039419021787292, 4994705209891623623203012, 3601, 3601, 250, 67]
private theorem r19_0 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat19_0 (by decide +kernel)
private def dat19_32 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3153, 1413032251373753775292572, 5029966199468089458825412, 2105, 2609, 2217, 2721, 3601, 3601, 378, 67, 2105, 2609, 3190873116434855211073580, 3192348831364539422877788, 2137, 3153, 442, 67, 2105, 2609, 474, 67, 3601, 67, 67, 67]
private theorem r19_32 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat19_32 (by decide +kernel)
private def dat19_64 : Array Nat := #[2105, 3153, 2217, 3393, 2137, 3153, 2377, 3393, 2105, 2052462658065915213521052, 2217, 5070540279041783103062212, 2441, 634, 2441, 67, 2105, 3153, 2377, 3393, 2137, 3153, 2377, 67, 2105, 2663907642534706904303740, 3797292894357635017506940, 67, 3783828032182374705954900, 67, 67, 67]
private theorem r19_64 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat19_64 (by decide +kernel)
private def dat19_96 : Array Nat := #[2105, 3153, 2217, 5075254500764731187429556, 2137, 3153, 3722029570550954079092836, 67, 2105, 3155467187684827120275556, 2217, 67, 3823128784393829876269276, 67, 67, 67, 2105, 3153, 3790945521034029365231724, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r19_96 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat19_96 (by decide +kernel)
private def dat19_128 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 1483564530402816881074332, 2377, 5105801268620302469923012, 2105, 2609, 2217, 2721, 2441, 1146, 2441, 67, 2105, 2609, 2377, 5110533358374772178190516, 2137, 2513381569131252104564836, 2377, 67, 2105, 2609, 4364115189107609391661156, 67, 4387598612619953777443036, 67, 67, 67]
private theorem r19_128 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat19_128 (by decide +kernel)
private def dat19_160 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3305992146450466451490940, 4439377398273394564694140, 67, 2105, 2609, 2217, 67, 4428421221235082162896980, 67, 67, 67, 2105, 2609, 4430817496524848326803564, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r19_160 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat19_160 (by decide +kernel)
private def dat19_192 : Array Nat := #[2105, 4470339283277451053500460, 2217, 4476980011959232447021148, 2137, 1594, 2377, 67, 2105, 1626, 2217, 67, 2441, 67, 67, 67, 2105, 2662281482774109115385964, 2377, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r19_192 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat19_192 (by decide +kernel)
private def dat19_224 : Array Nat := #[2105, 3302153458263387928529004, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r19_224 : insertionInterval 8 (reps8[19]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat19_224 (by decide +kernel)
private theorem p19 : familyInterval 8 reps8 reps9 19 20 := singleton_family (join_interval (join_interval (join_interval r19_0 r19_32) (join_interval r19_64 r19_96)) (join_interval (join_interval r19_128 r19_160) (join_interval r19_192 r19_224)))
theorem residual_extension_8_19 : familyInterval 8 reps8 reps9 19 20 := p19
#print axioms residual_extension_8_19
end Erdos151.Order67.ResidualAtlas
