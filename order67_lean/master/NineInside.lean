import Batteries.Tactic.OpenPrivate
import order67_lean.pathrank.LinkCap
import order67_lean.pathrank.SeedSlack

/-! On a nine-link, test each induced set against the light positions.
For each of the 61 adjacency matrices, only inclusion-minimal heavy
masks need testing. The cover check uses every original seed. -/
namespace Erdos151.Order67.Master.NineInside
open Reduction Exterior41 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private LightLinks.pairsOn LightLinks.selected LightLinks.transport LightLinks.pack
  LightLinks.reads from order67_lean.pathrank.LinkCap

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def cover (g : Group) (p : List Nat × List Nat) : Bool :=
  g.rows == p.1 && g.masks.all (fun m => p.2.any fun z => z &&& m == z)

private def scan (p : List Nat × List Nat) : Bool :=
  (List.range 512).all fun a =>
    let k := fast p.1.length a
    let t := ((LightLinks.selected p.1 a).map fun i => fast p.1.length (p.1.get i &&& a)).sum
    p.2.all fun z => decide ((t : Int) + 4 * (fast p.1.length (a &&& (511 ^^^ z)) : Int)
        ≤ 2 * ((k : Int) - 6) * ((k : Int) - 6) + 36)

private def m0 : List Nat × List Nat := ([80, 96, 384, 160, 161, 282, 259, 28, 100],[112, 224, 304, 416])
private theorem s0 : scan m0 = true := by decide +kernel
private def m1 : List Nat × List Nat := ([80, 192, 384, 160, 33, 280, 259, 14, 100],[110, 228, 287, 303, 350, 411, 419, 472, 480])
private theorem s1 : scan m1 = true := by decide +kernel
private def m2 : List Nat × List Nat := ([80, 192, 384, 160, 129, 264, 3, 30, 36],[128])
private theorem s2 : scan m2 = true := by decide +kernel
private def m3 : List Nat × List Nat := ([80, 192, 384, 160, 129, 264, 259, 30, 100],[192, 384])
private theorem s3 : scan m3 = true := by decide +kernel
private def m4 : List Nat × List Nat := ([80, 192, 384, 160, 161, 280, 3, 30, 36],[144, 160])
private theorem s4 : scan m4 = true := by decide +kernel
private def m5 : List Nat × List Nat := ([80, 192, 384, 160, 161, 280, 259, 30, 100],[208, 224, 400, 416])
private theorem s5 : scan m5 = true := by decide +kernel
private def m6 : List Nat × List Nat := ([80, 224, 384, 160, 33, 282, 259, 14, 100],[98, 224, 290, 416])
private theorem s6 : scan m6 = true := by decide +kernel
private def m7 : List Nat × List Nat := ([80, 224, 384, 160, 129, 266, 259, 30, 100],[194, 224, 386, 416])
private theorem s7 : scan m7 = true := by decide +kernel
private def m8 : List Nat × List Nat := ([80, 224, 384, 160, 161, 282, 3, 30, 36],[160])
private theorem s8 : scan m8 = true := by decide +kernel
private def m9 : List Nat × List Nat := ([80, 224, 384, 160, 161, 282, 259, 30, 100],[224, 416])
private theorem s9 : scan m9 = true := by decide +kernel
private def m10 : List Nat × List Nat := ([84, 224, 385, 160, 129, 266, 259, 30, 100],[167, 195, 198, 225, 228, 387, 390, 417, 420])
private theorem s10 : scan m10 = true := by decide +kernel
private def m11 : List Nat × List Nat := ([84, 224, 385, 160, 161, 282, 259, 30, 100],[167, 225, 228, 417, 420, 496])
private theorem s11 : scan m11 = true := by decide +kernel
private def m12 : List Nat × List Nat := ([88, 96, 384, 33, 161, 282, 259, 20, 100],[97, 112, 289, 304])
private theorem s12 : scan m12 = true := by decide +kernel
private def m13 : List Nat × List Nat := ([88, 96, 384, 161, 161, 282, 259, 28, 100],[105, 113, 120, 225, 232, 240, 297, 305, 312, 417, 424, 432])
private theorem s13 : scan m13 = true := by decide +kernel
private def m14 : List Nat × List Nat := ([88, 192, 384, 33, 161, 280, 259, 22, 100],[118, 229, 244, 279, 350, 403, 419, 465, 472, 481, 496])
private theorem s14 : scan m14 = true := by decide +kernel
private def m15 : List Nat × List Nat := ([88, 192, 384, 161, 161, 280, 3, 30, 36],[137, 145, 152, 161, 168, 176])
private theorem s15 : scan m15 = true := by decide +kernel
private def m16 : List Nat × List Nat := ([88, 192, 384, 161, 161, 280, 259, 30, 100],[201, 209, 216, 225, 232, 240, 393, 401, 408, 417, 424, 432])
private theorem s16 : scan m16 = true := by decide +kernel
private def m17 : List Nat × List Nat := ([88, 224, 384, 33, 33, 282, 259, 6, 100],[102, 228, 291, 354, 480])
private theorem s17 : scan m17 = true := by decide +kernel
private def m18 : List Nat × List Nat := ([88, 224, 384, 33, 161, 282, 259, 22, 100],[99, 114, 225, 228, 240, 291, 306, 417, 432, 480])
private theorem s18 : scan m18 = true := by decide +kernel
private def m19 : List Nat × List Nat := ([88, 224, 384, 129, 33, 274, 259, 14, 100],[110, 225, 236, 248, 271, 283, 299, 346, 362, 387, 488])
private theorem s19 : scan m19 = true := by decide +kernel
private def m20 : List Nat × List Nat := ([88, 224, 384, 129, 161, 274, 259, 30, 100],[195, 210, 225, 236, 240, 387, 402, 417, 432, 465, 472, 488])
private theorem s20 : scan m20 = true := by decide +kernel
private def m21 : List Nat × List Nat := ([88, 224, 384, 161, 161, 282, 3, 30, 36],[161, 168, 176])
private theorem s21 : scan m21 = true := by decide +kernel
private def m22 : List Nat × List Nat := ([88, 224, 384, 161, 161, 282, 259, 30, 100],[225, 228, 232, 240, 417, 424, 432, 480])
private theorem s22 : scan m22 = true := by decide +kernel
private def m23 : List Nat × List Nat := ([88, 320, 224, 385, 33, 276, 7, 12, 42],[47, 126, 235, 250, 287, 348, 365, 407, 423, 469, 481, 504])
private theorem s23 : scan m23 = true := by decide +kernel
private def m24 : List Nat × List Nat := ([88, 320, 224, 385, 161, 276, 7, 28, 42],[31, 47, 62, 94, 122, 167, 171, 227, 234, 279, 286, 341, 348, 365, 376, 391, 419, 453, 481, 488])
private theorem s24 : scan m24 = true := by decide +kernel
private def m25 : List Nat × List Nat := ([88, 448, 224, 385, 161, 276, 7, 30, 42],[30, 143, 151, 167, 171, 174, 186, 205, 211, 218, 220, 225, 234, 248, 391, 405, 406, 412, 417, 428, 434, 449, 468, 472, 480])
private theorem s25 : scan m25 = true := by decide +kernel
private def m26 : List Nat × List Nat := ([92, 96, 257, 161, 161, 282, 3, 24, 36],[57, 161])
private theorem s26 : scan m26 = true := by decide +kernel
private def m27 : List Nat × List Nat := ([92, 96, 257, 161, 161, 282, 259, 24, 100],[121, 225, 313, 417])
private theorem s27 : scan m27 = true := by decide +kernel
private def m28 : List Nat × List Nat := ([92, 96, 385, 33, 161, 282, 3, 20, 36],[33])
private theorem s28 : scan m28 = true := by decide +kernel
private def m29 : List Nat × List Nat := ([92, 96, 385, 33, 161, 282, 259, 20, 100],[97, 289])
private theorem s29 : scan m29 = true := by decide +kernel
private def m30 : List Nat × List Nat := ([92, 96, 385, 161, 161, 282, 3, 28, 36],[41, 49, 161])
private theorem s30 : scan m30 = true := by decide +kernel
private def m31 : List Nat × List Nat := ([92, 96, 385, 161, 161, 282, 259, 28, 100],[105, 113, 225, 297, 305, 417])
private theorem s31 : scan m31 = true := by decide +kernel
private def m32 : List Nat × List Nat := ([92, 224, 385, 33, 33, 282, 3, 6, 36],[39, 161])
private theorem s32 : scan m32 = true := by decide +kernel
private def m33 : List Nat × List Nat := ([92, 224, 385, 33, 33, 282, 259, 6, 100],[39, 101, 225, 291, 417])
private theorem s33 : scan m33 = true := by decide +kernel
private def m34 : List Nat × List Nat := ([92, 224, 385, 33, 161, 282, 3, 22, 36],[35, 37, 161])
private theorem s34 : scan m34 = true := by decide +kernel
private def m35 : List Nat × List Nat := ([92, 224, 385, 33, 161, 282, 259, 22, 100],[55, 99, 101, 167, 225, 291, 293, 417])
private theorem s35 : scan m35 = true := by decide +kernel
private def m36 : List Nat × List Nat := ([92, 224, 385, 161, 161, 282, 3, 30, 36],[63, 161])
private theorem s36 : scan m36 = true := by decide +kernel
private def m37 : List Nat × List Nat := ([92, 224, 385, 161, 161, 282, 259, 30, 100],[63, 167, 225, 417])
private theorem s37 : scan m37 = true := by decide +kernel
private def m38 : List Nat × List Nat := ([160, 192, 192, 320, 320, 65, 62, 263, 152],[192])
private theorem s38 : scan m38 = true := by decide +kernel
private def m39 : List Nat × List Nat := ([160, 192, 192, 320, 320, 257, 30, 263, 184],[448])
private theorem s39 : scan m39 = true := by decide +kernel
private def m40 : List Nat × List Nat := ([160, 192, 192, 320, 320, 321, 62, 263, 184],[448])
private theorem s40 : scan m40 = true := by decide +kernel
private def m41 : List Nat × List Nat := ([176, 192, 192, 320, 65, 321, 62, 263, 168],[193, 224, 448])
private theorem s41 : scan m41 = true := by decide +kernel
private def m42 : List Nat × List Nat := ([176, 192, 192, 320, 257, 65, 46, 263, 152],[208, 449])
private theorem s42 : scan m42 = true := by decide +kernel
private def m43 : List Nat × List Nat := ([176, 192, 192, 320, 257, 321, 46, 263, 184],[449, 464, 480])
private theorem s43 : scan m43 = true := by decide +kernel
private def m44 : List Nat × List Nat := ([176, 192, 192, 320, 321, 321, 62, 263, 184],[448])
private theorem s44 : scan m44 = true := by decide +kernel
private def m45 : List Nat × List Nat := ([184, 192, 192, 257, 321, 321, 54, 263, 184],[449])
private theorem s45 : scan m45 = true := by decide +kernel
private def m46 : List Nat × List Nat := ([184, 192, 192, 321, 321, 321, 62, 263, 184],[449])
private theorem s46 : scan m46 = true := by decide +kernel
private def m47 : List Nat × List Nat := ([216, 384, 480, 257, 289, 20, 5, 7, 30],[261])
private theorem s47 : scan m47 = true := by decide +kernel
private def m48 : List Nat × List Nat := ([216, 416, 352, 257, 33, 22, 5, 3, 14],[7, 35, 37, 259, 261, 289])
private theorem s48 : scan m48 = true := by decide +kernel
private def m49 : List Nat × List Nat := ([216, 416, 352, 257, 289, 22, 5, 3, 30],[259, 261, 289])
private theorem s49 : scan m49 = true := by decide +kernel
private def m50 : List Nat × List Nat := ([216, 416, 480, 257, 289, 22, 5, 7, 30],[261])
private theorem s50 : scan m50 = true := by decide +kernel
private def m51 : List Nat × List Nat := ([216, 448, 224, 289, 289, 28, 7, 7, 26],[31, 47, 55, 91, 93, 107, 109, 115, 117, 155, 157, 171, 173, 179, 181, 217, 233, 241, 271, 279, 295, 331, 333, 339, 341, 355, 357, 395, 397, 403, 405, 419, 421, 457, 465, 481])
private theorem s51 : scan m51 = true := by decide +kernel
private def m52 : List Nat × List Nat := ([216, 448, 448, 289, 289, 24, 7, 7, 30],[287, 295, 347, 349, 355, 357, 411, 413, 419, 421, 473, 481])
private theorem s52 : scan m52 = true := by decide +kernel
private def m53 : List Nat × List Nat := ([216, 448, 480, 257, 289, 20, 7, 7, 30],[263, 325, 389, 465, 481])
private theorem s53 : scan m53 = true := by decide +kernel
private def m54 : List Nat × List Nat := ([216, 448, 480, 289, 289, 28, 7, 7, 30],[31, 221, 271, 279, 295, 333, 341, 357, 397, 405, 421, 473, 481])
private theorem s54 : scan m54 = true := by decide +kernel
private def m55 : List Nat × List Nat := ([216, 480, 480, 257, 33, 22, 7, 7, 14],[7, 481])
private theorem s55 : scan m55 = true := by decide +kernel
private def m56 : List Nat × List Nat := ([216, 480, 480, 257, 289, 22, 7, 7, 30],[263, 467, 469, 481])
private theorem s56 : scan m56 = true := by decide +kernel
private def m57 : List Nat × List Nat := ([216, 480, 480, 289, 289, 30, 7, 7, 30],[31, 251, 253, 295, 475, 477, 481])
private theorem s57 : scan m57 = true := by decide +kernel
private def m58 : List Nat × List Nat := ([440, 320, 192, 65, 65, 65, 62, 5, 3],[65])
private theorem s58 : scan m58 = true := by decide +kernel
private def m59 : List Nat × List Nat := ([440, 320, 448, 65, 65, 65, 62, 5, 7],[69, 321])
private theorem s59 : scan m59 = true := by decide +kernel
private def m60 : List Nat × List Nat := ([440, 448, 448, 65, 65, 65, 62, 7, 7],[71, 195, 197, 323, 325, 449])
private theorem s60 : scan m60 = true := by decide +kernel

private def matrices := [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39, m40, m41, m42, m43, m44, m45, m46, m47, m48, m49, m50, m51, m52, m53, m54, m55, m56, m57, m58, m59, m60]

private theorem checked : matrices.all scan = true := by
  simp only [matrices,List.all_cons,List.all_nil,Bool.and_true,s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60]

private theorem covered :
    book.all (fun g => !(decide (g.rows.length = 9)) || matrices.any (cover g)) = true := by
  decide +kernel

end Erdos151.Order67.Master.NineInside
