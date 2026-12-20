import order67_lean.master.SmallScreenPair

/-! Every input is a direct path group. At degree eight the six possible
positions of codegree four have both kinds of witness. At degree nine
the blocked mask marks the 89 positions admitting at least one kind. -/
namespace Erdos151.Order67.Master
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan0 : List SpokeData := [
  ⟨quietEntries[0]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 3, 232, 0, 23, 255⟩,
    ⟨0, true, 5, 1, 224, 30, 31, 225⟩,
    ⟨5, false, 3, 0, 15, 0, 240, 255⟩,
    ⟨5, true, 3, 0, 216, 7, 39, 248⟩]⟩,
  ⟨quietEntries[1]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 3, 232, 0, 23, 255⟩,
    ⟨0, true, 5, 1, 224, 30, 31, 225⟩,
    ⟨5, false, 3, 0, 15, 0, 240, 255⟩,
    ⟨5, true, 3, 0, 216, 7, 39, 248⟩]⟩,
  ⟨quietEntries[2]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 1, 98, 0, 157, 255⟩,
    ⟨0, true, 5, 1, 224, 30, 31, 225⟩,
    ⟨5, false, 3, 0, 15, 0, 240, 255⟩,
    ⟨5, true, 3, 0, 216, 7, 39, 248⟩]⟩,
  ⟨quietEntries[3]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[4]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[5]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[6]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[7]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[8]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[9]?.getD ⟨0,[]⟩, 0, []⟩]

private theorem plan0_ok : plan0.all (fun d => d.flags && d.complete) = true := by decide +kernel

private def plan10 : List SpokeData := [
  ⟨quietEntries[10]?.getD ⟨0,[]⟩, 385, [⟨0, false, 8, 7, 448, 0, 63, 511⟩,
    ⟨7, false, 6, 1, 323, 0, 188, 511⟩,
    ⟨8, false, 7, 0, 193, 0, 318, 511⟩]⟩,
  ⟨quietEntries[11]?.getD ⟨0,[]⟩, 384, [⟨7, false, 6, 1, 323, 0, 188, 511⟩,
    ⟨8, false, 7, 0, 193, 0, 318, 511⟩]⟩,
  ⟨quietEntries[12]?.getD ⟨0,[]⟩, 384, [⟨7, false, 5, 0, 63, 0, 448, 511⟩,
    ⟨8, false, 5, 0, 63, 0, 448, 511⟩]⟩,
  ⟨quietEntries[13]?.getD ⟨0,[]⟩, 448, [⟨6, false, 7, 1, 186, 0, 325, 511⟩,
    ⟨7, false, 5, 0, 63, 0, 448, 511⟩,
    ⟨8, false, 5, 0, 63, 0, 448, 511⟩]⟩,
  ⟨quietEntries[14]?.getD ⟨0,[]⟩, 128, [⟨7, false, 5, 0, 63, 0, 448, 511⟩]⟩,
  ⟨quietEntries[15]?.getD ⟨0,[]⟩, 448, [⟨6, false, 7, 1, 186, 0, 325, 511⟩,
    ⟨7, false, 6, 1, 323, 0, 188, 511⟩,
    ⟨8, false, 6, 5, 240, 0, 271, 511⟩]⟩,
  ⟨quietEntries[16]?.getD ⟨0,[]⟩, 192, [⟨6, false, 5, 0, 295, 0, 216, 511⟩,
    ⟨7, false, 6, 1, 323, 0, 188, 511⟩]⟩,
  ⟨quietEntries[17]?.getD ⟨0,[]⟩, 128, [⟨7, false, 6, 1, 323, 0, 188, 511⟩]⟩,
  ⟨quietEntries[18]?.getD ⟨0,[]⟩, 449, [⟨0, false, 8, 7, 448, 0, 63, 511⟩,
    ⟨6, false, 7, 1, 186, 0, 325, 511⟩,
    ⟨7, false, 6, 1, 323, 0, 188, 511⟩,
    ⟨8, false, 7, 0, 193, 0, 318, 511⟩]⟩,
  ⟨quietEntries[19]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩]

private theorem plan10_ok : plan10.all (fun d => d.flags && d.complete) = true := by decide +kernel

private def plan20 : List SpokeData := [
  ⟨quietEntries[20]?.getD ⟨0,[]⟩, 160, [⟨5, false, 6, 1, 94, 0, 417, 511⟩,
    ⟨7, false, 6, 0, 101, 0, 410, 511⟩]⟩,
  ⟨quietEntries[21]?.getD ⟨0,[]⟩, 160, [⟨5, false, 6, 1, 94, 0, 417, 511⟩,
    ⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[22]?.getD ⟨0,[]⟩, 128, [⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[23]?.getD ⟨0,[]⟩, 128, [⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[24]?.getD ⟨0,[]⟩, 128, [⟨7, false, 4, 0, 55, 0, 456, 511⟩]⟩,
  ⟨quietEntries[25]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[26]?.getD ⟨0,[]⟩, 128, [⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[27]?.getD ⟨0,[]⟩, 128, [⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[28]?.getD ⟨0,[]⟩, 32, [⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩,
  ⟨quietEntries[29]?.getD ⟨0,[]⟩, 32, [⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩]

private theorem plan20_ok : plan20.all (fun d => d.flags && d.complete) = true := by decide +kernel

private def plan30 : List SpokeData := [
  ⟨quietEntries[30]?.getD ⟨0,[]⟩, 160, [⟨5, false, 4, 0, 31, 0, 480, 511⟩,
    ⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[31]?.getD ⟨0,[]⟩, 128, [⟨7, false, 6, 0, 101, 0, 410, 511⟩]⟩,
  ⟨quietEntries[32]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[33]?.getD ⟨0,[]⟩, 128, [⟨7, false, 6, 0, 101, 0, 410, 511⟩]⟩,
  ⟨quietEntries[34]?.getD ⟨0,[]⟩, 128, [⟨7, false, 5, 4, 124, 0, 387, 511⟩]⟩,
  ⟨quietEntries[35]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[36]?.getD ⟨0,[]⟩, 32, [⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩,
  ⟨quietEntries[37]?.getD ⟨0,[]⟩, 32, [⟨5, false, 3, 0, 395, 0, 116, 511⟩]⟩,
  ⟨quietEntries[38]?.getD ⟨0,[]⟩, 32, [⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩,
  ⟨quietEntries[39]?.getD ⟨0,[]⟩, 32, [⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩]

private theorem plan30_ok : plan30.all (fun d => d.flags && d.complete) = true := by decide +kernel

private def plan40 : List SpokeData := [
  ⟨quietEntries[40]?.getD ⟨0,[]⟩, 160, [⟨5, false, 6, 0, 449, 0, 62, 511⟩,
    ⟨7, false, 6, 0, 101, 0, 410, 511⟩]⟩,
  ⟨quietEntries[41]?.getD ⟨0,[]⟩, 160, [⟨5, false, 6, 1, 94, 0, 417, 511⟩,
    ⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[42]?.getD ⟨0,[]⟩, 128, [⟨7, false, 4, 0, 283, 0, 228, 511⟩]⟩,
  ⟨quietEntries[43]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩,
  ⟨quietEntries[44]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩,
  ⟨quietEntries[45]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 1, 166, 0, 345, 511⟩,
    ⟨5, false, 2, 0, 135, 0, 376, 511⟩]⟩,
  ⟨quietEntries[46]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 4, 116, 0, 395, 511⟩,
    ⟨5, false, 3, 0, 395, 0, 116, 511⟩]⟩,
  ⟨quietEntries[47]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 4, 116, 0, 395, 511⟩,
    ⟨5, false, 3, 0, 395, 0, 116, 511⟩]⟩,
  ⟨quietEntries[48]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 0, 449, 0, 62, 511⟩]⟩,
  ⟨quietEntries[49]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩]

private theorem plan40_ok : plan40.all (fun d => d.flags && d.complete) = true := by decide +kernel

private def plan50 : List SpokeData := [
  ⟨quietEntries[50]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 1, 94, 0, 417, 511⟩]⟩,
  ⟨quietEntries[51]?.getD ⟨0,[]⟩, 33, [⟨0, false, 5, 1, 38, 0, 473, 511⟩,
    ⟨5, false, 2, 0, 7, 0, 504, 511⟩]⟩,
  ⟨quietEntries[52]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 0, 449, 0, 62, 511⟩]⟩,
  ⟨quietEntries[53]?.getD ⟨0,[]⟩, 33, [⟨0, false, 8, 2, 286, 0, 225, 511⟩,
    ⟨5, false, 6, 0, 449, 0, 62, 511⟩]⟩,
  ⟨quietEntries[54]?.getD ⟨0,[]⟩, 1, [⟨0, true, 5, 1, 480, 30, 31, 481⟩]⟩,
  ⟨quietEntries[55]?.getD ⟨0,[]⟩, 1, [⟨0, true, 5, 2, 480, 30, 31, 481⟩]⟩,
  ⟨quietEntries[56]?.getD ⟨0,[]⟩, 257, [⟨0, true, 5, 3, 480, 30, 31, 481⟩,
    ⟨8, true, 3, 0, 216, 39, 295, 472⟩]⟩,
  ⟨quietEntries[57]?.getD ⟨0,[]⟩, 257, [⟨0, false, 8, 3, 488, 0, 23, 511⟩,
    ⟨8, false, 4, 0, 23, 0, 488, 511⟩]⟩,
  ⟨quietEntries[58]?.getD ⟨0,[]⟩, 261, [⟨0, false, 6, 2, 94, 0, 417, 511⟩,
    ⟨2, false, 7, 0, 417, 0, 94, 511⟩,
    ⟨8, false, 4, 0, 23, 0, 488, 511⟩]⟩,
  ⟨quietEntries[59]?.getD ⟨0,[]⟩, 1, [⟨0, true, 5, 2, 480, 30, 31, 481⟩]⟩]

private theorem plan50_ok : plan50.all (fun d => d.flags && d.complete) = true := by decide +kernel

private def plan60 : List SpokeData := [
  ⟨quietEntries[60]?.getD ⟨0,[]⟩, 257, [⟨0, false, 8, 3, 488, 0, 23, 511⟩,
    ⟨8, false, 4, 0, 23, 0, 488, 511⟩]⟩,
  ⟨quietEntries[61]?.getD ⟨0,[]⟩, 261, [⟨0, false, 6, 2, 94, 0, 417, 511⟩,
    ⟨2, false, 7, 0, 417, 0, 94, 511⟩,
    ⟨8, false, 4, 0, 23, 0, 488, 511⟩]⟩,
  ⟨quietEntries[62]?.getD ⟨0,[]⟩, 257, [⟨0, false, 6, 2, 94, 0, 417, 511⟩,
    ⟨8, false, 4, 0, 23, 0, 488, 511⟩]⟩,
  ⟨quietEntries[63]?.getD ⟨0,[]⟩, 1, [⟨0, false, 5, 4, 496, 0, 15, 511⟩]⟩,
  ⟨quietEntries[64]?.getD ⟨0,[]⟩, 1, [⟨0, false, 5, 4, 496, 0, 15, 511⟩]⟩,
  ⟨quietEntries[65]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[66]?.getD ⟨0,[]⟩, 0, []⟩,
  ⟨quietEntries[67]?.getD ⟨0,[]⟩, 0, []⟩]

private theorem plan60_ok : plan60.all (fun d => d.flags && d.complete) = true := by decide +kernel

def spokeData : List SpokeData := plan0 ++ plan10 ++ plan20 ++ plan30 ++ plan40 ++ plan50 ++ plan60

theorem spoke_rows : spokeData.map SpokeData.entry = quietEntries := by rfl

theorem spoke_checked : spokeData.all (fun d => d.flags && d.complete) = true := by
  simp only [spokeData,List.all_append,Bool.and_self,
    plan0_ok,plan10_ok,plan20_ok,plan30_ok,plan40_ok,plan50_ok,plan60_ok]

end Erdos151.Order67.Master
