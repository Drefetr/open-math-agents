import Cap94.CutPrices

/-! Exact certificates. Independently replayed by ReplayCap94.py. -/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand.At94

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def width24 : CutPrice :=
  ⟨24,1000000,114418,78053,0,54792,26001,4981,0,2710203,2048615,1509361,35573273,25368204⟩

theorem width24_valid : width24.valid = true := by decide +kernel

def width25 : CutPrice :=
  ⟨25,1000000,216145,78053,0,47893,33224,4354,0,2514534,2042604,1317931,35627768,25042668⟩

theorem width25_valid : width25.valid = true := by decide +kernel

def width26 : CutPrice :=
  ⟨26,1000000,313548,78053,0,40494,39996,3681,0,2304657,2012733,-822995,35522271,24781426⟩

theorem width26_valid : width26.valid = true := by decide +kernel

def width27 : CutPrice :=
  ⟨27,1000000,406323,78053,0,32705,46311,2973,0,2083751,1961800,-826706,35274779,24588706⟩

theorem width27_valid : width27.valid = true := by decide +kernel

def width28 : CutPrice :=
  ⟨28,1000000,489780,80707,0,65868,0,5988,35710,2208353,1712575,738568,34208607,24970066⟩

theorem width28_valid : width28.valid = true := by decide +kernel

def width29 : CutPrice :=
  ⟨29,1000000,573982,88433,0,67547,0,6600,44341,2160953,1690214,531934,34393448,24741478⟩

theorem width29_valid : width29.valid = true := by decide +kernel

def width30 : CutPrice :=
  ⟨30,1000000,649997,90169,0,66667,0,10256,52393,2129152,1671795,343255,34655397,24461549⟩

theorem width30_valid : width30.valid = true := by decide +kernel

def width31 : CutPrice :=
  ⟨31,1000000,726256,101823,2546,66836,0,8912,54007,2026408,1719924,295224,34784367,24212600⟩

theorem width31_valid : width31.valid = true := by decide +kernel

def width32 : CutPrice :=
  ⟨32,1000000,649997,90169,4502,66967,0,7878,47475,2085033,1756894,-738323,34602464,23958366⟩

theorem width32_valid : width32.valid = true := by decide +kernel

def width33 : CutPrice :=
  ⟨33,1000000,800647,101823,59544,70636,0,7435,0,2039899,3369941,2364030,35931151,23471848⟩

theorem width33_valid : width33.valid = true := by decide +kernel

def width34 : CutPrice :=
  ⟨34,1000000,800647,101823,58079,70539,0,6718,0,2005902,3312413,354558,35769764,23210117⟩

theorem width34_valid : width34.valid = true := by decide +kernel

def width35 : CutPrice :=
  ⟨35,1000000,800647,101823,84352,72290,0,24099,0,2438693,4024518,3061887,36854889,22867422⟩

theorem width35_valid : width35.valid = true := by decide +kernel

def width36 : CutPrice :=
  ⟨36,1000000,800647,101823,88848,72590,0,24837,0,2470771,4105716,913560,36751971,22607368⟩

theorem width36_valid : width36.valid = true := by decide +kernel

def width37 : CutPrice :=
  ⟨37,1000000,800647,101823,95237,65934,0,32967,0,2504924,4190450,3321753,36505514,22439560⟩

theorem width37_valid : width37.valid = true := by decide +kernel

def width38 : CutPrice :=
  ⟨38,1000000,800647,101823,93648,72910,0,24990,0,2463488,4147077,3259547,36336222,22100479⟩

theorem width38_valid : width38.valid = true := by decide +kernel

def width39 : CutPrice :=
  ⟨39,1000000,800647,101823,102737,73516,0,30374,0,2589064,4364756,1025527,36524478,21806874⟩

theorem width39_valid : width39.valid = true := by decide +kernel

def width40 : CutPrice :=
  ⟨40,1000000,800647,101823,105834,73722,0,36070,0,2633095,4394454,3496348,36414479,21555786⟩

theorem width40_valid : width40.valid = true := by decide +kernel

def width41 : CutPrice :=
  ⟨41,1000000,800647,101823,158539,78749,0,0,0,1876160,4220333,4073963,27293188,28085470⟩

theorem width41_valid : width41.valid = true := by decide +kernel

def width (s : Nat) : CutPrice :=
  match s with
  | 24 => width24
  | 25 => width25
  | 26 => width26
  | 27 => width27
  | 28 => width28
  | 29 => width29
  | 30 => width30
  | 31 => width31
  | 32 => width32
  | 33 => width33
  | 34 => width34
  | 35 => width35
  | 36 => width36
  | 37 => width37
  | 38 => width38
  | 39 => width39
  | 40 => width40
  | _ => width41

theorem width_valid (s : Nat) : (width s).valid = true := by
  unfold width
  split
  · exact width24_valid
  · exact width25_valid
  · exact width26_valid
  · exact width27_valid
  · exact width28_valid
  · exact width29_valid
  · exact width30_valid
  · exact width31_valid
  · exact width32_valid
  · exact width33_valid
  · exact width34_valid
  · exact width35_valid
  · exact width36_valid
  · exact width37_valid
  · exact width38_valid
  · exact width39_valid
  · exact width40_valid
  · exact width41_valid

def depth32 : CutPrice :=
  ⟨32,0,0,0,0,0,0,0,58824,1000000,0,0,2352944,0⟩

theorem depth32_valid : depth32.valid = true := by decide +kernel

def depth33 : CutPrice :=
  ⟨33,0,0,0,55469,2344,0,0,0,1000000,1559375,1359375,2784344,23⟩

theorem depth33_valid : depth33.valid = true := by decide +kernel

def depth34 : CutPrice :=
  ⟨34,0,0,0,55804,6696,0,0,0,1000000,1571429,1942921,2758884,36⟩

theorem depth34_valid : depth34.valid = true := by decide +kernel

def depth35 : CutPrice :=
  ⟨35,0,0,0,56250,278,0,5972,0,1000000,1563056,1345417,2725000,0⟩

theorem depth35_valid : depth35.valid = true := by decide +kernel

def depth36 : CutPrice :=
  ⟨36,0,0,0,56641,5859,0,0,0,1000000,1578125,1265625,2695272,63⟩

theorem depth36_valid : depth36.valid = true := by decide +kernel

def depth37 : CutPrice :=
  ⟨37,0,0,0,56985,3753,0,1762,0,1000000,1577359,1279412,2669155,0⟩

theorem depth37_valid : depth37.valid = true := by decide +kernel

def depth38 : CutPrice :=
  ⟨38,0,0,0,57500,11071,0,1429,0,1000000,1597143,1926786,2630005,0⟩

theorem depth38_valid : depth38.valid = true := by decide +kernel

def depth39 : CutPrice :=
  ⟨39,0,0,0,58197,11612,0,683,0,1000000,1605191,1217213,2577016,62⟩

theorem depth39_valid : depth39.valid = true := by decide +kernel

def depth40 : CutPrice :=
  ⟨40,0,0,0,58871,11425,0,672,0,1000000,1611559,1954493,2525812,13⟩

theorem depth40_valid : depth40.valid = true := by decide +kernel

def depth41 : CutPrice :=
  ⟨41,0,0,0,59524,11243,0,661,0,1000000,1617725,1967687,2476172,28⟩

theorem depth41_valid : depth41.valid = true := by decide +kernel

def depth42 : CutPrice :=
  ⟨42,0,0,0,60156,11068,0,651,0,1000000,1623698,1980469,2428191,6⟩

theorem depth42_valid : depth42.valid = true := by decide +kernel

def depth43 : CutPrice :=
  ⟨43,0,0,0,60769,0,0,11538,0,1000000,1607692,1326923,2381566,0⟩

theorem depth43_valid : depth43.valid = true := by decide +kernel

def depth44 : CutPrice :=
  ⟨44,0,0,0,69948,12953,0,0,0,1000000,1865285,1544041,2383450,0⟩

theorem depth44_valid : depth44.valid = true := by decide +kernel

def depth45 : CutPrice :=
  ⟨45,0,0,0,70698,12777,0,0,0,1000000,1873935,1579216,2333962,0⟩

theorem depth45_valid : depth45.valid = true := by decide +kernel

def depth46 : CutPrice :=
  ⟨46,0,0,0,71429,12605,0,0,0,1000000,1882353,2276711,2285661,55⟩

theorem depth46_valid : depth46.valid = true := by decide +kernel

def depth47 : CutPrice :=
  ⟨47,0,0,0,72650,0,0,21368,0,1000000,1871795,2230159,2205075,66⟩

theorem depth47_valid : depth47.valid = true := by decide +kernel

def depth48 : CutPrice :=
  ⟨48,0,0,0,88394,0,0,41161,0,1000000,2060729,2348853,1166012,1165987⟩

theorem depth48_valid : depth48.valid = true := by decide +kernel

def depth (s : Nat) : CutPrice :=
  match s with
  | 32 => depth32
  | 33 => depth33
  | 34 => depth34
  | 35 => depth35
  | 36 => depth36
  | 37 => depth37
  | 38 => depth38
  | 39 => depth39
  | 40 => depth40
  | 41 => depth41
  | 42 => depth42
  | 43 => depth43
  | 44 => depth44
  | 45 => depth45
  | 46 => depth46
  | 47 => depth47
  | _ => depth48

theorem depth_valid (s : Nat) : (depth s).valid = true := by
  unfold depth
  split
  · exact depth32_valid
  · exact depth33_valid
  · exact depth34_valid
  · exact depth35_valid
  · exact depth36_valid
  · exact depth37_valid
  · exact depth38_valid
  · exact depth39_valid
  · exact depth40_valid
  · exact depth41_valid
  · exact depth42_valid
  · exact depth43_valid
  · exact depth44_valid
  · exact depth45_valid
  · exact depth46_valid
  · exact depth47_valid
  · exact depth48_valid


end Erdos151.GeneralLower.PaidDeletion.DirectBand.At94
