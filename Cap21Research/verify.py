"""Rebuild cap 21 and independently replay the integer and kernel certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "lean"
GENERATED = ROOT / "generated"
PAIRED = ROOT / "paired"
CAPPED = ROOT / "capped"
REACH = ROOT / "reach"
DOWN = ROOT / "down"
PRIORITY = ROOT / "priority"
BASE = ROOT.parent / "Cap19Research/AdaptiveClosure"
sys.path.insert(0, str(BASE))

PRIOR = "Comparison20 Host162 Terminal162 Bid162 Generator162 Limit20 Dual20 Profiles20".split()
CORE = """Comparison21 Host179 Peak179 Terminal179 Bid179 DeletionEdges TrialInterface Route179 Refinement20
HostPrice21 Suffix179 TerminalPrice21 CutPrice21 GroupPrice21 Crossing179
Balance179 Gate179 Generator179 Limit21 Dual21 Profiles21 TrialBudget Paired20 Paired21
SurvivorProfiles FixedHosts JointProfiles Reweighted JointCuts
TerminalBound178 HostSystem178 Branch178 Half178 Unit178 Denominators178 MarkedProfiles MarkedPayment
EdgeUnit178 EdgeHalf178 EdgeDenominators178
SevenNeighbours SevenTrial SevenProfiles Seven178
Rows179 Blocks179 Axes179
Threshold179 Sheet179""".split()
# The order-178 linear certificate reuses the generated Inputs179 columns.
END = ["Endpoint179", "Minimum21", "SevenLinear178", "SevenPairs178",
       "SevenColumns178", "SevenUpper178", "SevenDomain178"]
PAIR_CORE = """PairedModel PairedGenerator PairedTerminal Seven177
LiveModel LiveGenerator LiveTrial LiveTerminal LiveProfiles Live177 HostRule HostGenerator PairedRows PairedDual LiveDual
LiveDensity LiveTens IntrinsicPrices IntrinsicTerminal Intrinsic177
EffectiveClients LiveClients ClientPrices ClientTerminal Client177
LinkCensus FourTenLink LiveLink LinkPrices LinkTerminal Link177
NineTens TenIncidence LiveIncidence EightPair SharpIncidence IncidencePrices IncidenceTerminal Incidence177
TenLights LightDensity ExcessPrices ExcessTerminal Excess177
ComponentExit TwoExit ExtraEdges FourExits ComponentLayers ComponentCharge ComponentBound ComponentTrial ComponentProfiles
ComponentPrices ComponentGenerator ComponentTerminal Component177
FourBound InitialLink LinkLayers InitialBound InitialPrices InitialTerminal InitialProfiles Exits177
CrossingShape CrossingPath ChainColour ChainReduction FiveExits FiveBound
FivePrices FiveTerminal FiveProfiles Five177
EarlierLoss FutureContacts LiveCharge SurvivorBound NinePrices NineTrial NineTerminal NineProfiles Nine177
StageBound StagePrices StageTerminal StageProfiles Stage177
LayerCount SplitPrices SplitTrial SplitTerminal SplitProfiles
LayerProjection LayerPrices LayerTrial LayerTerminal LayerSize LayerProfiles
EightCut SharedLayers SharedPrices SharedTrial SharedTerminal SharedProfiles SharedHull
PairFit178 PairColumns178 PairTable178 PairSelector178 PairCredit178
PairLower178 PairedBridge PairTerminal178 PairGate178""".split()
BATCHES = [f"Batch178_{i}" for i in range(16)]
BANDS = [f"Band178_{i}" for i in range(20)]
PAIR_MODULES = ["Tables178", *BATCHES, *BANDS, "Certified178", "All178"]
FORK_GROUPS = [
    ["OuterCut", "ForkPrices"],
    ["ForkProfiles", "ForkTrial", "ForkHull"],
    ["ForkTerminal", "ForkDiagnostics177"],
    ["ForkDual", "Fork00_177", "Fork01_177", "Fork10_177", "Fork11_177", "ForkSmall177"],
    ["ForkObstruction177"],
]
FIRST_GROUPS = [
    ["FirstProfiles"],
    ["FirstPrices", "FirstDiagnostics177", "FirstProjection"],
    ["FirstTrial", "FirstGenerator", "FirstHull", "FirstDual", "FirstBounds177"],
    ["FirstTerminal", "FirstSmall177", "First00_177", "First01_177", "First10_177", "First11_177"],
    ["FirstObstruction177"],
    ["FirstScreen177"],
]
FRINGE_GROUPS = [
    ["FringeProfiles"],
    ["FringePrices", "FringeDiagnostics177"],
    ["FringeDual", "FringeTrial", "FringeGenerator", "FringeRepair177"],
    ["FringeBlock01_177", "FringeBlock02_177", "FringeBlock03_177", "FringeBlock04_177", "FringeBlock05_177", "FringeBlock06_177", "FringeBlock07_177", "FringeBlock08_177", "FringeBlock09_177", "FringeBlock10_177", "FringeBlock11_177"],
    ["FringeObstruction177"],
]
EIGHT_GROUPS = [
    ["EightProfiles"],
    ["EightPrices", "EightDiagnostics177"],
    ["EightDual", "EightTrial", "EightGenerator", "EightRepair177"],
    ["EightBlock01_177", "EightBlock02_177", "EightBlock03_177", "EightBlock04_177", "EightBlock05_177",
     "EightBlock06_177", "EightBlock07_177", "EightBlock08_177", "EightBlock09_177", "EightBlock10_177",
     "EightBlock11_177", "EightBlock12_177", "EightPlan"],
    ["EightGone", "EightCaps"],
    ["EightOff0_0", "EightOff1_0", "EightOff2_0", "EightOff3_0", "EightDel0_0", "EightDel0_1",
     "EightDel0_2", "EightDel1_0", "EightDel1_1", "EightDel1_2", "EightDel2_0", "EightDel2_1",
     "EightDel2_2", "EightDel3_0", "EightDel3_1", "EightDel3_2", "EightTag0_0", "EightTag1_0",
     "EightTag2_0", "EightTag3_0", "EightStay0_0", "EightStay1_0", "EightStay2_0", "EightStay3_0",
     "EightRows"],
    ["EightBound"],
    ["EightScreen"],
    ["EightExclusion177"],
    ["EightObstruction177"],
]
BARE_GROUPS = [
    ["BareProfiles", "BarePrices"],
    ["BareBlocks177", "BareDual", "BareTrial", "BareGenerator", "BareRepair177"],
    ["BareOne177", "BareObstruction177"],
]
POSITIVE_GROUPS = [
    ["PositiveProfiles", "PositivePlan"],
    ["PositiveCaps", "PositiveGone", "PositiveBlock01_177", "PositiveBlock02_177", "PositiveBlock03_177", "PositiveBlock04_177", "PositiveBlock05_177", "PositiveBlock06_177", "PositiveBlock07_177", "PositiveBlock08_177", "PositiveBlock09_177", "PositiveBlock10_177", "PositiveBlock11_177", "PositiveBlock12_177"],
    ["PositiveRows", "PositiveBlocks177"],
    ["PositiveBound"],
    ["PositiveScreen"],
    ["PositiveCases"],
    ["PositiveOff0_0", "PositiveOff1_0", "PositiveOff2_0", "PositiveOff3_0", "PositiveOff4_0", "PositiveOff5_0", "PositiveOff6_0", "PositiveOff7_0", "PositiveOff8_0"],
    ["PositiveOff9_0", "PositiveOff10_0", "PositiveOff11_0", "PositiveOff12_0", "PositiveOff13_0", "PositiveOff14_0", "PositiveTag0_0", "PositiveTag1_0", "PositiveTag2_0"],
    ["PositiveTag3_0", "PositiveTag4_0", "PositiveTag5_0", "PositiveTag6_0", "PositiveTag7_0", "PositiveTag8_0", "PositiveTag9_0", "PositiveTag10_0", "PositiveTag11_0"],
    ["PositiveTag12_0", "PositiveTag13_0", "PositiveTag14_0", "PositiveStay0_0", "PositiveStay1_0", "PositiveStay2_0", "PositiveStay3_0", "PositiveStay4_0", "PositiveStay5_0"],
    ["PositiveStay6_0", "PositiveStay7_0", "PositiveStay8_0", "PositiveStay9_0", "PositiveStay10_0", "PositiveStay11_0", "PositiveStay12_0", "PositiveStay13_0", "PositiveStay14_0"],
    ["PositiveDel0_0", "PositiveDel0_1", "PositiveDel0_2", "PositiveDel1_0", "PositiveDel1_1", "PositiveDel1_2", "PositiveDel2_0", "PositiveDel2_1", "PositiveDel2_2"],
    ["PositiveDel3_0", "PositiveDel3_1", "PositiveDel3_2", "PositiveDel4_0", "PositiveDel4_1", "PositiveDel4_2", "PositiveDel5_0", "PositiveDel5_1", "PositiveDel5_2"],
    ["PositiveDel6_0", "PositiveDel6_1", "PositiveDel6_2", "PositiveDel7_0", "PositiveDel7_1", "PositiveDel7_2", "PositiveDel8_0", "PositiveDel8_1", "PositiveDel8_2"],
    ["PositiveDel9_0", "PositiveDel9_1", "PositiveDel9_2", "PositiveDel10_0", "PositiveDel10_1", "PositiveDel10_2", "PositiveDel11_0", "PositiveDel11_1", "PositiveDel11_2"],
    ["PositiveDel12_0", "PositiveDel12_1", "PositiveDel12_2", "PositiveDel13_0", "PositiveDel13_1", "PositiveDel13_2", "PositiveDel14_0", "PositiveDel14_1", "PositiveDel14_2"],
    ["PositiveExclusion177"],
    ["PositiveObstruction177"],
]
MAXIMUM_GROUPS = [
    ["MaxProfile", "MaxPlan"],
    ["MaxCaps", "MaxVectors", "MaxTail"],
    ["MaxColumns", "MaxStay"],
    ["MaxRows"], ["MaxBound"], ["MaxScreen"], ["MaxSchedule"], ["MaxRates"],
    ["MaxRegions"], ["MaxLookup"], ["MaxValid"],
    ["SpectrumFixed"],
    [f"MaxBlock{k:02d}_177" for k in range(1, 41)],
    ["MaxAttained"],
    [f"MaxVec{k:02d}" for k in range(14)],
    [f"MaxTag{k}_0" for k in range(53)],
    [f"MaxStay{k}_0" for k in range(53)],
    ["MaxCertificates"], ["Maximum177"],
    ["SpectrumAttach", "SpectrumGrid"], ["SpectrumHosts"], ["SpectrumLive"],
    ["SpectrumCuts"], ["SpectrumInterval"],
    [f"SpectrumZero{k:02d}" for k in range(1, 10)],
    ["SpectrumEnds"], ["Spectrum177"],
]
Z_GROUPS = [
    ["ZProfile177", "ZPrices"],
    ["ZInterval177", "ZGrid177", "ZTrial", "ZDual", "ZGenerator"],
    [f"ZBlock{k:02d}_177" for k in range(1, 32)],
    ["ZEnds177"], ["Z177"],
]
SECOND_GROUPS = [
    ["SecondProfile177", "SecondPlans", "SecondVector"],
    ["SecondInterval", "SecondTrial", "SecondBand", "SecondPrices"],
    ["SecondFee", "SecondDual", "SecondGenerator", "SecondBridge"],
    ["SecondScreen", *[f"SecondSigned{k}" for k in range(3)]],
    ["SecondQuotes", *[f"SecondColumns{k:02d}" for k in range(11)]],
    ["SecondGrid177", "SecondExclusions"],
    [f"SecondBlock{k:02d}_177" for k in range(1, 62)],
    ["SecondEnds177"], ["Second177"],
]
THIRD_GROUPS = [
    ["ThirdProfile177", "ThirdPlans", "ThirdVector", "ThirdBounds177"],
    ["ThirdInterval", "ThirdTrial", "ThirdBand", "ThirdPrices", "ThirdGrid177"],
    ["ThirdRanges177", "ThirdFee", "ThirdDual", "ThirdGenerator", "ThirdBridge"],
    ["ThirdScreen", *[f"ThirdSigned{k}" for k in range(17)]],
    ["ThirdQuotes", *[f"ThirdColumns{k:02d}" for k in range(65)]],
    ["ThirdExclusions", *[f"ThirdBlock{k:02d}_177" for k in range(1, 57)]],
    ["ThirdEnds177"], ["Third177"],
]
THIRD_BLOCKS = [
    (2, 3), (5, 11), (13, 14), (15, 16), (17, 18), (22, 23), (24, 25), (29, 30),
    (31, 32), (33, 37), (38, 40), (44, 45), (46, 51), (72, 73), (74, 75), (76, 81),
    (82, 83), (84, 85), (86, 87), (89, 90), (91, 92), (93, 94), (96, 97), (98, 99),
    (100, 102), (103, 104), (105, 108), (109, 110), (113, 114), (118,), (1, 4), (6, 7),
    (8, 9), (12, 19), (20, 21), (26, 27), (34, 35), (39, 41), (42, 43), (47, 48),
    (49, 52), (53, 54), (55, 57), (58, 59), (60, 62), (63, 64), (66, 67), (69, 70),
    (77, 78), (79, 88), (95, 101), (106, 111), (115, 116), (117, 119), (120, 121), (122,),
]
FOURTH_GROUPS = [
    ["FourthProfile177", "FourthPlans", "FourthVector", "FourthBounds177"],
    ["FourthInterval", "FourthTrial", "FourthBand", "FourthPrices", "FourthGrid177"],
    ["FourthRanges177", "FourthGap", "FourthFee", "FourthDual", "FourthGenerator", "FourthBridge"],
    ["FourthScreen", *[f"FourthSigned{k}" for k in range(35)]],
    ["FourthQuotes", *[f"FourthColumns{k:02d}" for k in range(137)]],
    ["FourthReduce", *[f"FourthBlock{k:02d}_177" for k in range(1, 56)]],
    ["FourthExclusions", "FourthEnds177"], ["Fourth177"],
]
FOURTH_BLOCKS = [
    (1, 2), (3, 4), (5, 6), (7, 8), (9, 11), (12, 13), (14, 15), (16, 17),
    (19, 20), (21, 22), (23, 24), (26, 27), (29, 30), (31, 32), (33, 34), (35, 37),
    (38, 39), (40, 41), (42, 43), (44, 45), (46, 47), (48, 49), (51, 52), (53, 54),
    (55, 57), (58, 59), (60, 62), (63, 64), (66, 67), (69, 70), (72, 74), (75, 76),
    (77, 78), (79, 81), (82, 83), (84, 85), (86, 89), (90, 91), (93, 94), (95, 96),
    (97, 98), (99, 100), (101, 102), (103, 104), (105, 106), (108, 109), (110, 111), (113, 114),
    (115, 117), (118, 120), (121, 122), (18, 25), (73, 87), (88, 92), (119,),
]
FIFTH_GROUPS = [
    ["FifthProfile177"],
    ["FifthInterval", "FifthTrial", "FifthBand", "FifthPrices"],
    ["FifthRanges177", "FifthPartition", "FifthContacts", "FifthDual", "FifthGenerator", "FifthBridge"],
    ["FifthDiagnostics177", *[f"FifthBlock{k:02d}_177" for k in range(1, 56)]],
    ["FifthEnds177"], ["Fifth177"],
]
FIFTH_BLOCKS = [
    (1, 2), (3, 4), (5, 6), (7, 8), (9, 11), (12, 13), (14, 15), (16, 17),
    (18, 19), (20, 21), (22, 23), (24, 25), (26, 27), (29, 30), (31, 32), (33, 34),
    (35, 37), (38, 39), (40, 41), (42, 43), (44, 45), (46, 47), (48, 49), (51, 52),
    (53, 54), (55, 57), (58, 59), (60, 62), (63, 64), (66, 67), (69, 70), (72, 73),
    (74, 75), (76, 77), (78, 79), (81, 82), (83, 84), (85, 86), (87, 88), (89, 90),
    (91, 92), (93, 94), (95, 96), (97, 98), (99, 100), (101, 102), (103, 104), (105, 106),
    (108, 109), (110, 111), (113, 114), (115, 117), (118, 119), (120, 121), (122,),
]
SIXTH_GROUPS = [
    ["SixthProfile177", "SixthBounds177", "SixthPlans", "SixthVector", "ImmediateLoss"],
    ["SixthTrial", "SixthBand", "SixthInterval", "SixthPrices", "SixthGrid177", "ImmediateProjection"],
    ["SixthGap", "SixthBridge", "SixthGenerator", "SixthContacts", "SixthDual", "SixthFee",
     "SixthRanges177", "ImmediateFee"],
    ["SixthScreen", "ImmediateBridge", "Immediate177", "ImmediateFourth", "ImmediateFifth"],
    ["SixthQuotes", *[f"SixthBlock{k:02d}_177" for k in range(1, 55)]],
    [f"SixthColumns{k:02d}" for k in range(57)],
    [f"SixthSigned{k}" for k in range(15)],
    ["SixthReduce", "SixthEnds177"],
    ["SixthExclusions", "ImmediateSixth"],
    ["Sixth177"],
]
SIXTH_BLOCKS = [
    (1, 2), (3, 4), (5, 6), (9, 11), (12, 13), (14, 15), (16, 17), (18, 21),
    (22, 23), (24, 25), (26, 27), (29, 30), (31, 32), (33, 34), (35, 37), (38, 39),
    (40, 41), (43, 44), (45, 46), (47, 49), (51, 52), (57, 69), (70, 72), (73, 74),
    (75, 76), (77, 78), (79, 81), (82, 83), (84, 85), (86, 87), (88, 89), (90, 91),
    (92, 93), (94, 96), (97, 98), (99, 100), (101, 102), (103, 104), (105, 106), (108, 109),
    (110, 111), (113, 114), (115, 117), (7, 8), (19, 42), (48, 53), (54, 55), (58, 59),
    (60, 62), (63, 64), (66, 67), (95, 118), (119, 120), (121,),
]
SORTED_GROUPS = [
    ["SortedProfile177", "SortedBounds177"],
    ["SortedInterval", "SortedPlan", "SortedGrid177", "SortedBridge"],
    ["SortedTags", "SortedRanges177", *[f"SortedBlock{k:02d}_177" for k in range(1, 25)]],
    ["SortedVector", "SortedEnds177"],
    ["SortedBand"],
    ["SortedDebit"],
    ["SortedFee"],
    ["SortedScreen"],
    ["SortedQuotes"],
    ["SortedCatalog", *[f"SortedRate{k:03d}" for k in range(236)]],
    [*[f"SortedCertificate{k:02d}" for k in range(40)], *[f"SortedSchedule{k:02d}" for k in range(22)]],
    ["SortedDecision"],
    ["SortedExclusions"],
    ["Sorted177"],
]
SORTED_BLOCKS = [
    (2, 3), (4, 5), (6, 12), (13, 16), (29, 31), (32, 33), (38, 39), (1, 11),
    (14, 15), (21, 22), (23, 24), (30, 37), (40, 41), (44, 45), (46, 47), (51, 52),
    (53, 57), (62, 72), (73, 81), (82, 83), (89, 90), (96, 102), (7, 58), (91, 97),
]
SORTED_BRANCHES = [i for i in range(1, 123) if i not in (10, 20, 28, 36, 50, 56, 61, 65, 68, 71, 80, 107, 112, 116, 122)]
FRONTIER_GROUPS = [
    ["FrontierPlan"],
    ["FrontierVectors", "FrontierOff", "FrontierLoss", "FrontierLower"],
    ["FrontierColumns", "FrontierStay", "FrontierPayment", "FrontierTerminal"],
    ["FrontierRows", "FrontierTag", "FrontierProfile"],
    ["FrontierCertificate", "FrontierUpper"],
    ["FrontierDual", "FrontierGraph"],
    ["Frontier177"],
]
CAPPED_CORE = ["CappedFit177", "CappedSuffix", "CappedCuts177", "CappedRows177",
               "CappedLower177", "CappedGate177", "CappedColumns177", "CappedTable177", "CappedSelector177"]
CAPPED_BATCHES = [f"Batch177_{i}" for i in range(28)]
CAPPED_BANDS = [f"Band177_{i}" for i in range(20)]
CAPPED_MODULES = ["Tables177", *CAPPED_BATCHES, *CAPPED_BANDS, "Certified177", "All177"]
CAPPED_GROUPS = [[m] for m in CAPPED_CORE] + [
    ["Tables177"], CAPPED_BATCHES + CAPPED_BANDS, ["Certified177"], ["All177"], ["Endpoint177"]]
REACH_CORE = ["TwentyReach", "ReachEnergy", "ReachFit176", "ReachCuts176", "ReachRows176",
              "ReachBalance176", "ReachLower176", "ReachGate176", "ReachColumns176",
              "ReachTable176", "ReachSelector176", "Endpoint176"]
REACH_AXES = ["ReachCol"+k for k in ("inactive", "active", "paths", "loss", "ex",
                                    "step0", "step1", "step2")]
REACH_BATCHES = [f"Batch176_{i}" for i in range(30)]
REACH_BANDS = [f"Band176_{i}" for i in range(20)]
REACH_MODULES = [*REACH_AXES, "Tables176", *REACH_BATCHES, *REACH_BANDS, "Certified176", "All176"]
REACH_GROUPS = [["TwentyReach", "ReachEnergy"], REACH_AXES + ["ReachFit176"],
                ["ReachCuts176", "ReachRows176", "ReachColumns176"],
                ["ReachBalance176", "ReachTable176"], ["ReachLower176", "ReachSelector176", "Tables176"],
                ["ReachGate176"] + REACH_BATCHES + REACH_BANDS,
                ["Certified176"], ["All176"], ["Endpoint176"]]
PRIORITY_CORE = ["Priority"+k+"175" for k in (
    "Run", "Peak", "Energy", "Credit", "Terminal", "Fit", "Cuts", "Rows", "Balance",
    "Lower", "Gate", "Columns", "Table", "Selector")] + ["Endpoint175"]
PRIORITY_AXES = ["PriorityCol"+k for k in ("bare", "now0", "now1", "start0", "start1")]
PRIORITY_BATCHES = [f"Batch175_{i}" for i in range(15)]
PRIORITY_BANDS = [f"Band175_{i}" for i in range(20)]
PRIORITY_MODULES = [*PRIORITY_AXES, "Tables175", *PRIORITY_BATCHES, *PRIORITY_BANDS,
                    "Certified175", "All175"]
PRIORITY_GROUPS = [
    PRIORITY_AXES + ["PriorityRun175", "PriorityFit175"],
    ["PriorityColumns175", "PriorityPeak175", "PriorityEnergy175", "PriorityCredit175"],
    ["PriorityTable175", "PriorityCuts175", "PriorityRows175", "PriorityTerminal175"],
    ["PriorityBalance175", "PrioritySelector175", "Tables175"],
    ["PriorityLower175"] + PRIORITY_BATCHES + PRIORITY_BANDS,
    ["PriorityGate175", "Certified175"], ["All175"], ["Endpoint175"]]
DOWN_CORE = ["Down"+k+"174" for k in (
    "Run", "Fit", "Contact", "Rows", "Lower", "Gate", "Columns", "Table", "Selector")] + ["Endpoint174"]
DOWN_AXES = ["DownColactive", "DownColinactive"]
DOWN_BATCHES = [f"Batch174_{i}" for i in range(35)]
DOWN_BANDS = [f"Band174_{i}" for i in range(20)]
DOWN_MODULES = [*DOWN_AXES, "Tables174", *DOWN_BATCHES, *DOWN_BANDS, "Certified174", "All174"]
DOWN_GROUPS = [
    ["DownRun174", "DownFit174"], DOWN_AXES + ["DownContact174", "DownRows174"],
    ["DownColumns174", "DownLower174"], ["DownGate174", "DownTable174"],
    ["Tables174", "DownSelector174"], DOWN_BATCHES + DOWN_BANDS,
    ["Certified174"], ["All174"], ["Endpoint174"]]
NESTED = ROOT / "nested"
NESTED_COLS = ["NestedCol" + key for key in (
    "now0 now1 now2 start0 start1 start2 onroom onH off21 offholes "
    "offX12 offX16 offX18 offX19 offX20 onX0 onX4 onX6 onX8 onX10 onX12").split()]
NESTED_LIMITS = [f"NestedColbound{s}" for s in range(25, 36)]
NESTED_CHILD = [f"Child173_{k}" for k in range(1, 28)]
NESTED_LINES = [f"Lines173_{i}" for i in (1, 10, 19)]
NESTED_WALKS = ["Duo", "Trio"]
NESTED_BATCHES = {
    "Duo": [4]*58 + [2],
    "Trio": [4]*21 + [2, 7, 6, 5, 2, 8, 8, 2] + [8]*9 + [5] + [8]*7 + [4] + [8]*4 + [4, 6],
}


def both(*labels):
    return [walk+key+"173" for walk in NESTED_WALKS for key in labels]


def pieces():
    for walk, sizes in NESTED_BATCHES.items():
        a = 0
        for j, count in enumerate(sizes):
            yield f"{walk}Batch173_{j}", {f"valid{i}" for i in range(a, a+count)}
            a += count
        lo, top, step = (44, 174, 8) if walk == "Duo" else (20, 44, 2)
        for j, start in enumerate(range(lo, top, step)):
            yield f"{walk}Band173_{j}", {f"support{s}" for s in range(start, min(start+step, top))}


NESTED_PARTS = dict(pieces())
NESTED_GROUPS = [
    NESTED_COLS + ["NestedContact", "NestedGraph", "TripleFit173", "TripleRun173"],
    ["NestedFull", "NestedLoss", "NestedRamsey", "TripleCredit173", "TripleEnergy173", "TriplePeak173"],
    ["NestedChild", "NestedPivot", "TripleCuts173", "TripleRows173"],
    ["NestedBound", "NestedLink", "TripleBalance173"],
    ["NestedActive", "NestedCheck", "TripleLast173"],
    NESTED_CHILD + ["NestedExterior", "NestedLine"],
    NESTED_LINES + ["NestedRetain"], ["NestedRate", "NestedTwenty"],
    ["NestedCore"], ["NestedVolume"], ["NestedEqual"], ["NestedLimit"],
    NESTED_LIMITS + ["NestedState"], ["NestedOffer", "NestedRegions"],
    both("Fit") + ["NestedVector"], both("Rows", "Terminal") + ["NestedTest"],
    both("Columns", "Lower"), both("Gate", "Table"), both("Selector", "Tables"),
    list(NESTED_PARTS), both("Certified"), both("All"), ["Endpoint173"]]
NESTED_MODULES = (NESTED_COLS + NESTED_LIMITS + NESTED_CHILD + NESTED_LINES
                  + both("Tables", "Certified", "All") + list(NESTED_PARTS))
NESTED_CORE = [m for group in NESTED_GROUPS for m in group if m not in NESTED_MODULES]
NESTED_DATA = NESTED_COLS + NESTED_LIMITS + both("Tables", "Fit") + ["TripleFit173"]
NESTED_REPORTS = {
    **NESTED_PARTS,
    **{f"Child173_{i}": {f"valid{i}"} for i in range(1, 28)},
    **{f"Lines173_{i}": {f"line{k}" for k in range(i, i+9)} for i in (1, 10, 19)},
    "DuoAll173": {"covered173"},
    "DuoCertified173": {"certified"},
    "DuoColumns173": {"liveTest_ok"},
    "DuoGate173": {"comparison173", "funding", "no_cap21_of_covered", "no_colourable173", "terminal", "upper"},
    "DuoLower173": {"lower"},
    "DuoRows173": {"charge_bound"},
    "DuoSelector173": {"bandSound", "hit", "row"},
    "DuoTable173": {"sound"},
    "DuoTerminal173": {"terminalBy"},
    "Endpoint173": {"covered173", "limiting173", "no_cap21_173", "no_cap21_of_173_le", "safe22", "twenty_two"},
    "NestedActive": {"active_cost"},
    "NestedBound": {"comparison"},
    "NestedCheck": {"checked"},
    "NestedChild": {"child_bound"},
    "NestedContact": {"contacts", "deficit_bound"},
    "NestedCore": {"full_core"},
    "NestedEqual": {"equal_bound"},
    "NestedExterior": {"outside_cost"},
    "NestedFull": {"room"},
    "NestedGraph": {"reduce"},
    "NestedLimit": {"row_limit"},
    "NestedLine": {"of_cost"},
    "NestedLink": {"removed_link"},
    "NestedLoss": {"lost_sum", "reverse_charge"},
    "NestedOffer": {"extra_le"},
    "NestedPivot": {"cap_kept", "kept_cost"},
    "NestedRamsey": {"retain"},
    "NestedRate": {"rate_ok"},
    "NestedRegions": {"region_sound"},
    "NestedRetain": {"small_bound"},
    "NestedState": {"honest"},
    "NestedTest": {"degreeTest_ok", "off_ok"},
    "NestedTwenty": {"full_twenty", "through"},
    "NestedVector": {"onTerm", "portions"},
    "NestedVolume": {"large_volume"},
    "TrioAll173": {"covered173"},
    "TrioCertified173": {"certified"},
    "TrioColumns173": {"liveTest_ok"},
    "TrioGate173": {"comparison173", "funding", "no_cap21_of_covered", "no_colourable173", "terminal", "upper"},
    "TrioLower173": {"lower"},
    "TrioRows173": {"charge_bound"},
    "TrioSelector173": {"bandSound", "hit", "row"},
    "TrioTable173": {"sound"},
    "TrioTerminal173": {"terminalBy"},
    "TripleBalance173": {"sum_charge"},
    "TripleCredit173": {"bareCrossing", "sevenBound", "splitCredit"},
    "TripleCuts173": {"cuts_bound"},
    "TripleEnergy173": {"suffix", "threshold"},
    "TripleLast173": {"exactPeak", "maxRun"},
    "TriplePeak173": {"labels179", "peak173"},
    "TripleRows173": {"charge_bound"},
    "TripleRun173": {"bill", "buildRun", "threshold"},
}

HANDWRITTEN = NESTED_CORE + DOWN_CORE + PRIORITY_CORE + REACH_CORE + CAPPED_CORE + ["Endpoint177"] + CORE + END + PAIR_CORE + [
    "Endpoint178", "Obstruction177", "LiveObstruction177", "IntrinsicObstruction177", "ClientObstruction177",
    "LinkObstruction177", "IncidenceObstruction177", "ExcessObstruction177", "ExcessBarrier177",
    "ComponentDual", "ComponentObstruction177", "InitialDual", "ExitObstruction177",
    "FiveDual", "FiveObstruction177", "NineDual", "NineObstruction177",
    "StageDual", "StageObstruction177", "SplitDual", "Split177", "SplitObstruction177", "Delayed177",
    "LayerDual", "Layers177", "LayerBands177", "LayerObstruction177", "LayerDiagnostics177",
    "SharedDual", "SharedDiagnostics177", "SharedCorner", "SharedCorners177", "SharedObstruction177"] + [
        m for group in FORK_GROUPS + FIRST_GROUPS + FRINGE_GROUPS + EIGHT_GROUPS + BARE_GROUPS + POSITIVE_GROUPS + MAXIMUM_GROUPS + Z_GROUPS + SECOND_GROUPS + THIRD_GROUPS + FOURTH_GROUPS + FIFTH_GROUPS + SIXTH_GROUPS + SORTED_GROUPS + FRONTIER_GROUPS for m in group]
HANDWRITTEN.remove("NineTens")  # Staged from WitnessOrder at build time.
DIRECTIONS = [f"Dir179_{i}" for i in range(1, 53)]
SUPPORTS = [f"Support179_{s}" for s in range(20, 180)]
REPORTS = {
    **NESTED_REPORTS,
    "DownColumns174": {"liveTest_ok", "degreeTest_ok"},
    "DownContact174": {"contacts", "deficit_bound"},
    "DownGate174": {"comparison174", "no_colourable174", "terminal", "funding", "upper", "no_cap21_of_covered"},
    "DownLower174": {"lower"},
    "DownRows174": {"charge_bound"},
    "DownRun174": {"maxRun", "exactPeak"},
    "DownSelector174": {"hit", "row", "bandSound"},
    "DownTable174": {"sound"},
    "Endpoint174": {"limiting174", "safe22", "covered174", "no_cap21_174", "no_cap21_of_174_le", "twenty_two"},
    **{m: {f"valid{j}" for j in range(3*i, 3*i+3)} for i, m in enumerate(DOWN_BATCHES)},
    **{m: {f"support{s}" for s in range(20+8*i, min(175, 28+8*i))} for i, m in enumerate(DOWN_BANDS)},
    "Certified174": {"certified"},
    "All174": {"covered174"},
    "PriorityRun175": {"buildRun", "bill", "threshold"},
    "PriorityEnergy175": {"suffix", "threshold"},
    "PriorityPeak175": {"labels179", "peak175"},
    "PriorityCredit175": {"bareCrossing", "sevenBound", "splitCredit"},
    "PriorityTerminal175": {"priorityTerminalBy"},
    "PriorityCuts175": {"cuts_bound"},
    "PriorityRows175": {"charge_bound"},
    "PriorityBalance175": {"sum_charge"},
    "PriorityLower175": {"lower"},
    "PriorityGate175": {"comparison175", "no_colourable175", "terminal", "funding", "upper", "no_cap21_of_covered"},
    "PriorityColumns175": {"liveTest_ok", "degreeTest_ok"},
    "PriorityTable175": {"sound"},
    "PrioritySelector175": {"hit", "row", "bandSound"},
    **{m: {f"valid{j}" for j in range(3*i, 3*i+3)} for i, m in enumerate(PRIORITY_BATCHES)},
    **{m: {f"support{s}" for s in range(20+8*i, min(176, 28+8*i))} for i, m in enumerate(PRIORITY_BANDS)},
    "Certified175": {"certified"},
    "All175": {"covered175"},
    "Endpoint175": {"limiting175", "safe22", "covered175", "no_cap21_175", "no_cap21_of_175_le", "twenty_two"},
    "TwentyReach": {"twenty"},
    "ReachEnergy": {"suffix", "threshold"},
    "ReachCuts176": {"cuts_bound"},
    "ReachRows176": {"charge_bound"},
    "ReachBalance176": {"sum_charge"},
    "ReachLower176": {"lower"},
    "ReachGate176": {"comparison176", "no_colourable176", "terminal", "funding", "upper", "no_cap21_of_covered"},
    "ReachColumns176": {"liveTest_ok", "degreeTest_ok"},
    "ReachTable176": {"sound"},
    "ReachSelector176": {"hit", "row", "bandSound"},
    **{m: {f"valid{j}" for j in range(3*i, 3*i+3)} for i, m in enumerate(REACH_BATCHES)},
    **{m: {f"support{s}" for s in range(20+8*i, min(177, 28+8*i))} for i, m in enumerate(REACH_BANDS)},
    "Certified176": {"certified"},
    "All176": {"covered176"},
    "Endpoint176": {"limiting176", "safe22", "covered176", "no_cap21_176", "no_cap21_of_176_le", "twenty_two"},
    "CappedSuffix": {"suffix", "threshold"},
    "CappedCuts177": {"cuts_bound"},
    "CappedRows177": {"charge_bound", "sum_charge"},
    "CappedLower177": {"lower"},
    "CappedGate177": {"comparison177", "no_colourable177", "terminal", "upper", "no_cap21_of_covered"},
    "CappedColumns177": {"liveTest_ok", "degreeTest_ok"},
    "CappedTable177": {"sound"},
    "CappedSelector177": {"hit", "row", "bandSound"},
    **{m: {f"valid{j}" for j in range(4*i, 4*i+4)} for i, m in enumerate(CAPPED_BATCHES)},
    **{m: {f"support{s}" for s in range(20+8*i, min(178, 28+8*i))} for i, m in enumerate(CAPPED_BANDS)},
    "Certified177": {"certified"},
    "All177": {"covered177"},
    "Endpoint177": {"central177", "limiting177", "safe22", "covered177",
                    "no_cap21_177", "no_cap21_of_177_le", "twenty_two"},
    "Dual21": {"priced_lower", "obstruction"},
    "PairedModel": {"fund"},
    "PairedGenerator": {"pairPrice", "sound"},
    "PairedTerminal": {"sideDegrees", "terminalBy", "terminal"},
    "PairedBridge": {"model162_eq", "child162", "child", "fits178_iff", "transfer178"},
    "Seven177": {"sevenProfile177", "totals177", "sides177"},
    "PairedRows": {"translate", "host_row", "live_row", "row_upper"},
    "LiveModel": {"limits", "payment", "lift"},
    "LiveGenerator": {"in_states", "cost_bound", "sound"},
    "LiveTrial": {"remaining", "valid_record", "budget_record"},
    "LiveProfiles": {"necessary"},
    "LiveTerminal": {"terminalRule", "terminal"},
    "Live177": {"pinnedCounts", "pinnedFails", "witness177", "data177"},
    "LiveDual": {"hostLower", "obstructionHost", "obstructionBy", "obstruction"},
    "LiveDensity": {"top", "witness_twenty", "density"},
    "LiveTens": {"four", "contact"},
    "IntrinsicPrices": {"extra_payment", "lift", "sound"},
    "IntrinsicTerminal": {"links", "cuts_record", "strong_record", "terminal"},
    "Intrinsic177": {"rejectsLive177", "sharpWitness177", "sharpData177"},
    "IntrinsicObstruction177": {"sharp_payment", "sharpObstruction", "intrinsicObstruction177",
                               "intrinsicRejects177", "intrinsicNotCovered177", "intrinsicCovered178"},
    "EffectiveClients": {"client_bound"},
    "LiveClients": {"witness_transfer", "witness_clients", "small_clients", "histogram", "clients_cut"},
    "ClientPrices": {"lift", "sound"},
    "ClientTerminal": {"record", "extend_paid", "client_record", "strong_record", "terminal"},
    "Client177": {"rejectsSharp177", "clientWitness177", "clientData177",
                  "slackWitness177", "slackData177"},
    "ClientObstruction177": {"extend_profile", "client_payment", "clientObstruction",
                             "clientObstruction177",
                             "clientRejects177", "clientNotCovered177", "clientCovered178"},
    "LinkCensus": {"census"},
    "FourTenLink": {"link_exclusion", "four_no_eight", "link_bound"},
    "LiveLink": {"small_link", "link_cut"},
    "LinkPrices": {"lift", "sound"},
    "LinkTerminal": {"link_record", "strong_record", "terminal"},
    "Link177": {"rejectsClients177", "linkWitness177", "linkData177", "linkSlackWitness177",
                "linkSlackData177", "integralLive177"},
    "LinkObstruction177": {"link_payment", "linkObstruction", "linkObstruction177", "linkRejects177",
                           "linkNotCovered177", "linkCovered178"},
    "NineTens": {"nine_loss", "nine_tens"},
    "TenIncidence": {"nine_tens", "incidence", "incidence_eighty"},
    "LiveIncidence": {"small_incidence", "incidence_floor", "incidence_cut"},
    "EightPair": {"independent_masks", "eight_pair"},
    "SharpIncidence": {"incidence_eighty_two", "sharp_small", "sharp_incidence_cut"},
    "IncidencePrices": {"lift", "sound"},
    "IncidenceTerminal": {"incidence_record", "strong_record", "terminal"},
    "Incidence177": {"rejectsLinks177", "incidenceWitness177", "incidenceData177",
                     "rejectsIncidence177", "incidenceSlackWitness177", "incidenceSlackData177",
                     "incidenceSixWitness177", "incidenceSixData177", "incidenceIntegralLive177",
                     "incidenceBoth177"},
    "IncidenceObstruction177": {"incidence_payment", "incidenceObstruction", "incidenceObstruction177",
                                "incidenceRejects177", "incidenceNotCovered177", "incidenceCovered178"},
    "TenLights": {"ten_retained", "ten_three_lights"},
    "LightDensity": {"light_capacity", "light_excess", "twenty_excess", "excess_cut"},
    "ExcessPrices": {"lift", "sound"},
    "ExcessTerminal": {"excess_record", "strong_record", "terminal"},
    "Excess177": {"rejectsIncidences177", "excessBoth177"} | {
        f"excess{variant}{check}177" for variant in ("", "Six", "Slack", "Next", "High")
        for check in ("Witness", "Data", "IntegralLive")
    },
    "ExcessObstruction177": {"excess_payment", "excessObstruction", "excessObstruction177",
                             "excessRejects177", "excessNotCovered177", "excessCovered178"},
    "ExcessBarrier177": {"payLinesAtHigh", "highCoordinates177", "payLines177", "excessBarrier177"},
    "HostRule": {"host"},
    "HostGenerator": {"sound"},
    "TwoExit": {"two_exit"},
    "ExtraEdges": {"full_eight", "two_thirds", "no_matching"},
    "FourExits": {"no_confined", "four_exits"},
    "FourBound": {"four_bound", "three_bound"},
    "InitialLink": {"three_live_endpoints", "live_endpoint_capacity", "three_endpoints", "endpoint_capacity"},
    "LinkLayers": {"endpoint_layer"},
    "InitialBound": {"initial_link_bound"},
    "InitialPrices": {"credit", "lift", "sound"},
    "InitialTerminal": {"initial_record", "cross_record", "funding", "terminal"},
    "InitialProfiles": {"exitsAudit177", "exitsRejects177"},
    "Exits177": {"outsideIntegralLive177", "outsideWitness177", "outsideData177",
                 "endpointSixIntegralLive177", "endpointSixWitness177", "endpointSixData177",
                 "exitWitness177", "exitData177", "exitSixIntegralLive177", "exitSixWitness177",
                 "exitSixData177", "exitSteps177", "exitMinima177"},
    "InitialDual": {"cross_payment", "exits_payment", "exitsBy", "exitsObstruction"},
    "ExitObstruction177": {"exitObstruction177", "exitRejects177", "exitNotCovered177", "exitCovered178"},
    "CrossingShape": {"no_three"},
    "CrossingPath": {"classify"},
    "ChainColour": {"extend_chain", "triangles"},
    "ChainReduction": {"reducible", "impossible"},
    "FiveExits": {"witness_five", "five_exits"},
    "FiveBound": {"layer_bound_five", "five_bound"},
    "FivePrices": {"credit", "lift", "sound"},
    "FiveTerminal": {"cross_record", "funding", "terminal"},
    "FiveProfiles": {"fiveAudit177", "fiveRejects177"},
    "Five177": {"fiveWitness177", "fiveData177", "fiveSixIntegralLive177", "fiveSixWitness177",
                "fiveSixData177", "fiveMinima177", "fiveSensitivity177", "throughNine177"},
    "FiveDual": {"five_payment", "fivePaid", "fiveObstruction"},
    "FiveObstruction177": {"fiveObstruction177", "fiveRejects177", "fiveNotCovered177", "fiveCovered178"},
    "EarlierLoss": {"telescope", "stock_drop", "earlier_loss"},
    "FutureContacts": {"pending_drop", "future_contacts"},
    "LiveCharge": {"confined_charge", "live_charge", "live_crossings"},
    "SurvivorBound": {"layer_price", "survivor_bound", "survivor_bound_two"},
    "NinePrices": {"credit", "lift", "sound"},
    "NineTrial": {"selected_rows", "survivor_selection", "survivor_rows", "survivor_record"},
    "NineTerminal": {"funding", "terminal"},
    "NineProfiles": {"nineAudit177", "nineRejects177"},
    "Nine177": {"nineWitness177", "nineData177", "nineSixIntegralLive177", "nineSixWitness177",
                "nineSixData177", "nineFifthsIntegralLive177", "nineFifthsWitness177", "nineFifthsData177",
                "nineMinima177"},
    "NineDual": {"nine_payment", "ninePaid", "nineObstruction"},
    "NineObstruction177": {"nineBoth177", "nineObstruction177", "nineRejects177", "nineNotCovered177",
                           "nineCovered178"},
    "StageBound": {"stage_endpoints", "survivor_link_bound"},
    "StagePrices": {"minimum_gain", "credit", "lift", "sound"},
    "StageTerminal": {"stage_record", "funding", "terminal"},
    "StageProfiles": {"stageAudit177", "stageRejects177"},
    "Stage177": {"stageWitness177", "stageData177", "stageIntegralLive177", "stageWideWitness177",
                 "stageWideData177", "stageWideIntegralLive177", "stageSupply177"},
    "StageDual": {"stage_payment", "stagePaid", "stageObstruction"},
    "StageObstruction177": {"stageBoth177", "stageObstruction177", "stageRejects177", "stageNotCovered177",
                            "stageCovered178"},
    "LayerCount": {"count_step", "count_contracts", "light_contracts"},
    "SplitPrices": {"dichotomy", "branch", "credit", "lift", "sound"},
    "SplitTrial": {"same_set", "split_record", "funding"},
    "SplitTerminal": {"select", "terminal"},
    "SplitProfiles": {"all", "splitAudit177", "splitRejects177"},
    "SplitDual": {"split_payment", "splitPaid", "splitObstruction"},
    "Split177": {"splitWitness177", "splitBoth177", "splitData177", "splitIntegralLive177",
                 "splitWideWitness177", "splitWideBoth177", "splitWideData177", "splitWideIntegralLive177",
                 "splitFiveWitness177", "splitFiveBoth177", "splitFiveData177"},
    "SplitObstruction177": {"integerCounts177", "splitObstruction177", "splitFew177", "splitMany177",
                            "splitRejects177", "splitNotCovered177", "splitCovered178"},
    "LayerProjection": {"projection_iff", "layerCount_mono"},
    "LayerPrices": {"mem_branches", "branch", "credit", "lift", "sound", "checkCell_sound"},
    "LayerTrial": {"nested", "coupled", "off", "layer_record", "funding"},
    "LayerTerminal": {"select", "terminal"},
    "LayerSize": {"layer_size", "layer_difference", "size_record"},
    "LayerProfiles": {"all", "balance"},
    "LayerDual": {"layer_payment", "layerPaid", "layerObstruction"},
    "Layers177": {"layersWitness177", "layersData177", "nestedWitness177", "nestedData177",
                  "delayWitness177", "delayData177"},
    "LayerBands177": {"bandZeroWitness177", "bandZeroData177", "bandOneWitness177", "bandOneData177",
                      "bandTwoWitness177", "bandTwoData177"},
    "LayerObstruction177": {"nodup_branches", "gridSize177", "layersSmall177", "layersProfile177",
                            "layerObstruction177", "layerRejects177", "layersCell177", "layersCheck177",
                            "layersNotCovered177", "layersCovered178"},
    "LayerDiagnostics177": {"oldBalances177", "oldRejected177", "delayRequired177", "sizeTests177",
                            "sizeBands177"},
    "EightCut": {"witness_eight"},
    "SharedLayers": {"shared_triggers", "trigger_charge", "trigger_step", "trigger_contract"},
    "SharedPrices": {"branch", "credit", "lift", "sound", "checkCell_sound"},
    "SharedTrial": {"intermediate", "shared_record", "funding"},
    "SharedTerminal": {"select", "terminal"},
    "SharedProfiles": {"all"},
    "SharedHull": {"segment", "affine_old", "affine_new", "vertex_max", "fits_vertex"},
    "SharedDual": {"shared_payment", "sharedPaid", "sharedObstruction"},
    "SharedDiagnostics177": {"triggerData177", "sharedRejected177", "nestedDiagonal177"},
    "SharedCorner": {"all"},
    "SharedCorners177": {"corner1_1", "corner1_16", "corner2_18", "corner3_19",
                         "corner13_24", "corner20_27", "corner23_28", "corner28_28"},
    "SharedObstruction177": {"sharedGrid177", "cornerProfile177", "sharedObstruction177",
                             "sharedRejects177", "sharedCell177", "sharedCheck177",
                             "sharedNotCovered177", "sharedCovered178"},
    "OuterCut": {"forced_trigger", "outer_step", "outer_ledger", "outer_bounds"},
    "ForkPrices": {"mem_choices", "pays", "credit", "lift", "inherit_cell", "sound", "checkCell_sound"},
    "ForkProfiles": {"all"},
    "ForkTrial": {"count_supports", "fork_record", "funding"},
    "ForkHull": {"vertex_max", "affine", "fits_vertex"},
    "ForkTerminal": {"terminalWith", "terminalOf", "select", "terminal"},
    "ForkDiagnostics177": {"initial_ceiling", "pinnedMass177", "pinnedOutside177", "pinnedRejected177",
                           "nestedMass177", "nestedRejected177"},
    "ForkDual": {"fork_payment", "forkPaid", "forkFunding", "forkObstruction"},
    "Fork00_177": {"fork00_1_1", "fork00_14_14"},
    "Fork01_177": {"fork01_1_1", "fork01_11_11"},
    "Fork10_177": {"fork10_1_1", "fork10_14_14", "fork10_14_15", "fork10_7_15", "fork10_2_14",
                   "fork10_1_12"},
    "Fork11_177": {"fork11_1_1", "fork11_11_11", "fork11_11_12", "fork11_9_12", "fork11_3_11",
                   "fork11_1_10"},
    "ForkSmall177": {"fringeData177", "fringe34", "fringe44", "bareForkData177", "bareFork33",
                     "bareFork44", "bareFork55"},
    "ForkObstruction177": {"forkGrid177", "forkProfile177", "forkObstruction177", "forkRejects177",
                           "forkCell177", "forkCheck177", "forkNotCovered177", "forkCovered178"},
    "GroupPrice21": {"label_bounds", "group_bound_adjusted", "group_bound179"},
    "FirstProfiles": {"same_iff", "first_present", "firstTest_iff", "initialMax", "all"},
    "FirstPrices": {"pre_upper", "lift", "inherit_cell", "pre_bound"},
    "FirstDiagnostics177": {"firstMass177", "firstRejects177"},
    "FirstProjection": {"score_range", "necessary"},
    "FirstTrial": {"columns_sum", "select", "first_sum"},
    "FirstGenerator": {"mem_row", "sound_columns", "sound", "checkCell_sound"},
    "FirstHull": {"vertex_max", "fits_vertex"},
    "FirstDual": {"obstructionByColumns", "firstObstruction"},
    "FirstBounds177": {"table_shape"},
    "FirstTerminal": {"terminal", "select_graph"},
    "FirstSmall177": {"firstFringe177", "firstBare177", "firstLive177", "firstLiveLabels177",
                      "firstTie177"},
    "First00_177": {"first00_1_1", "first00_10_10"},
    "First01_177": {"first01_1_1", "first01_10_10"},
    "First10_177": {"first10_1_1", "first10_10_10", "first10_4_10", "first10_2_9", "first10_1_8"},
    "First11_177": {"first11_1_1", "first11_10_10", "first11_4_10", "first11_1_9"},
    "FirstObstruction177": {"firstRoots177", "firstCheck177", "firstGrid177", "firstCandidate177",
                            "firstProfile177", "firstObstruction177", "firstCell177",
                            "firstNotCovered177", "firstCovered178"},
    "FirstScreen177": {"screen177", "table_range", "restrict177"},
    "FringeProfiles": {"profile"},
    "FringePrices": {"difference_le", "lift", "inherit_cell"},
    "FringeDiagnostics177": {"firstLive_rejects", "firstFringe_rejects", "firstBare_survives"},
    "FringeDual": {"fringeDifference", "lower", "fringePaid", "fringeObstruction"},
    "FringeTrial": {"count_nonneg", "count_valid", "terminal", "select_graph"},
    "FringeGenerator": {"mem_amounts", "sound", "checkCell_sound"},
    "FringeRepair177": {"swapSides177", "swapLive177", "swapChecks177", "swapProfile177"},
    "FringeBlock01_177": {"block01_ok", "block02_ok", "block03_ok"},
    "FringeBlock02_177": {"block04_ok", "block05_ok", "block06_ok"},
    "FringeBlock03_177": {"block07_ok", "block08_ok", "block09_ok"},
    "FringeBlock04_177": {"block10_ok", "block11_ok", "block12_ok"},
    "FringeBlock05_177": {"block13_ok", "block14_ok", "block15_ok"},
    "FringeBlock06_177": {"block16_ok", "block17_ok", "block18_ok"},
    "FringeBlock07_177": {"block19_ok", "block20_ok", "block21_ok"},
    "FringeBlock08_177": {"block22_ok", "block23_ok", "block24_ok"},
    "FringeBlock09_177": {"block25_ok", "block26_ok", "block27_ok"},
    "FringeBlock10_177": {"block28_ok", "block29_ok", "block30_ok"},
    "FringeBlock11_177": {"block31_ok", "block32_ok", "block33_ok"},
    "FringeObstruction177": {"allBacked177", "fringeHistogram177", "fringeGrid177", "fringeProfile177",
                             "fringeMinimum177", "fringeObstruction177", "fringeCell177",
                             "fringeCheck177", "fringeNotCovered177", "fringeCovered178"},
    "EightProfiles": {"profile", "profile"},
    "EightPrices": {"disjoint", "lift", "inherit_cell"},
    "EightDiagnostics177": {"swapMass177", "swap_rejects"},
    "EightDual": {"eightPaid", "eightFunding", "live", "eightObstruction"},
    "EightTrial": {"mass_nonneg", "count_valid", "terminal", "select_graph"},
    "EightGenerator": {"mem_amounts", "sound", "checkCell_sound"},
    "EightRepair177": {"wholeSides177", "wholeLive177", "wholeChecks177", "wholeProfile177"},
    "EightBlock01_177": {"eightBlock01_data", "eightBlock01_ok", "eightBlock02_data", "eightBlock02_ok",
                         "eightBlock03_data", "eightBlock03_ok"},
    "EightBlock02_177": {"eightBlock04_data", "eightBlock04_ok", "eightBlock05_data", "eightBlock05_ok",
                         "eightBlock06_data", "eightBlock06_ok"},
    "EightBlock03_177": {"eightBlock07_data", "eightBlock07_ok", "eightBlock08_data", "eightBlock08_ok",
                         "eightBlock09_data", "eightBlock09_ok"},
    "EightBlock04_177": {"eightBlock10_data", "eightBlock10_ok", "eightBlock11_data", "eightBlock11_ok",
                         "eightBlock12_data", "eightBlock12_ok"},
    "EightBlock05_177": {"eightBlock13_data", "eightBlock13_ok", "eightBlock14_data", "eightBlock14_ok",
                         "eightBlock15_data", "eightBlock15_ok"},
    "EightBlock06_177": {"eightBlock16_data", "eightBlock16_ok", "eightBlock17_data", "eightBlock17_ok",
                         "eightBlock18_data", "eightBlock18_ok"},
    "EightBlock07_177": {"eightBlock19_data", "eightBlock19_ok", "eightBlock20_data", "eightBlock20_ok",
                         "eightBlock21_data", "eightBlock21_ok"},
    "EightBlock08_177": {"eightBlock22_data", "eightBlock22_ok", "eightBlock23_data", "eightBlock23_ok",
                         "eightBlock24_data", "eightBlock24_ok"},
    "EightBlock09_177": {"eightBlock25_data", "eightBlock25_ok", "eightBlock26_data", "eightBlock26_ok",
                         "eightBlock27_data", "eightBlock27_ok"},
    "EightBlock10_177": {"eightBlock28_data", "eightBlock28_ok", "eightBlock29_data", "eightBlock29_ok",
                         "eightBlock30_data", "eightBlock30_ok"},
    "EightBlock11_177": {"eightBlock31_data", "eightBlock31_ok", "eightBlock32_data", "eightBlock32_ok",
                         "eightBlock33_data", "eightBlock33_ok"},
    "EightBlock12_177": {"eightBlock34_data", "eightBlock34_ok"},
    "EightPlan": {"idleLines"},
    "EightGone": {"deletion"},
    "EightCaps": {"linesOK"},
    "EightOff0_0": {"off_0_0"},
    "EightOff1_0": {"off_1_0"},
    "EightOff2_0": {"off_2_0"},
    "EightOff3_0": {"off_3_0"},
    "EightDel0_0": {"del_0_8"},
    "EightDel0_1": {"del_0_13"},
    "EightDel0_2": {"del_0_18"},
    "EightDel1_0": {"del_1_8"},
    "EightDel1_1": {"del_1_13"},
    "EightDel1_2": {"del_1_18"},
    "EightDel2_0": {"del_2_8"},
    "EightDel2_1": {"del_2_13"},
    "EightDel2_2": {"del_2_18"},
    "EightDel3_0": {"del_3_8"},
    "EightDel3_1": {"del_3_13"},
    "EightDel3_2": {"del_3_18"},
    "EightTag0_0": {"tag_0_8"},
    "EightTag1_0": {"tag_1_8"},
    "EightTag2_0": {"tag_2_8"},
    "EightTag3_0": {"tag_3_8"},
    "EightStay0_0": {"stay_0_8"},
    "EightStay1_0": {"stay_1_8"},
    "EightStay2_0": {"stay_2_8"},
    "EightStay3_0": {"stay_3_8"},
    "EightRows": {"inactive", "transport", "survivor"},
    "EightBound": {"cancel", "zero_rule", "pair", "row"},
    "EightScreen": {"funding", "bound", "interval_bound", "exclusion"},
    "EightExclusion177": {"certified0", "certified1", "certified2", "certified3", "forcedBand177",
                          "noJoint177"},
    "EightObstruction177": {"allEight177", "eightGrid177", "eightProfile177", "eightClassification177",
                            "eightMinimum177", "eightObstruction177", "eightCell177", "eightCheck177",
                            "eightNotCovered177", "eightCovered178"},
    "BareProfiles": {"loss", "sameBareMass", "unique", "profile"},
    "BarePrices": {"lift", "inherit_cell"},
    "BareBlocks177": {"allBare177", "bareProfile177"},
    "BareDual": {"barePaid", "bareFunding", "bareObstruction"},
    "BareTrial": {"count_eq", "record_eq", "count_le", "terminal", "select_graph"},
    "BareGenerator": {"sound", "checkCell_sound"},
    "BareRepair177": {"wholeCrossing177", "whole_rejects", "dryPairs177", "dryLive177", "dryChecks177",
                      "dryProfile177"},
    "BareOne177": {"singleChecks177", "singleProfile177", "singleObstruction177"},
    "BareObstruction177": {"bareClassification177", "bareGrid177", "bareMinimum177",
                           "bareObstruction177", "bareCell177", "bareCheck177", "bareNotCovered177",
                           "bareCovered178"},
    "PositiveProfiles": {"profile"},
    "PositivePlan": {"idleLines"},
    "PositiveCaps": {"linesOK"},
    "PositiveGone": {"deletion"},
    "PositiveBlock01_177": {"positiveBlock01_data", "positiveBlock01_ok", "positiveBlock02_data",
                            "positiveBlock02_ok", "positiveBlock03_data", "positiveBlock03_ok"},
    "PositiveBlock02_177": {"positiveBlock04_data", "positiveBlock04_ok", "positiveBlock05_data",
                            "positiveBlock05_ok", "positiveBlock06_data", "positiveBlock06_ok"},
    "PositiveBlock03_177": {"positiveBlock07_data", "positiveBlock07_ok", "positiveBlock08_data",
                            "positiveBlock08_ok", "positiveBlock09_data", "positiveBlock09_ok"},
    "PositiveBlock04_177": {"positiveBlock10_data", "positiveBlock10_ok", "positiveBlock11_data",
                            "positiveBlock11_ok", "positiveBlock12_data", "positiveBlock12_ok"},
    "PositiveBlock05_177": {"positiveBlock13_data", "positiveBlock13_ok", "positiveBlock14_data",
                            "positiveBlock14_ok", "positiveBlock15_data", "positiveBlock15_ok"},
    "PositiveBlock06_177": {"positiveBlock16_data", "positiveBlock16_ok", "positiveBlock17_data",
                            "positiveBlock17_ok", "positiveBlock18_data", "positiveBlock18_ok"},
    "PositiveBlock07_177": {"positiveBlock19_data", "positiveBlock19_ok", "positiveBlock20_data",
                            "positiveBlock20_ok", "positiveBlock21_data", "positiveBlock21_ok"},
    "PositiveBlock08_177": {"positiveBlock22_data", "positiveBlock22_ok", "positiveBlock23_data",
                            "positiveBlock23_ok", "positiveBlock24_data", "positiveBlock24_ok"},
    "PositiveBlock09_177": {"positiveBlock25_data", "positiveBlock25_ok", "positiveBlock26_data",
                            "positiveBlock26_ok", "positiveBlock27_data", "positiveBlock27_ok"},
    "PositiveBlock10_177": {"positiveBlock28_data", "positiveBlock28_ok", "positiveBlock29_data",
                            "positiveBlock29_ok", "positiveBlock30_data", "positiveBlock30_ok"},
    "PositiveBlock11_177": {"positiveBlock31_data", "positiveBlock31_ok", "positiveBlock32_data",
                            "positiveBlock32_ok", "positiveBlock33_data", "positiveBlock33_ok"},
    "PositiveBlock12_177": {"positiveBlock34_data", "positiveBlock34_ok", "positiveBlock35_data",
                            "positiveBlock35_ok", "positiveBlock36_data", "positiveBlock36_ok"},
    "PositiveRows": {"inactive", "transport", "survivor"},
    "PositiveBlocks177": {"allPositive177", "positiveGrid177", "positiveProfile177"},
    "PositiveBound": {"cancel", "zero_rule", "pair", "row"},
    "PositiveScreen": {"funding", "bound", "exclude", "firstScore"},
    "PositiveCases": {"diagonal", "narrow", "wide"},
    "PositiveOff0_0": {"off_0_0"},
    "PositiveOff1_0": {"off_1_0"},
    "PositiveOff2_0": {"off_2_0"},
    "PositiveOff3_0": {"off_3_0"},
    "PositiveOff4_0": {"off_4_0"},
    "PositiveOff5_0": {"off_5_0"},
    "PositiveOff6_0": {"off_6_0"},
    "PositiveOff7_0": {"off_7_0"},
    "PositiveOff8_0": {"off_8_0"},
    "PositiveOff9_0": {"off_9_0"},
    "PositiveOff10_0": {"off_10_0"},
    "PositiveOff11_0": {"off_11_0"},
    "PositiveOff12_0": {"off_12_0"},
    "PositiveOff13_0": {"off_13_0"},
    "PositiveOff14_0": {"off_14_0"},
    "PositiveTag0_0": {"tag_0_8"},
    "PositiveTag1_0": {"tag_1_8"},
    "PositiveTag2_0": {"tag_2_8"},
    "PositiveTag3_0": {"tag_3_8"},
    "PositiveTag4_0": {"tag_4_8"},
    "PositiveTag5_0": {"tag_5_8"},
    "PositiveTag6_0": {"tag_6_8"},
    "PositiveTag7_0": {"tag_7_8"},
    "PositiveTag8_0": {"tag_8_8"},
    "PositiveTag9_0": {"tag_9_8"},
    "PositiveTag10_0": {"tag_10_8"},
    "PositiveTag11_0": {"tag_11_8"},
    "PositiveTag12_0": {"tag_12_8"},
    "PositiveTag13_0": {"tag_13_8"},
    "PositiveTag14_0": {"tag_14_8"},
    "PositiveStay0_0": {"stay_0_8"},
    "PositiveStay1_0": {"stay_1_8"},
    "PositiveStay2_0": {"stay_2_8"},
    "PositiveStay3_0": {"stay_3_8"},
    "PositiveStay4_0": {"stay_4_8"},
    "PositiveStay5_0": {"stay_5_8"},
    "PositiveStay6_0": {"stay_6_8"},
    "PositiveStay7_0": {"stay_7_8"},
    "PositiveStay8_0": {"stay_8_8"},
    "PositiveStay9_0": {"stay_9_8"},
    "PositiveStay10_0": {"stay_10_8"},
    "PositiveStay11_0": {"stay_11_8"},
    "PositiveStay12_0": {"stay_12_8"},
    "PositiveStay13_0": {"stay_13_8"},
    "PositiveStay14_0": {"stay_14_8"},
    "PositiveDel0_0": {"del_0_8"},
    "PositiveDel0_1": {"del_0_13"},
    "PositiveDel0_2": {"del_0_18"},
    "PositiveDel1_0": {"del_1_8"},
    "PositiveDel1_1": {"del_1_13"},
    "PositiveDel1_2": {"del_1_18"},
    "PositiveDel2_0": {"del_2_8"},
    "PositiveDel2_1": {"del_2_13"},
    "PositiveDel2_2": {"del_2_18"},
    "PositiveDel3_0": {"del_3_8"},
    "PositiveDel3_1": {"del_3_13"},
    "PositiveDel3_2": {"del_3_18"},
    "PositiveDel4_0": {"del_4_8"},
    "PositiveDel4_1": {"del_4_13"},
    "PositiveDel4_2": {"del_4_18"},
    "PositiveDel5_0": {"del_5_8"},
    "PositiveDel5_1": {"del_5_13"},
    "PositiveDel5_2": {"del_5_18"},
    "PositiveDel6_0": {"del_6_8"},
    "PositiveDel6_1": {"del_6_13"},
    "PositiveDel6_2": {"del_6_18"},
    "PositiveDel7_0": {"del_7_8"},
    "PositiveDel7_1": {"del_7_13"},
    "PositiveDel7_2": {"del_7_18"},
    "PositiveDel8_0": {"del_8_8"},
    "PositiveDel8_1": {"del_8_13"},
    "PositiveDel8_2": {"del_8_18"},
    "PositiveDel9_0": {"del_9_8"},
    "PositiveDel9_1": {"del_9_13"},
    "PositiveDel9_2": {"del_9_18"},
    "PositiveDel10_0": {"del_10_8"},
    "PositiveDel10_1": {"del_10_13"},
    "PositiveDel10_2": {"del_10_18"},
    "PositiveDel11_0": {"del_11_8"},
    "PositiveDel11_1": {"del_11_13"},
    "PositiveDel11_2": {"del_11_18"},
    "PositiveDel12_0": {"del_12_8"},
    "PositiveDel12_1": {"del_12_13"},
    "PositiveDel12_2": {"del_12_18"},
    "PositiveDel13_0": {"del_13_8"},
    "PositiveDel13_1": {"del_13_13"},
    "PositiveDel13_2": {"del_13_18"},
    "PositiveDel14_0": {"del_14_8"},
    "PositiveDel14_1": {"del_14_13"},
    "PositiveDel14_2": {"del_14_18"},
    "PositiveExclusion177": {"forcedZero"},
    "PositiveObstruction177": {"positiveClassification177", "positiveMinimum177", "positiveCount177",
                               "positiveObstruction177"},
    **{f"MaxBlock{k:02d}_177": {f"{kind}{i}" for kind in ("fixed", "attained")
                                 for i in range(3*k-2, min(3*k+1, 120))}
       for k in range(1, 41)},
    **{f"MaxVec{k:02d}": {f"vectors{4*k}"} for k in range(14)},
    **{f"MaxTag{k}_0": {f"tag_{k}_8"} for k in range(53)},
    **{f"MaxStay{k}_0": {f"stay_{k}_8"} for k in range(53)},
    "Immediate177": {"unit", "reweighted", "remaining", "allFees",
                      "fractionalSlack", "tightUnit", "tightProfile", "tightRemaining",
                      "tightFees", "noMissed"},
    "ImmediateBridge": {"funded"},
    "ImmediateFee": {"test_iff", "bill_add", "rejected", "inherited"},
    "ImmediateFifth": {"fifthLosses"},
    "ImmediateFourth": {"fourthLosses"},
    "ImmediateLoss": {"subset_capacity", "loss_bill", "sorted_bill"},
    "ImmediateProjection": {"all_subsets_iff", "sorted_iff"},
    "ImmediateSixth": {"sixthLosses"},
    "Frontier177": {"frontierCell177", "frontierSorted177", "frontierCensus177"},
    "FrontierCertificate": {"certified"},
    "FrontierColumns": {"columns"},
    "FrontierDual": {"cancel", "noProfile"},
    "FrontierGraph": {"exclude"},
    "FrontierLoss": {"marked_frontier"},
    "FrontierLower": {"lower"},
    "FrontierOff": {f"off_{i}" for i in range(0, 22)},
    "FrontierPayment": {"combine", "payment"},
    "FrontierPlan": {"totals"},
    "FrontierProfile": {"priced", "funded"},
    "FrontierRows": {"inactive", "survivor", "deletion"},
    "FrontierStay": {f"stay_{i}" for i in range(8, 22)},
    "FrontierTag": {f"tag_{i}" for i in range(8, 22)} | {"sides"},
    "FrontierTerminal": {"terminal"},
    "FrontierUpper": {"upper"},
    "FrontierVectors": {"staircase"},
    "Sorted177": {"sortedSingle177", "sortedMaximum177", "sortedWitness177", "sortedMinimum177",
                   "sortedTable177", "sortedProjection177", "sortedRange177", "sortedClassification177",
                   "sortedCensus177"},
    "SortedBand": {"forget", "raised", "toBand"},
    "SortedBounds177": {"distinctCuts"},
    "SortedBridge": {"chronological", "fundedPrefixes"},
    "SortedCatalog": {"selectedValid", "blockedSingle"},
    "SortedDebit": {"sortedLower", "absorb"},
    "SortedDecision": {"rejects", "impossibleSingle"},
    "SortedEnds177": {"sortedEnds177"},
    "SortedExclusions": {"allValid", "impossible"},
    "SortedFee": {"chargedRow", "fundedTerm", "pricedBound"},
    "SortedGrid177": {"sortedGrid177", "sortedSize177", "sortedIntervals177", "sortedLookup177"},
    "SortedInterval": {"appendUnit", "add", "common"},
    "SortedPlan": {"reduce", "funding"},
    "SortedProfile177": {"previous", "certify"},
    "SortedQuotes": {"catalogSize"},
    "SortedRanges177": {"sortedPartition177"},
    "SortedScreen": {"reuse", "upper", "test_sound", "partition",
                      "sound", "screen_sound"},
    "SortedTags": {"inactive", "transport", "pair"},
    "SortedVector": {"deletion"},
    **{f"SortedBlock{k:02d}_177": {f"sorted{side}{i}" for i in indices
                                     for side in (["Top"] if i in (16, 24, 41, 73, 91) else ["Top", "Zero"])}
       for k, indices in enumerate(SORTED_BLOCKS, 1)},
    **{f"SortedRate{k:03d}": {f"{test}{i}" for test in ("checked", "signed")
                              for i in (range(3*k, 3*k+3) if k < 12 else range(2*k+12, min(2*k+14, 483)))}
       for k in range(236)},
    **{f"SortedCertificate{k:02d}": {f"valid{min(485, (18*k+20 if k < 2 else 12*k+26))}"}
       for k in range(40)},
    **{f"SortedSchedule{k:02d}": {f"passes{i}" for i in SORTED_BRANCHES[5*k:5*k+5]}
       for k in range(22)},
    "Sixth177": {"sixthCandidate177", "sixthWitness177", "sixthMinimum177", "sixthTable177",
                  "sixthProjection177", "sixthRange177", "sixthClassification177", "sixthBand177",
                  "sixthGaps177", "sixthObstruction177", "sixthCell177", "sixthCheck177",
                  "sixthNotCovered177", "sixthCovered178"},
    "SixthBand": {"reserve", "exact_above", "toBand"},
    "SixthBounds177": {"distinctCuts"},
    "SixthBridge": {"columns_sum", "terminal", "select_graph"},
    "SixthContacts": {"pattern_iff", "pattern_of_candidates"},
    "SixthDual": {"paid", "obstructionBySix", "sixthObstruction"},
    "SixthEnds177": {"sixthEnds177"},
    "SixthExclusions": {"allQuotes", "barred", "impossible"},
    "SixthFee": {"chargedRow", "fundedTerm", "pricedBound"},
    "SixthGap": {"necessary", "ofGaps"},
    "SixthGenerator": {"mem_states", "sound", "checkCell_sound"},
    "SixthGrid177": {"sixthGrid177", "sixthSize177", "sixthLookup177", "sixthEndFor177"},
    "SixthInterval": {"appendUnit", "add", "common"},
    "SixthPlans": {"checkStay"},
    "SixthPrices": {"inherit_cell"},
    "SixthProfile177": {"previous", "certify"},
    "SixthQuotes": {"thresholds", "tests"},
    "SixthRanges177": {"sixthPartition177", "sixthIntervals177"},
    "SixthReduce": {"reduced56"},
    "SixthScreen": {"reuse", "upper", "test_sound", "partition",
                     "sound", "screen_sound"},
    "SixthTrial": {"sextuple_record"},
    "SixthVector": {"pre_bound"},
    **{f"SixthBlock{k:02d}_177": {f"sixth{side}{i}" for i in indices
                                    for side in (["Top"] if i in (70, 88, 119) else ["Top", "Zero"])}
       for k, indices in enumerate(SIXTH_BLOCKS, 1)},
    **{f"SixthColumns{k:02d}": {f"checked{k}"} for k in range(57)},
    **{f"SixthSigned{k}": {f"signed{4*k}"} for k in range(15)},
    "Fifth177": {"fifthCandidate177", "fifthWitness177", "fifthMinimum177", "fifthRecovery177",
                  "fifthTable177", "fifthRange177", "fifthClassification177", "fifthProjection177",
                  "fifthObstruction177", "fifthCell177", "fifthCheck177", "fifthNotCovered177",
                  "fifthCovered178"},
    "FifthBand": {"reserve", "exact_above", "threshold"},
    "FifthBridge": {"columns_sum", "terminal", "select_graph"},
    "FifthContacts": {"pattern_iff", "pattern_of_candidates"},
    "FifthDiagnostics177": {"census", "rejection"},
    "FifthDual": {"paid", "obstructionByFive", "fifthObstruction"},
    "FifthEnds177": {"fifthEnds177"},
    "FifthGenerator": {"mem_states", "sound", "checkCell_sound"},
    "FifthInterval": {"appendUnit", "add", "common"},
    "FifthPartition": {"partition", "impossible"},
    "FifthPrices": {"inherit_cell"},
    "FifthProfile177": {"previous", "certify"},
    "FifthRanges177": {"fifthSize177", "fifthIntervals177"},
    "FifthTrial": {"next_record", "quintuple_record"},
    **{f"FifthBlock{k:02d}_177": {f"fifth{side}{i}" for i in indices
                                    for side in (["Top"] if i in (20, 70, 88, 122) else ["Top", "Zero"])}
       for k, indices in enumerate(FIFTH_BLOCKS, 1)},
    "Fourth177": {"fourthCandidate177", "fourthWitness177", "fourthMinimum177", "fourthTable177",
                   "fourthRange177", "fourthClassification177", "fourthBand177", "fourthGaps177",
                   "fourthObstruction177", "fourthCell177", "fourthCheck177", "fourthNotCovered177",
                   "fourthCovered178"},
    "FourthBand": {"reserve_three", "reserve", "exact_above", "toBand"},
    "FourthBounds177": {"distinctCuts"},
    "FourthBridge": {"columns_sum", "terminal", "select_graph"},
    "FourthDual": {"paid", "obstructionByFour", "fourthObstruction"},
    "FourthEnds177": {"fourthEnds177"},
    "FourthExclusions": {"allQuotes", "barred", "impossible"},
    "FourthFee": {"chargedRow", "fundedTerm", "pricedBound"},
    "FourthGap": {"necessary", "saturated", "ofGaps"},
    "FourthGenerator": {"mem_states", "sound", "checkCell_sound"},
    "FourthGrid177": {"fourthGrid177", "fourthSize177", "fourthLookup177", "fourthEndFor177"},
    "FourthInterval": {"appendUnit", "add", "common"},
    "FourthPlans": {"checkStay"},
    "FourthPrices": {"inherit_cell"},
    "FourthProfile177": {"previous", "certify"},
    "FourthQuotes": {"thresholds", "tests"},
    "FourthRanges177": {"fourthPartition177", "fourthIntervals177"},
    "FourthReduce": {"reduced136"},
    "FourthScreen": {"reuse", "upper", "test_sound", "partition",
                      "sound", "screen_sound"},
    "FourthTrial": {"quadruple_record"},
    "FourthVector": {"pre_bound"},
    **{f"FourthColumns{k:02d}": {f"checked{k}"} for k in range(137)},
    **{f"FourthSigned{k}": {f"signed{4*k}"} for k in range(35)},
    **{f"FourthBlock{k:02d}_177": {f"fourth{side}{i}" for i in indices
                                    for side in (["Top"] if i in (20, 70, 88, 122) else ["Top", "Zero"])}
       for k, indices in enumerate(FOURTH_BLOCKS, 1)},
    "Third177": {"thirdFirst177", "thirdCandidate177", "thirdWitness177", "thirdMinimum177", "thirdTable177", "thirdClassification177",
                 "thirdRange177", "thirdBand177", "thirdObstruction177", "thirdCell177", "thirdCheck177", "thirdNotCovered177", "thirdCovered178"},
    "ThirdBand": {"lower", "upper"},
    "ThirdBounds177": {"distinctCuts"},
    "ThirdBridge": {"columns_sum", "terminal", "select_graph"},
    "ThirdDual": {"paid", "obstructionByThree", "thirdObstruction"},
    "ThirdEnds177": {"thirdEnds177"},
    "ThirdExclusions": {"allQuotes", "barred", "impossible"},
    "ThirdFee": {"toBand", "chargedRow", "fundedTerm", "pricedBound"},
    "ThirdGenerator": {"mem_states", "sound", "checkCell_sound"},
    "ThirdGrid177": {"thirdGrid177", "thirdSize177", "thirdLookup177", "thirdEndFor177"},
    "ThirdInterval": {"appendUnit", "add", "common"},
    "ThirdPlans": {"checkStay"},
    "ThirdPrices": {"inherit_cell"},
    "ThirdProfile177": {"previous", "certify"},
    "ThirdQuotes": {"tests"},
    "ThirdRanges177": {"thirdPartition177", "thirdIntervals177"},
    "ThirdScreen": {"reuse", "upper", "test_sound", "screen_sound"},
    "ThirdTrial": {"triple_record"},
    "ThirdVector": {"pre_bound"},
    **{f"ThirdColumns{k:02d}": {f"checked{k}"} for k in range(65)},
    **{f"ThirdSigned{k}": {f"signed{4*k}"} for k in range(17)},
    **{f"ThirdBlock{k:02d}_177": {f"third{side}{i}" for i in indices
                                   for side in (["Top"] if i in (70, 116) else ["Top", "Zero"])}
       for k, indices in enumerate(THIRD_BLOCKS, 1)},
    "Second177": {"secondCandidate177", "secondWitness177", "secondMinimum177", "secondTable177", "secondClassification177",
                  "secondBand177", "secondObstruction177", "secondCell177", "secondCheck177", "secondNotCovered177", "secondCovered178"},
    "SecondBand": {"le", "split"},
    "SecondBridge": {"columns_sum", "terminal", "select_graph"},
    "SecondDual": {"paid", "obstructionByTwo", "secondObstruction"},
    "SecondEnds177": {"secondEnds177"},
    "SecondExclusions": {"allQuotes", "forcedGap", "impossible"},
    "SecondFee": {"chargedRow", "fundedTerm", "pricedBound"},
    "SecondGenerator": {"mem_states", "sound", "checkCell_sound"},
    "SecondGrid177": {"secondGrid177", "secondSize177", "secondLookup177", "endFor177"},
    "SecondInterval": {"appendUnit", "add", "common"},
    "SecondPlans": {"checkStay"},
    "SecondPrices": {"inherit_cell"},
    "SecondProfile177": {"certify"},
    "SecondQuotes": {"tests"},
    "SecondScreen": {"reuse", "upper", "test_sound", "screen_sound"},
    "SecondTrial": {"ordered_record"},
    "SecondVector": {"pre_bound"},
    **{f"SecondColumns{k:02d}": {f"checked{k}"} for k in range(11)},
    **{f"SecondSigned{k}": {f"signed{4*k}"} for k in range(3)},
    **{f"SecondBlock{k:02d}_177": {f"second{side}{i}" for i in (2*k-1, 2*k) if i != 10
                                    for side in (["Top"] if i in (28, 50) else ["Top", "Zero"])}
       for k in range(1, 62)},
    "Z177": {"zEnds177", "zWitness177", "zConcentration177", "zMinimum177", "zSpectrum177", "zTable177",
             "zObstruction177", "zCell177", "zCheck177", "zNotCovered177", "zCovered178"},
    "ZDual": {"zPaid", "zFunding", "zObstruction"},
    "ZEnds177": {"allHigh"},
    "ZGenerator": {"mem_amounts", "sound", "checkCell_sound"},
    "ZGrid177": {"zGrid177"},
    "ZInterval177": {"support", "valid", "unique", "concentrated", "add", "common", "zero"},
    "ZPrices": {"least_valid", "lift", "inherit_cell"},
    "ZProfile177": {"one"},
    "ZTrial": {"number_eq", "number_valid", "terminal", "select_graph"},
    **{f"ZBlock{k:02d}_177": {f"z{side}{i}" for side in ("Top", "Zero")
                               for i in (list(range(10, 20)) + list(range(69, 120)))[2*k-2:2*k]}
       for k in range(1, 32)},
    "Spectrum177": {"spectrum177", "spectrumClassification177", "spectrumEnds177", "spectrumObstruction177",
                    "spectrumTable177", "spectrumWitness177"},
    "SpectrumAttach": {"attached_append", "local_join", "tag_totals", "tally_join"},
    "SpectrumCuts": {"eight_join", "excess_join"},
    "SpectrumEnds": {"allEnds"},
    "SpectrumFixed": {"fixed", "forget"},
    "SpectrumGrid": {"spectrumGrid177", "spectrumLookup177", "spectrumSize177"},
    "SpectrumHosts": {"feasible_join", "first_append", "joint_join"},
    "SpectrumInterval": {"add", "between", "common", "interpolate", "scale"},
    "SpectrumLive": {"crossing_sum", "live_join", "seven_join", "slack_sum"},
    "SpectrumZero01": {"zero1", "zero2", "zero5"},
    "SpectrumZero02": {"zero10", "zero11", "zero18"},
    "SpectrumZero03": {"zero20", "zero23", "zero24"},
    "SpectrumZero04": {"zero25", "zero26", "zero27"},
    "SpectrumZero05": {"zero30", "zero31", "zero32"},
    "SpectrumZero06": {"zero37", "zero38", "zero43"},
    "SpectrumZero07": {"zero44", "zero48", "zero69"},
    "SpectrumZero08": {"zero70", "zero78", "zero79"},
    "SpectrumZero09": {"zero117", "zero86"},
    "MaxProfile": {"sound"},
    "MaxPlan": {"idleLines"},
    "MaxCaps": {"linesOK"},
    "MaxVectors": {"off_ok"},
    "MaxTail": {"all", "sound"},
    "MaxColumns": {"deletion"},
    "MaxStay": {"sound"},
    "MaxRows": {"inactive", "transport", "survivor"},
    "MaxBound": {"cancel", "zero_rule", "pair", "row"},
    "MaxScreen": {"reduce", "funding", "bound", "firstScore", "minimumRate"},
    "MaxSchedule": {"upper", "sound", "screen_sound"},
    "MaxRates": {"reduction0"},
    "MaxRegions": {"grid", "screens", "upper"},
    "MaxLookup": {"optimal", "maximumGrid177", "maximumRange177", "maximumValues177"},
    "MaxValid": {"totalSelected", "admissible", "attaining"},
    "MaxAttained": {"allPoints"},
    "MaxCertificates": {"allRates"},
    "Maximum177": {"forkPeakGrid177", "forkBound177", "forkMaximum177", "maximum177", "maximumWitness177",
                   "maximumClassification177", "maximumSpectrum177", "crossing35_iff",
                   "maximumObstruction177"},
    "Delayed177": {"delayed_record", "delayedData177", "delayedRejects177"},
    "ComponentExit": {"single_exit", "clean_size"},
    "ComponentLayers": {"propagate", "layer_closed", "paid_layer", "layer_sum_general", "layer_sum"},
    "ComponentCharge": {"account", "layer_bound", "layer_bound_four"},
    "ComponentBound": {"missed_layer", "component_bound", "component14"},
    "ComponentTrial": {"component_record", "component_rows", "boundary_row"},
    "ComponentProfiles": {"componentAudit177", "componentRejects177"},
    "ComponentPrices": {"credit", "lift"},
    "ComponentGenerator": {"sound"},
    "ComponentTerminal": {"funding", "terminal"},
    "Component177": {"componentWitness177", "componentData177", "componentSixIntegralLive177",
                      "componentSixWitness177", "componentSixData177",
                      "componentHighIntegralLive177", "componentHighWitness177",
                      "componentHighData177"},
    "ComponentDual": {"component_payment", "componentBy", "componentObstruction"},
    "ComponentObstruction177": {"componentObstruction177", "componentRejects177",
                                 "componentNotCovered177", "componentCovered178",
                                 "componentCoordinates177", "componentBarrier177"},
    "LiveObstruction177": {"liveObstruction177", "liveRejects177", "liveNotCovered177",
                           "liveCovered178"},
    "PairedDual": {"obstruction"},
    "Obstruction177": {"margin177", "obstruction177", "rejects177", "notCovered177",
                       "pairedCovered178"},
    "PairFit178": {"lineBound"},
    "PairColumns178": {"liveTest_ok", "degreeTest_ok"},
    "PairTable178": {"sound"},
    "PairSelector178": {"hit", "row", "bandSound"},
    "PairCredit178": {"splitCredit", "funding"},
    "PairLower178": {"lower"},
    "PairTerminal178": {"terminal"},
    "PairGate178": {"comparison178", "no_colourable178", "upper", "no_cap21_of_covered"},
    "Certified178": {"certified"},
    "All178": {"covered178"},
    "Endpoint178": {"covered178", "no_cap21_178", "no_cap21_of_178_le", "twenty_two", "safe22"},
    **{name: {f"valid{i}" for i in range(4*j, 4*j+4)} for j, name in enumerate(BATCHES)},
    **{name: {f"support{s}" for s in range(20+8*j, min(28+8*j, 179))}
       for j, name in enumerate(BANDS)},
    "Endpoint179": {"checked179", "covered179", "no_cap21_179", "no_cap21_of_179_le",
                    "twenty_two", "safe22"},
    "Minimum21": {"minimum21"},
    "Profiles21": {f"impossible{n}" for n in range(173, 179)},
    "All179": {"covered179"},
    "DeletionEdges": {"activeEdges", "markedEdges", "inactiveRemain", "bareCrossing"},
    "TrialInterface": {"route", "reduce", "graph_parity", "ready", "tagged_record", "budget", "tagged_card",
                       "terminalMarked_record", "lost_record", "edgeCut_record", "markedCut"},
    "Refinement20": {"original160", "original161", "refined160", "refined161",
                     "stillBlocked160", "stillBlocked161", "excluded_supports"},
    "TrialBudget": {"gap_pair", "cut", "matched", "activeCut", "violations20", "violations21"},
    "SurvivorProfiles": {"activeViolations20", "activeViolations21", "noMatching20", "noMatching21"},
    "FixedHosts": {"bound", "exclude"} | {f"{tag}{n}" for n in (161, 176, 178)
                                          for tag in ("bound", "noRetag")},
    "JointProfiles": {f"{tag}{n}" for n in (160, 173, 174, 175, 177)
                      for tag in ("joint", "joint_block")},
    "Reweighted": {f"{tag}{n}" for n in (161, 176, 178) for tag in ("joint", "joint_block")},
    "JointCuts": {"attached_matched", "jointCuts20", "jointCuts21"},
    "EdgeUnit178": {f"EdgeUnit178{s}" for s in ("Joint", "Cuts", "Block")},
    "EdgeHalf178": {f"EdgeHalf178{s}" for s in ("Joint", "Cuts", "Block", "Odd")},
    "EdgeDenominators178": {"edgeDenominators178", "minimumEdgeDenominator178", "edgeData178",
                            "edgePayment178", "newEdgeHosts178"},
    "SevenNeighbours": {"sevenBound", "sevenOfTight"},
    "SevenTrial": {"sevenOfEquality", "slack_record", "crossing_record", "seven_record",
                   "seven_marked_record", "reduceSeven"},
    "SevenProfiles": {"fits_scale", "fits", "attached_floor", "sevenEquality", "sevenPair"},
    "Seven178": {"sevenData178", "sevenFails178", "sevenRejects178", "noSevenMatch178",
                 "sevenPositiveSlack"},
    "SevenLinear178": {"lower"},
    "SevenPairs178": {"lines", "pair", "attached_debit"},
    "SevenColumns178": {"checked", "live"},
    "SevenUpper178": {"row_upper", "upper"},
    "SevenDomain178": {"sevenGap178", "sevenDeficit178", "failsSeven178",
                       "noJointWithSeven178", "sevenDenominators178"},
    "MarkedPayment": {"paid_slack20", "edge_paid20", "paid_slack21", "edge_paid21"},
    "MarkedProfiles": {"fits_scale", "fits", "edgeCounts20", "edgeCounts21", "excludedEdges20",
                       "excludedEdges21", "survivingEdges21"},
    "TerminalBound178": {"slopes", "score_nonneg"},
    "HostSystem178": {"system_valid"},
    "Branch178": {"sound"},
    "Half178": {f"Half178{s}" for s in ("Joint", "Reweights", "Cuts", "Block", "Odd")},
    "Unit178": {"Unit178Joint", "Unit178Cuts", "Unit178Block"},
    "Denominators178": {"refutation178", "noIntegralReweight178", "minimumArchivedDenominator178",
                        "minimumJointDenominator178", "denominators178", "witnessData178"},
    "Paired20": {"all_cuts", "paired160", "paired161", "paired_block160", "paired_block161"},
    "Paired21": {"all_cuts"} | {f"{tag}{n}" for n in range(173, 179)
                                for tag in ("paired", "paired_block")},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, cwd=ROOT):
    p = subprocess.run(cmd, text=True, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, flush=True)
        p.check_returncode()
    return p.stdout


def inventory(directory):
    return "".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n"
                   for f in sorted(directory.iterdir()) if f.is_file())


def nine_tens_source():
    """Stage the existing proofs against the reduced Lean134 import closure.

    Nine.lean after nine_loss uses results outside that closure. Its prefix
    only needs Drop. The proofs in TightCuts need that prefix.
    """
    src = ROOT.parent / "WitnessOrder"
    nine = (src / "Nine.lean").read_text()
    tight = (src / "TightCuts.lean").read_text()
    prefix, _ = nine.split("theorem drop_all ")
    _, cuts = tight.split("theorem fine_cut ")
    if not prefix.startswith("import WitnessOrder.Ten\n") or "theorem nine_tens " not in cuts:
        raise ValueError("Check the WitnessOrder source boundaries")
    return (prefix.replace("import WitnessOrder.Ten", "import WitnessOrder.Drop", 1)
            + "theorem fine_cut " + cuts
            + "\n#print axioms Erdos151.GeneralLower.Order27.nine_loss"
            + "\n#print axioms Erdos151.GeneralLower.Order27.nine_tens\n")


def inputs():
    columns = sorted(f.stem for f in GENERATED.glob("Col179*.lean"))
    modules = {"Inputs179", "Values179", "Select179", "All179", *DIRECTIONS, *SUPPORTS, *columns}
    if len(columns) != 30 or modules != {f.stem for f in GENERATED.glob("*.lean")}:
        raise ValueError("Incomplete generated module list")
    if set(PAIR_MODULES) != {f.stem for f in PAIRED.glob("*.lean")}:
        raise ValueError("Incomplete order-178 certificate set")
    if set(CAPPED_MODULES) != {f.stem for f in CAPPED.glob("*.lean")}:
        raise ValueError("Incomplete order-177 certificate set")
    if set(REACH_MODULES) != {f.stem for f in REACH.glob("*.lean")}:
        raise ValueError("Incomplete order-176 certificate set")
    if set(NESTED_MODULES) != {f.stem for f in NESTED.glob("*.lean")}:
        raise ValueError("Incomplete order-173 certificate set")
    if set(DOWN_MODULES) != {f.stem for f in DOWN.glob("*.lean")}:
        raise ValueError("Incomplete order-174 certificate set")
    if set(PRIORITY_MODULES) != {f.stem for f in PRIORITY.glob("*.lean")}:
        raise ValueError("Incomplete order-175 certificate set")
    if set(HANDWRITTEN) != {f.stem for f in SOURCE.glob("*.lean")}:
        raise ValueError("Handwritten source inventory differs from the build list")
    return columns


def arithmetic():
    from comparison import certificate, pure_threshold
    from cert import Z, bill
    if not __debug__:
        raise RuntimeError("Run without -O")
    tables = re.findall("0x([A-F0-9]+)", (SOURCE / "Comparison21.lean").read_text())
    assert tables == ["".join(f"{certificate(20, m)[i]:03X}" for m in reversed(range(160)))
                      for i in (0, 2, 3)]
    assert pure_threshold(20) == 160 and pure_threshold(21) == 173
    assert min(Z(21, 173, d) for d in range(22)) == 1
    assert min(Z(21, 179, d) for d in range(22)) > 0
    for d in range(22):
        for b in range(d + 1):
            closed = 42 if d == 21 else max(966 - 44*d + max(0, d-b-6),
                152-2*b if d == 19 else 234-5*b if d == 18 else 816-30*d-8*b if d <= 17 else 0)
            assert bill(21, d, b) == closed
    print(run(sys.executable, "-B", "replay.py"), end="", flush=True)
    print(run(sys.executable, "-B", "check_profiles.py"), end="", flush=True)
    print(run(sys.executable, "-B", "denominators178.py"), end="", flush=True)
    print(run(sys.executable, "-B", "seven.py"), end="", flush=True)
    expected = (ROOT / "Certificates.sha256").read_text()
    assert inventory(GENERATED) == expected
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "generated"
        print(run("node", "generate.js", out), end="", flush=True)
        assert inventory(out) == expected
        r = json.loads((out / "replay.json").read_text())
        assert (r["count"], r["pairs"], r["scores"]) == (476560, 12880, 24781120)
        assert len(r["directions"]) == 52
        assert r["worst"] == dict(s=80, k=37, m=-23, direction=21, margin="29392")
        paired = Path(tmp) / "paired"
        expected178 = (ROOT / "Paired.sha256").read_text()
        assert inventory(PAIRED) == expected178
        print(run(sys.executable, "-B", "paired178.py", paired), end="", flush=True)
        assert inventory(paired) == expected178
        capped = Path(tmp) / "capped"
        expected177 = (ROOT / "Capped.sha256").read_text()
        assert inventory(CAPPED) == expected177
        print(run(sys.executable, "-B", "capped177.py", capped), end="", flush=True)
        assert inventory(capped) == expected177
        reach = Path(tmp) / "reach"
        expected176 = (ROOT / "Reach.sha256").read_text()
        assert inventory(REACH) == expected176
        print(run(sys.executable, "-B", "reach176.py", reach), end="", flush=True)
        assert inventory(reach) == expected176
        priority = Path(tmp) / "priority"
        expected175 = (ROOT / "Priority.sha256").read_text()
        assert inventory(PRIORITY) == expected175
        print(run(sys.executable, "-B", "priority175.py", priority), end="", flush=True)
        assert inventory(priority) == expected175
        down = Path(tmp) / "down"
        expected174 = (ROOT / "Down.sha256").read_text()
        assert inventory(DOWN) == expected174
        print(run(sys.executable, "-B", "down174.py", down), end="", flush=True)
        assert inventory(down) == expected174
        nested = Path(tmp) / "nested"
        expected173 = (ROOT / "Nested.sha256").read_text()
        assert inventory(NESTED) == expected173
        print(run(sys.executable, "-B", "descend173.py", nested), end="", flush=True)
        assert inventory(nested) == expected173
    print(run(sys.executable, "-B", "paired177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "link177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "live177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_exact177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_shared177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_fork177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_first177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_fringe177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_eight177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_bare177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_positive177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_maximum177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_spectrum177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_z177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_second177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_third177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_fourth177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_fifth177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_sixth177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "immediate177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "search_sorted177.py"), end="", flush=True)
    print(run(sys.executable, "-B", "frontier177.py"), end="", flush=True)
    print("Verified all seven orders, comparison tables and all generated files.", flush=True)


def audit(name, src, log):
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|implemented_by)\b", src):
        raise ValueError(f"Unsupported declaration in {name}")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    if "warning:" in log or "error:" in log or len(reports) != src.count("#print axioms "):
        raise ValueError(f"Unclean log for {name}\n{log}")
    if not reports and not (
        name.startswith("Col179") or name in NESTED_DATA or name in REACH_AXES or name in DOWN_AXES or name in PRIORITY_AXES or name in {
            "DownFit174", "Tables174", "PriorityFit175", "Tables175", "ReachFit176", "Tables176", "CappedFit177",
            "Tables177", "Tables178", "Values179", "Bid179", "Threshold179", "Bid162"
        }
    ):
        raise ValueError(f"Missing axiom inspection in {name}")
    required = REPORTS.get(name)
    if name == "LiveGenerator" and {t for t, _ in reports if t.endswith(".sound")} != {
        "Erdos151.PriceCheck.Paired.Live.Exact.sound", "Erdos151.PriceCheck.Paired.Live.sound"
    }:
        raise ValueError("Inspect both live generators")
    if name == "SpectrumFixed" and {t for t, _ in reports if t.endswith(".fixed")} != {
        "Erdos151.Cap21.Limit.Maximum.Point.check.fixed",
        "Erdos151.Cap21.Limit.Maximum.Point.tailCheck.fixed"
    }:
        raise ValueError("Inspect both fixed-count endpoint certificates")
    if name == "TrialBudget" and {t for t, _ in reports if t.endswith(".cut")} != {
        "Erdos151.Adaptive.Trial.Ready.cut", "Erdos151.Adaptive.Trial.Marginals.Matched.cut"
    }:
        raise ValueError("Inspect both terminal degree inequalities")
    if required and {t.split(".")[-1] for t, _ in reports} != required:
        raise ValueError(f"Incomplete axiom inspection in {name}")
    for theorem, axioms in reports:
        if not {a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED:
            raise ValueError(f"Unexpected axioms in {theorem}: {axioms}")


def replay_module(name):
    check = run("leanchecker", "-v", name, cwd=SOURCE)
    if "replaying " + name not in check.splitlines():
        raise ValueError(f"Missing replay of {name}")
    return check


def build(out, jobs, deps, cap19, columns, replay):
    if "version 4.33.1," not in run("lean", "--version"):
        raise RuntimeError("Use Lean 4.33.1")
    if cap19 is None:
        # Reconstruct the imported modules using the adjacent project's build.
        run(sys.executable, "-B", "-c",
            "from pathlib import Path; import verify,sys; "
            "verify.build(Path(sys.argv[1]), Path(sys.argv[2]), bool(int(sys.argv[3])), False, 1)",
            out, deps, str(int(replay)), cwd=BASE)
        cap19 = out
    search = [out, cap19, deps] + [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, search))

    if replay:
        for module in ("FourMasks", "FourTens", "SharpDensity", "SmallDensity",
                       "Recipients", "ClientFive", "Density", "Local", "Drop", "Survival", "Response",
                       "Payers", "Bridge"):
            print(replay_module("WitnessOrder." + module).strip(), flush=True)

    (out / "NineTens.lean").write_text(nine_tens_source())

    def one(name):
        folder = SOURCE if name in HANDWRITTEN else PAIRED if name in PAIR_MODULES else GENERATED
        if name in NESTED_MODULES:
            folder = NESTED
        elif name in DOWN_MODULES:
            folder = DOWN
        elif name in PRIORITY_MODULES:
            folder = PRIORITY
        elif name in REACH_MODULES:
            folder = REACH
        elif name in CAPPED_MODULES:
            folder = CAPPED
        elif name == "NineTens":
            folder = out
        elif name in PRIOR:
            folder = ROOT.parent / "Cap20Research/lean"
        src = name + ".lean"
        log = run("lean", "-j1", "-s131072", "-o", out / (name + ".olean"), src, cwd=folder)
        audit(name, (folder / src).read_text(), log)
        if replay:
            log += replay_module(name)
        print(name, log.strip(), flush=True)

    for module in PRIOR:
        one(module)
    groups = [[m] for m in CORE]
    groups += [columns + ["Values179"], ["Inputs179"], DIRECTIONS + SUPPORTS,
               ["Select179"], ["All179"]]
    groups += [[m] for m in END]
    groups += [[m] for m in PAIR_CORE]
    groups += [["Tables178"], BATCHES + BANDS, ["Certified178"], ["All178"], ["Endpoint178", "Obstruction177"],
               ["LiveObstruction177"], ["IntrinsicObstruction177"], ["ClientObstruction177"],
               ["LinkObstruction177"], ["IncidenceObstruction177"], ["ExcessObstruction177"],
               ["ExcessBarrier177", "ComponentDual"], ["ComponentObstruction177", "InitialDual"],
               ["ExitObstruction177", "FiveDual"], ["FiveObstruction177", "NineDual"],
               ["NineObstruction177", "StageDual"], ["StageObstruction177", "SplitDual"],
               ["Split177"], ["SplitObstruction177", "Delayed177"],
               ["LayerDual", "Layers177", "LayerBands177"], ["LayerObstruction177"],
               ["LayerDiagnostics177", "SharedDual", "SharedCorner"],
               ["SharedDiagnostics177", "SharedCorners177"], ["SharedObstruction177"]] + FORK_GROUPS + FIRST_GROUPS + FRINGE_GROUPS + EIGHT_GROUPS + BARE_GROUPS + POSITIVE_GROUPS + MAXIMUM_GROUPS + Z_GROUPS + SECOND_GROUPS + THIRD_GROUPS + FOURTH_GROUPS + FIFTH_GROUPS + SIXTH_GROUPS + SORTED_GROUPS + FRONTIER_GROUPS
    groups += CAPPED_GROUPS + REACH_GROUPS + PRIORITY_GROUPS + DOWN_GROUPS + NESTED_GROUPS
    with ThreadPoolExecutor(jobs) as pool:
        for group in groups:
            list(pool.map(one, group))
    print(f"Passed {sum(map(len, groups))} cap-21 modules, leanchecker={replay}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, help="Lean134 project/build directory")
    parser.add_argument("--cap19", type=Path, help="reuse previously built AdaptiveClosure oleans")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on every module")
    parser.add_argument("--arithmetic-only", action="store_true")
    args = parser.parse_args()
    cols = inputs()
    if not args.arithmetic_only and not args.deps:
        parser.error("supply --deps or --arithmetic-only")
    arithmetic()
    if not args.arithmetic_only:
        with tempfile.TemporaryDirectory(prefix="cap21-") as tmp:
            build(Path(tmp).resolve(), args.jobs, args.deps.resolve(),
                  args.cap19.resolve() if args.cap19 else None, cols, args.replay)
