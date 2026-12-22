import order67_lean.master.CleanCheck

/-! Integer prices for H = 39 at 54 ≤ E ≤ 88. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p39_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-9839413919828,0,2026894760,0,23189650292,0,0,[],[]⟩
 else ⟨0,0,0,10000000000000,5557442668,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-3864385684,3820176249,2026894760,0,5847071010,0,1933333333,[(10,4747899799)],[]⟩
 else (if j < 57 then ⟨0,-10000000000000,-9851108061848,1273392083,2026894760,0,27561199182,0,0,[],[]⟩
 else ⟨-533365473623,-10000000000000,0,0,2026894760,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-15280704998,-10000000000000,-15558527704,3820176249,2026894760,0,5847071010,0,0,[(9,4644194712)],[]⟩
 else ⟨-10000000000000,-1055537100240,-9847054272327,0,2026894760,0,14416146263,0,0,[],[]⟩)
 else (if j < 62 then ⟨-10000000000000,-541473052665,0,0,2026894760,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨-10000000000000,-193012130297,-10216609622,3820176249,2026894760,0,5847071010,0,1933333333,[(9,4692988289)],[]⟩
 else ⟨-6600573687,-10000000000000,-9862802203868,1273392083,2026894760,0,30410809502,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-257982736812,-10000000000000,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-19334494519,-10000000000000,-27252669724,3820176249,2026894760,0,5847071010,0,0,[(8,4514563352)],[]⟩)
 else (if j < 117 then ⟨-2546784166,-1048989898409,-9858748414347,1273392083,2026894760,0,17441911194,0,0,[],[]⟩
 else (if j < 118 then ⟨-2546784166,-521526268498,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-15280704998,-295122093837,-21910751641,3820176249,2026894760,0,5847071010,0,0,[(8,4932785318)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨-10000000000000,-525264289262,-9854694624826,0,2026894760,0,15032127514,0,0,[],[]⟩
 else ⟨-10000000000000,-266090315853,0,0,2026894760,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨-10000000000000,-188378682923,-16246801419,3787973035,2026894760,0,5847071010,0,1933333333,[(8,4632399705)],[]⟩
 else (if j < 169 then ⟨-20683214061,-10000000000000,-9874496345888,3143908755,2026894760,0,39455789312,0,0,[],[]⟩
 else ⟨-166188491208,-10000000000000,0,0,2026894760,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-23388284040,-10000000000000,-38946811743,3820176249,2026894760,0,5847071010,149017594362,0,[(7,25636122228)],[]⟩
 else ⟨-16629424540,-1094427938677,-9870442556367,3143908755,2026894760,0,22505928123,0,0,[],[]⟩)
 else (if j < 174 then ⟨-9147357853,-488378336958,0,0,2026894760,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-19334494519,-224002523752,-33604893661,3820176249,2026894760,0,5847071010,83527643958,0,[(7,16758382987)],[]⟩
 else ⟨-12575635019,-569716944931,-9866388766846,3143908755,2026894760,0,22911307075,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-5093568333,-254843531687,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-15280704998,-202436706355,-28262975579,3820176249,2026894760,0,5847071010,35549721431,0,[(7,9967128654)],[]⟩)
 else (if j < 181 then ⟨-10000000000000,-348096031435,-9862334977325,0,2026894760,0,15771305015,0,0,[],[]⟩
 else (if j < 182 then ⟨-10000000000000,-174296070249,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-184904551255,-22921057497,3820176249,2026894760,0,5847071010,0,1933333333,[(7,4536098259)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-32441762509,-10000000000000,-9886190487908,3160010362,2026894760,0,45284160092,0,0,[],[]⟩
 else ⟨-120291368406,-10000000000000,0,0,2026894760,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-35082426059,-10000000000000,-50640953763,3820176249,2026894760,0,5847071010,387618682619,0,[(6,68728783044)],[]⟩
 else (if j < 229 then ⟨-28387972988,-1079758115833,-9882136698387,3160010362,2026894760,0,23750175309,0,0,[],[]⟩
 else ⟨-15747931541,-442029258043,0,0,2026894760,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-31028636539,-237539345949,-45299035681,3820176249,2026894760,0,5847071010,253507973073,0,[(6,46934627406)],[]⟩
 else ⟨-26974847018,-580813498249,-9881947294550,3820176249,2026894760,0,25531662546,0,0,[],[]⟩)
 else (if j < 234 then ⟨-11694142020,-236996173833,0,0,2026894760,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-26974847018,-225838466084,-39957117599,3820176249,2026894760,0,5847071010,134691444214,0,[(6,27205062962)],[]⟩
 else ⟨-20280393946,-397462090995,-9874029119345,3160010362,2026894760,0,24651017424,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-7640352499,-165949286083,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-22921057497,-202436706355,-34615199517,3820176249,2026894760,0,5847071010,68205068971,1933333333,[(6,15712751867)],[]⟩)
 else (if j < 241 then ⟨-10000000000000,-259101248354,-9869975329824,0,2026894760,0,16674744184,0,0,[],[]⟩
 else (if j < 242 then ⟨-10000000000000,-128398947447,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-183199688635,-30096447463,3742682494,2026894760,0,5847071010,0,1933333333,[(6,4277836169)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-44200310956,-10000000000000,-9897884629927,3176111969,2026894760,0,52901957556,0,0,[],[]⟩
 else ⟨-92753094725,-10000000000000,0,0,2026894760,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-42722778558,-1068538380037,-9897695226091,3820176249,2026894760,0,26754628922,0,0,[],[]⟩
 else (if j < 288 then ⟨-27442073560,-362104758423,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-36092731915,-557425317504,-9889777050886,3176111969,2026894760,0,25812207981,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-23388284040,-204907889794,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-34615199517,-405605891575,-9889587647049,3820176249,2026894760,0,27768076302,0,0,[],[]⟩)
 else (if j < 294 then ⟨-28598308983,-143630530927,0,0,2026894760,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-34615199517,-227674408416,-46309341537,3820176249,2026894760,0,8596192250,10000000000000,0,[(5,2004078039328)],[]⟩
 else ⟨-27985152873,-310440564342,-9881669471844,3176111969,2026894760,0,26825655361,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-15280704998,-120228771198,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-63672804426,-204272648687,-42255552016,3820176249,2026894760,0,5847071010,10000000000000,0,[(5,2003267281424)],[]⟩)
 else (if j < 301 then ⟨-10000000000000,-205252658921,-9877615682323,0,2026894760,0,17804043145,0,0,[],[]⟩
 else (if j < 302 then ⟨-10000000000000,-100860673766,0,0,2026894760,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-173311394203,-34337376811,3176111969,2670959041,0,5847071010,10000000000000,1933333333,[(5,2002229895310)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-407531267,-10000000000000,-9980975480503,10124907179,0,0,68290201815,0,0,[(4,2464869148590)],[]⟩
 else ⟨-1559087625,-10000000000000,0,322222222,0,2026894760,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3646258254,-1300526292652,-9976921690982,10124907179,0,2026894760,5847071010,0,0,[(4,2465882595970)],[]⟩
 else (if j < 344 then ⟨82067737905,-427800794319,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else ⟨7700047774,-533239182459,-9972867901461,10124907179,0,2026894760,33346406431,0,0,[(4,2464869148590)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨86121527426,-185027896769,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else ⟨11753837295,-364508361488,-9968814111941,10124907179,0,2026894760,33925519220,0,0,[(4,2463855701210)],[]⟩)
 else (if j < 352 then ⟨90175316947,-101401071239,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-16211504933,-262106490368,-9964760322420,10124907179,0,2026894760,34504632008,0,0,[(4,2462842253829)],[]⟩
 else ⟨94229106468,-57560763713,0,322222222,0,2026894760,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨44096730425,-183978451495,-9936471218811,7095492918,0,2026894760,28159369343,0,0,[(4,2464858220710)],[]⟩
 else ⟨98282895988,-29635063389,0,322222222,0,2026894760,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨-10000000000000,-143934282812,-9924627453775,5797163665,0,2026894760,18194049099,0,0,[(4,2465792267209)],[]⟩
 else (if j < 392 then ⟨-10000000000000,-9666666667,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else ⟨-4461320788,-10000000000000,-9992514635012,10124907179,0,0,95819924117,0,0,[(3,3283588644837)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-199604075874,-10000000000000,0,33790037724,0,2026894760,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-407531267,-1420376510295,-9988460845491,10124907179,0,1743545875,5847071010,0,0,[(3,3284562109497)],[]⟩
 else ⟨78013948384,-442836847500,0,322222222,0,1743545875,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨3646258254,-580700826192,-9984407055970,10124907179,0,1824053910,37116175651,0,0,[(3,3283318190370)],[]⟩
 else (if j < 404 then ⟨82067737905,-199736384724,0,322222222,0,1824053910,0,0,0,[],[]⟩
 else ⟨5742722735,-282955825002,-9980353266450,10124907179,0,2026894760,59834755090,0,0,[(3,3282237381663)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨86121527426,-116215058878,0,322222222,0,1904561945,0,0,0,[],[]⟩
 else ⟨-38778546918,-271507988863,-9976299476929,10124907179,0,2026894760,38332211591,0,0,[(3,3280886118490)],[]⟩)
 else (if j < 412 then ⟨90175316947,-72325081982,0,322222222,0,1974532569,0,0,0,[],[]⟩
 else (if j < 413 then ⟨15807626816,-260060152724,-9972245687408,10124907179,0,2026894760,34538072878,0,0,[(3,3279534855316)],[]⟩
 else ⟨93181862644,-43696380108,0,322222222,0,2026894760,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨54483364445,-152798631796,-9936321595795,5797163665,718606688,2026894760,26282402773,0,0,[(2,6414362555),(3,3278678605962)],[]⟩
 else ⟨97235652164,-22910234409,0,322222222,0,2026894760,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨-10000000000000,-145629346791,-9932267806274,5797163665,1437213375,2026894760,16428503404,0,0,[(3,3279687299992)],[]⟩
 else (if j < 452 then ⟨-10000000000000,-6904761905,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else ⟨-4461320788,-1521958858629,-10000000000000,10124907179,0,1266023844,5847071010,0,0,[(2,4921532790259)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨73960158864,-435721568451,0,322222222,0,1266023844,0,0,0,[],[]⟩
 else ⟨-407531267,-790775252954,-9995946210479,10124907179,0,1346531879,5847071010,0,0,[(2,4919666911569)],[]⟩)
 else (if j < 460 then ⟨78013948384,-199116474588,0,322222222,0,1346531879,0,0,0,[],[]⟩
 else (if j < 461 then ⟨3646258254,-292357323498,-9991892420958,10124907179,0,1427039914,81507737803,0,0,[(2,4917801032878)],[]⟩
 else ⟨82067737905,-117760271713,0,322222222,0,1427039914,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-609501203,-280909487358,-9987838631438,10124907179,0,2026894760,61940817858,0,0,[(2,4916973847810)],[]⟩
 else ⟨77055883757,-80174416684,0,416734059,0,2026894760,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨4732416880,-269461651219,-9983784841917,10124907179,0,2026894760,44074965401,0,0,[(2,4914946953050)],[]⟩
 else (if j < 472 then ⟨81487720624,-51761418283,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else ⟨33069748963,-193635949573,-9956735638395,7250480429,1437213375,2026894760,37025305683,0,0,[(2,4912920058289)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨85541510145,-32255754812,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else ⟨50038201152,-157432536078,-9946868581821,5797163665,2890530138,2026894760,29692014171,0,0,[(2,4910893163529)],[]⟩)
 else (if j < 480 then ⟨56617439020,-12453789521,0,322222222,0,2026894760,0,0,0,[],[]⟩
 else (if j < 481 then ⟨-10000000000000,-121229122583,-9939908158773,4343846902,4343846902,2026894760,25915051567,0,0,[(2,4910319585532)],[]⟩
 else ⟨-10000000000000,0,0,0,322222222,2026894760,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨-69813517094,-501871924467,0,18293931717,0,869009848,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 520 then ⟨80591726162,-113365239173,0,0,0,949517883,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨84645515683,-72744437430,0,0,0,1030025918,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 528 then ⟨71726531774,-50276860476,0,0,0,1994691546,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨75780321294,-33299650893,0,0,0,1994691546,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨79125640106,-20290874590,0,0,0,2026894760,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 540 then ⟨61337895208,-6653789521,0,0,0,2026894760,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨-10000000000000,0,0,0,0,2026894760,0,0,0,[],[]⟩
 else ⟨-216922841523,-942405869760,0,36682597271,0,471995852,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 580 then ⟨45689450422,-155282526348,0,4362784467,0,552503887,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨84645515683,-47770492416,0,0,0,633011922,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 588 then ⟨62879407046,-36774984071,0,140676987,0,2026894760,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨67495904515,-23223568060,0,0,0,2026894760,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨69137895208,-13307579042,0,0,0,2026894760,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 600 then ⟨75603483556,-6653789521,0,0,998525147,2026894760,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨-10000000000000,0,0,0,1300000000,2026894760,0,0,0,[],[]⟩
 else ⟨70911636719,-106103259470,0,2504337418,0,155489891,0,0,0,[],[⟨1,2,122,1725768316⟩]⟩)
 else (if j < 641 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 644 then ⟨89768085196,-51684348210,0,736874179,0,235997926,0,0,0,[],[⟨1,2,122,1836260492⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨69717105889,-26169958956,0,0,0,1706634161,0,0,0,[],[⟨1,2,122,1251688567⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 652 then ⟨65845474249,-18151290796,0,0,0,2026894760,0,0,0,[],[⟨1,2,122,998320372⟩]⟩
 else (if j < 653 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨71338482706,-11543438722,0,0,0,2026894760,0,0,0,[],[⟨1,2,122,1238190195⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨77397215592,-5501311078,0,0,0,2026894760,0,0,0,[],[⟨1,2,122,1572347423⟩]⟩)
 else (if j < 661 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 701 then ⟨-10000000000000,483253981,0,0,0,2026894760,0,0,0,[],[⟨1,2,122,1763157586⟩]⟩
 else ⟨96669843787,-78699764975,0,917971166,0,0,0,0,0,[],[⟨1,2,156,5850439932⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨97023132354,-33680090358,0,0,0,0,0,0,0,[],[⟨1,2,156,4210011295⟩]⟩
 else ⟨100800165735,-24141213030,0,0,0,0,0,0,0,[],[⟨1,1,162,4023535505⟩]⟩)
 else (if j < 717 then ⟨60262270527,-16094142020,0,0,0,2026894760,0,0,0,[],[⟨1,1,162,1996640745⟩]⟩
 else (if j < 721 then ⟨37755613445,-11403635227,0,0,241068733,2026894760,0,0,0,[],[⟨1,1,162,2314999381⟩]⟩
 else ⟨-10000000000000,-17562265051,0,0,0,2026894760,0,0,0,[],[⟨1,1,162,4378399666⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨78246582589,-75945851477,0,917971166,0,0,0,0,0,[],[⟨1,2,186,5391454349⟩]⟩
 else (if j < 769 then ⟨73319287674,-39459750131,0,0,0,0,0,0,0,[],[⟨1,2,186,4932468766⟩]⟩
 else ⟨79549790564,-44163156642,0,0,0,0,0,0,0,[],[⟨1,2,186,6572897404⟩]⟩))
 else (if j < 777 then ⟨80442883188,-33331194967,0,0,0,0,0,0,0,[],[⟨1,2,186,6271405018⟩]⟩
 else (if j < 781 then ⟨98812651102,-22499233291,0,0,0,0,0,0,0,[],[⟨1,2,186,5969912632⟩]⟩
 else ⟨-10000000000000,-18111317707,0,0,0,1023168822,0,0,0,[],[⟨1,2,186,4700749248⟩]⟩))))))))

def p39_clean54 : Book := ⟨39,true,false,70412213164,-866961056244,108236910013,-9843278305512,4371428571,10000000000021,2026894760,322222222,⟨123,17,14,0,0,1,0,0⟩,p39_clean54Rates⟩
def p39_clean54Root : AcrossRates := ⟨0,0,0,0,-9980102553231,9980102553231,0,88⟩

theorem p39_clean54_upper : weightedUpper p39_clean54 = -94366716792 := by decide +kernel

theorem p39_clean54_private : PrivOK p39_clean54 := by
  have a : groups.all (fun p => (p39_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p39_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p39_clean54Test0 : p39_clean54Keys0.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p39_clean54Test2 : p39_clean54Keys2.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p39_clean54Test4 : p39_clean54Keys4.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p39_clean54Test6 : p39_clean54Keys6.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p39_clean54Test8 : p39_clean54Keys8.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p39_clean54Test10 : p39_clean54Keys10.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p39_clean54Test12 : p39_clean54Keys12.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p39_clean54Test14 : p39_clean54Keys14.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p39_clean54Test16 : p39_clean54Keys16.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p39_clean54Test18 : p39_clean54Keys18.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p39_clean54Test20 : p39_clean54Keys20.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p39_clean54Test22 : p39_clean54Keys22.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p39_clean54Test24 : p39_clean54Keys24.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p39_clean54Test26 : p39_clean54Keys26.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p39_clean54Test28 : p39_clean54Keys28.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p39_clean54Test30 : p39_clean54Keys30.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p39_clean54Test32 : p39_clean54Keys32.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p39_clean54Test34 : p39_clean54Keys34.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p39_clean54Test36 : p39_clean54Keys36.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p39_clean54Test38 : p39_clean54Keys38.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p39_clean54Test40 : p39_clean54Keys40.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p39_clean54Test42 : p39_clean54Keys42.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p39_clean54Test44 : p39_clean54Keys44.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p39_clean54Test46 : p39_clean54Keys46.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p39_clean54Test48 : p39_clean54Keys48.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p39_clean54Test50 : p39_clean54Keys50.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p39_clean54Test52 : p39_clean54Keys52.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p39_clean54Test54 : p39_clean54Keys54.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p39_clean54Test56 : p39_clean54Keys56.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p39_clean54Test58 : p39_clean54Keys58.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p39_clean54Test60 : p39_clean54Keys60.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p39_clean54Test62 : p39_clean54Keys62.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p39_clean54Test64 : p39_clean54Keys64.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p39_clean54Test66 : p39_clean54Keys66.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p39_clean54Test68 : p39_clean54Keys68.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p39_clean54Test70 : p39_clean54Keys70.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p39_clean54Test72 : p39_clean54Keys72.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p39_clean54Test74 : p39_clean54Keys74.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p39_clean54Test76 : p39_clean54Keys76.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p39_clean54Test78 : p39_clean54Keys78.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p39_clean54Test80 : p39_clean54Keys80.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p39_clean54Test82 : p39_clean54Keys82.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p39_clean54Test84 : p39_clean54Keys84.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p39_clean54Test86 : p39_clean54Keys86.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p39_clean54Test88 : p39_clean54Keys88.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p39_clean54Test90 : p39_clean54Keys90.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p39_clean54Test92 : p39_clean54Keys92.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p39_clean54Test94 : p39_clean54Keys94.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p39_clean54Test96 : p39_clean54Keys96.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p39_clean54Test98 : p39_clean54Keys98.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p39_clean54Test100 : p39_clean54Keys100.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p39_clean54Test102 : p39_clean54Keys102.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p39_clean54Test104 : p39_clean54Keys104.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p39_clean54Test106 : p39_clean54Keys106.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p39_clean54Test108 : p39_clean54Keys108.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p39_clean54Test110 : p39_clean54Keys110.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p39_clean54Test112 : p39_clean54Keys112.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p39_clean54Test114 : p39_clean54Keys114.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p39_clean54Test116 : p39_clean54Keys116.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p39_clean54Test118 : p39_clean54Keys118.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p39_clean54Test120 : p39_clean54Keys120.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p39_clean54Test122 : p39_clean54Keys122.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p39_clean54Test124 : p39_clean54Keys124.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p39_clean54Test126 : p39_clean54Keys126.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p39_clean54Test128 : p39_clean54Keys128.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p39_clean54Test130 : p39_clean54Keys130.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p39_clean54Test132 : p39_clean54Keys132.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p39_clean54Test134 : p39_clean54Keys134.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p39_clean54Test136 : p39_clean54Keys136.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p39_clean54Test138 : p39_clean54Keys138.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p39_clean54Test140 : p39_clean54Keys140.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p39_clean54Test142 : p39_clean54Keys142.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p39_clean54Test144 : p39_clean54Keys144.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p39_clean54Test146 : p39_clean54Keys146.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p39_clean54Test148 : p39_clean54Keys148.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p39_clean54Test150 : p39_clean54Keys150.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p39_clean54Test152 : p39_clean54Keys152.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p39_clean54Test154 : p39_clean54Keys154.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p39_clean54Test156 : p39_clean54Keys156.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p39_clean54Test158 : p39_clean54Keys158.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel
private def p39_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p39_clean54Test160 : p39_clean54Keys160.all (cleanTest p39_clean54 p39_clean54Root) = true := by decide +kernel

theorem p39_clean54_checked : CleanChecked p39_clean54 p39_clean54Root := by
  apply clean_of_test
  rw [show groups = p39_clean54Keys0 ++ p39_clean54Keys2 ++ p39_clean54Keys4 ++ p39_clean54Keys6 ++ p39_clean54Keys8 ++ p39_clean54Keys10 ++ p39_clean54Keys12 ++ p39_clean54Keys14 ++ p39_clean54Keys16 ++ p39_clean54Keys18 ++ p39_clean54Keys20 ++ p39_clean54Keys22 ++ p39_clean54Keys24 ++ p39_clean54Keys26 ++ p39_clean54Keys28 ++ p39_clean54Keys30 ++ p39_clean54Keys32 ++ p39_clean54Keys34 ++ p39_clean54Keys36 ++ p39_clean54Keys38 ++ p39_clean54Keys40 ++ p39_clean54Keys42 ++ p39_clean54Keys44 ++ p39_clean54Keys46 ++ p39_clean54Keys48 ++ p39_clean54Keys50 ++ p39_clean54Keys52 ++ p39_clean54Keys54 ++ p39_clean54Keys56 ++ p39_clean54Keys58 ++ p39_clean54Keys60 ++ p39_clean54Keys62 ++ p39_clean54Keys64 ++ p39_clean54Keys66 ++ p39_clean54Keys68 ++ p39_clean54Keys70 ++ p39_clean54Keys72 ++ p39_clean54Keys74 ++ p39_clean54Keys76 ++ p39_clean54Keys78 ++ p39_clean54Keys80 ++ p39_clean54Keys82 ++ p39_clean54Keys84 ++ p39_clean54Keys86 ++ p39_clean54Keys88 ++ p39_clean54Keys90 ++ p39_clean54Keys92 ++ p39_clean54Keys94 ++ p39_clean54Keys96 ++ p39_clean54Keys98 ++ p39_clean54Keys100 ++ p39_clean54Keys102 ++ p39_clean54Keys104 ++ p39_clean54Keys106 ++ p39_clean54Keys108 ++ p39_clean54Keys110 ++ p39_clean54Keys112 ++ p39_clean54Keys114 ++ p39_clean54Keys116 ++ p39_clean54Keys118 ++ p39_clean54Keys120 ++ p39_clean54Keys122 ++ p39_clean54Keys124 ++ p39_clean54Keys126 ++ p39_clean54Keys128 ++ p39_clean54Keys130 ++ p39_clean54Keys132 ++ p39_clean54Keys134 ++ p39_clean54Keys136 ++ p39_clean54Keys138 ++ p39_clean54Keys140 ++ p39_clean54Keys142 ++ p39_clean54Keys144 ++ p39_clean54Keys146 ++ p39_clean54Keys148 ++ p39_clean54Keys150 ++ p39_clean54Keys152 ++ p39_clean54Keys154 ++ p39_clean54Keys156 ++ p39_clean54Keys158 ++ p39_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p39_clean54Test0, p39_clean54Test2, p39_clean54Test4, p39_clean54Test6, p39_clean54Test8, p39_clean54Test10, p39_clean54Test12, p39_clean54Test14, p39_clean54Test16, p39_clean54Test18, p39_clean54Test20, p39_clean54Test22, p39_clean54Test24, p39_clean54Test26, p39_clean54Test28, p39_clean54Test30, p39_clean54Test32, p39_clean54Test34, p39_clean54Test36, p39_clean54Test38, p39_clean54Test40, p39_clean54Test42, p39_clean54Test44, p39_clean54Test46, p39_clean54Test48, p39_clean54Test50, p39_clean54Test52, p39_clean54Test54, p39_clean54Test56, p39_clean54Test58, p39_clean54Test60, p39_clean54Test62, p39_clean54Test64, p39_clean54Test66, p39_clean54Test68, p39_clean54Test70, p39_clean54Test72, p39_clean54Test74, p39_clean54Test76, p39_clean54Test78, p39_clean54Test80, p39_clean54Test82, p39_clean54Test84, p39_clean54Test86, p39_clean54Test88, p39_clean54Test90, p39_clean54Test92, p39_clean54Test94, p39_clean54Test96, p39_clean54Test98, p39_clean54Test100, p39_clean54Test102, p39_clean54Test104, p39_clean54Test106, p39_clean54Test108, p39_clean54Test110, p39_clean54Test112, p39_clean54Test114, p39_clean54Test116, p39_clean54Test118, p39_clean54Test120, p39_clean54Test122, p39_clean54Test124, p39_clean54Test126, p39_clean54Test128, p39_clean54Test130, p39_clean54Test132, p39_clean54Test134, p39_clean54Test136, p39_clean54Test138, p39_clean54Test140, p39_clean54Test142, p39_clean54Test144, p39_clean54Test146, p39_clean54Test148, p39_clean54Test150, p39_clean54Test152, p39_clean54Test154, p39_clean54Test156, p39_clean54Test158, p39_clean54Test160]

end Erdos151.Order67.Master
