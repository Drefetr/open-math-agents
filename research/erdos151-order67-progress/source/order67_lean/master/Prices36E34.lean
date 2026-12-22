import order67_lean.master.SevenFront36

/-! Integer prices for H = 36 at 34 ≤ E ≤ 40. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_e34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,126302909862,0,147353394839,0,0,[(5,132688392149)],[]⟩
 else ⟨0,0,0,0,1019205805907,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-25157896019,21050484977,126302909862,0,147353394839,437496965973,126302909862,[(10,132688392149)],[]⟩
 else (if j < 57 then ⟨0,0,-294706789679,0,126302909862,0,147353394839,0,0,[(3,132688392149)],[]⟩
 else ⟨0,0,0,0,126302909862,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-269548893659,0,126302909862,0,147353394839,163826394452,0,[(4,9605839991),(8,123082552158)],[]⟩
 else ⟨0,-17031977533077,0,0,147353394839,0,147353394839,0,0,[(3,132688392149)],[]⟩)
 else (if j < 62 then ⟨0,-16549472380003,0,0,126302909862,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-17370995608724,-42100969954,21050484977,126302909862,0,147353394839,287865499890,126302909862,[(9,132688392149)],[]⟩
 else ⟨-294706789679,0,-589413579357,0,147353394839,0,147353394839,0,0,[(3,132688392149)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-294706789679,0,0,0,147353394839,0,0,0,0,[],[]⟩
 else ⟨-294706789679,0,-564255683338,0,141063920834,0,147353394839,0,0,[(4,132688392149)],[]⟩)
 else (if j < 117 then ⟨0,-17835231073554,-294706789679,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩
 else (if j < 118 then ⟨0,-17835231073554,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨0,-17891412693898,-311649863613,0,135666513253,0,147353394839,0,0,[(7,131136681622),(10,1551710527)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-16749729144593,0,0,126302909862,0,147353394839,0,0,[(1,14033656651),(7,118654735498)],[]⟩
 else ⟨0,-16549472380003,0,0,126302909862,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-17166945283468,-83780433167,20839731607,126513663233,0,147353394839,110125590602,125038389640,[(8,132688392149)],[]⟩
 else (if j < 169 then ⟨-757817459173,0,-1094625218806,21050484977,126302909862,0,276849045845,0,0,[(2,3192741143)],[]⟩
 else ⟨-589413579357,0,0,0,126302909862,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-589413579357,0,-858962473016,0,132612316349,0,147353394839,0,0,[(1,50334999460),(4,82353392689)],[]⟩
 else ⟨-294706789679,-19238803614906,-589413579357,0,138921722837,0,147353394839,0,0,[(3,132688392149)],[]⟩)
 else (if j < 174 then ⟨-294706789679,-19163090737059,0,0,126302909862,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-294706789679,-19163090737059,-606356653292,0,126302909862,0,147353394839,0,0,[(4,132688392149)],[]⟩
 else ⟨0,-17835231073554,-294706789679,0,126302909862,0,147353394839,0,0,[(1,36786629637),(6,95901762512)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-17835231073554,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨-87197053,-17961708377522,-353750833567,10899632,147342495208,0,147353394839,0,65397790,[(7,110784745625),(10,21903646524)],[]⟩)
 else (if j < 181 then ⟨0,-16578885959360,0,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩
 else (if j < 182 then ⟨0,-16549472380003,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨0,-16970482079544,-126302909862,21050484977,126302909862,0,147353394839,0,126302909862,[(7,117260086070),(11,15428306079)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-884120369036,0,-1444203943013,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩
 else ⟨-884120369036,0,0,0,147353394839,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-884120369036,0,-1570051045373,0,126302909862,0,147353394839,0,0,[(4,132688392149)],[]⟩
 else (if j < 229 then ⟨-589413579357,-19991014604944,-896739182010,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩
 else ⟨-589413579357,-19991014604944,0,0,126302909862,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-589413579357,-19991014604944,-901063442970,0,126302909862,0,147353394839,0,0,[(1,40507613800),(4,92180778349)],[]⟩
 else ⟨-294706789679,-19163090737059,-589413579357,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩)
 else (if j < 234 then ⟨-294706789679,-19163090737059,0,0,126302909862,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-294706789679,-19163090737059,-648457623246,0,126302909862,0,147353394839,0,0,[(4,121715203100),(5,10973189049)],[]⟩
 else ⟨0,-17835231073554,-294706789679,0,126302909862,0,147353394839,0,0,[(3,132688392149)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-17961533983416,0,0,147353394839,0,0,0,0,[],[]⟩
 else ⟨-67772295738,-18097078574893,-395851803521,8471536967,138881857872,0,147353394839,0,50829221804,[(5,22956503924),(6,84114566579),(11,25617321646)],[]⟩)
 else (if j < 241 then ⟨0,-16606280139636,0,0,126302909862,0,147353394839,0,0,[(3,132688392149)],[]⟩
 else (if j < 242 then ⟨0,-16549472380003,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨0,-16970482079544,-168403879816,21050484977,126302909862,0,147353394839,0,126302909862,[(6,85387874865),(11,47300517284)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1178827158714,0,-2004287516989,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩
 else ⟨-1178827158714,0,0,0,126302909862,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-884120369036,-20818938472829,-1444203943013,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩
 else (if j < 288 then ⟨-884120369036,-20818938472829,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨-589413579357,-19991014604944,-896739182010,0,126302909862,0,147353394839,0,0,[(1,132688392149)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-589413579357,-19991014604944,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨-294706789679,-19238803614906,-589413579357,0,138921722837,0,147353394839,0,0,[(3,132688392149)],[]⟩)
 else (if j < 294 then ⟨-294706789679,-19163090737059,0,0,126302909862,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-294706789679,-19240324584260,-690558593200,0,139175217729,0,147353394839,555455657114,0,[(10,132688392149)],[]⟩
 else ⟨0,-17961533983416,-294706789679,0,147353394839,0,147353394839,0,0,[(5,132688392149)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-17835231073554,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨-168403879816,-18298341743049,-463110669495,21050484977,126302909862,0,147353394839,559627766475,126302909862,[(10,132688392149)],[]⟩)
 else (if j < 301 then ⟨0,-16675775289865,0,0,147353394839,0,147353394839,0,0,[(5,123406313873),(11,9282078276)],[]⟩
 else (if j < 302 then ⟨0,-16549472380003,0,0,126302909862,0,0,0,0,[],[]⟩
 else ⟨0,-16953049419369,-208014469745,19805294965,127548099875,0,147353394839,246348717043,118831769787,[(10,132688392149)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4016484764951,0,-2946383162323,104842157321,175199629668,126302909862,147353394839,0,0,[(1,37782292588),(5,94906099561)],[]⟩
 else ⟨1186063226865,0,0,21050484977,0,126302909862,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5673319981324,-12742095162890,-2302202514909,69894771547,175199629668,126302909862,147353394839,0,0,[(2,60232577317),(11,72455814832)],[]⟩
 else (if j < 344 then ⟨1230194031523,-3836306188012,0,0,21050484977,126302909862,0,0,0,[],[]⟩
 else ⟨6623237337136,-11307106050344,-1784466170133,33279230716,246762556272,126302909862,147353394839,0,0,[(5,120336068915),(10,12352323234)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨165992645513,-3069044950410,0,0,21050484977,126302909862,0,0,0,[],[]⟩
 else ⟨7821854260131,-10015100007418,-1223525534722,0,280041786988,126302909862,147353394839,0,0,[(4,101469620390),(11,31218771759)],[]⟩)
 else (if j < 352 then ⟨0,-2301783712807,0,0,21050484977,87148039771,0,0,0,[],[]⟩
 else (if j < 353 then ⟨8552506719687,-9178111676350,-928818745044,0,280041786988,126302909862,147353394839,0,0,[(4,132688392149)],[]⟩
 else ⟨0,-1534522475205,0,0,21050484977,46368983891,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨9262100161026,-8315885719333,-625737673421,0,273732380501,126302909862,147353394839,0,0,[(4,222538016802)],[]⟩
 else ⟨0,-767261237602,0,0,21050484977,0,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7438220646470,-339405165687,0,263563195052,126302909862,147353394839,0,0,[(4,132688392149)],[]⟩
 else (if j < 392 then ⟨0,0,0,0,21050484977,0,0,0,0,[],[]⟩
 else ⟨4303500318341,0,-3241089952001,104842157321,175199629668,126302909862,257593059162,0,0,[(11,22448727827)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨0,0,0,710411177125,0,126302909862,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6134444967557,-12756881926090,-2282382832626,34947385774,192673322555,126302909862,147353394839,0,0,[(3,86412402351),(10,46275989798)],[]⟩
 else ⟨4288507312824,-4982476155201,0,21050484977,0,126302909862,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨6983158969860,-11347813622778,-1812939114079,0,280041786988,126302909862,147353394839,0,0,[(3,118396204712),(10,14292187437)],[]⟩
 else (if j < 404 then ⟨4186883241695,-4215214917599,0,21050484977,0,126302909862,0,0,0,[],[]⟩
 else ⟨7710158537764,-10524485260600,-1518232324401,0,280041786988,126302909862,147353394839,0,0,[(3,132688392149)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨4030250488276,-3069044950410,0,0,21050484977,126302909862,0,0,0,[],[]⟩
 else ⟨8511187368693,-9814843242828,-1223525534722,0,280041786988,126302909862,147353394839,0,0,[(3,97450016921),(9,35238375228)],[]⟩)
 else (if j < 412 then ⟨2709744821586,-2428086622670,0,7016828326,14033656651,126302909862,0,0,0,[],[]⟩
 else (if j < 413 then ⟨9065237229541,-8977854911760,-928818745044,0,280041786988,126302909862,147353394839,0,0,[(3,79263847944),(8,53424544206)],[]⟩
 else ⟨13706000906704,-1534522475205,0,0,21050484977,126302909862,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨9255490727185,-8119816095715,-634111955365,0,274779165744,126302909862,147353394839,0,0,[(3,132688392149)],[]⟩
 else ⟨13971065127624,-767261237602,0,0,21050484977,126302909862,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-7226799415686,-381506135641,0,266459187839,120615800527,147353394839,0,0,[(2,132688392149)],[]⟩
 else (if j < 452 then ⟨0,0,0,0,21050484977,11453990091,0,0,0,[],[]⟩
 else ⟨6332759926336,-12871900652060,-2362795113112,0,260262996826,126302909862,147353394839,0,0,[(2,132688392149)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨6731637043470,-6002343212528,0,35084141628,0,126302909862,0,0,0,[],[]⟩
 else ⟨6701461593216,-12807972134731,-2387224989946,34947385774,245094401215,126302909862,147353394839,0,0,[(2,120783229593),(11,11905162556)],[]⟩)
 else (if j < 460 then ⟨7169200590487,-5108779065064,0,28067313303,0,126302909862,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7828376118703,-11231315106392,-1790512741657,0,268828600777,126302909862,147353394839,0,0,[(2,121397328795),(10,11291063354)],[]⟩
 else ⟨7416363897325,-4215214917599,0,21050484977,0,126302909862,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8491688595116,-10418634688079,-1505894026833,0,273872638204,126302909862,147353394839,0,0,[(2,118218798158),(10,14469593991)],[]⟩
 else ⟨7432070794572,-3321650770134,0,14033656651,7016828326,126302909862,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨9032498899631,-9612840541508,-1223525534722,0,280041786988,125866425680,147353394839,0,0,[(3,132688392149)],[]⟩
 else (if j < 472 then ⟨13411294117025,-2301783712807,0,0,21050484977,126302909862,0,0,0,[],[]⟩
 else ⟨9320221942391,-8777598147170,-928818745044,0,280041786988,126302909862,147353394839,0,0,[(3,132688392149)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨6466341189490,-1534522475205,0,0,21050484977,126302909862,0,0,0,[],[]⟩
 else ⟨8864605272435,-7962503980816,-676212925319,0,280041786988,126302909862,147353394839,0,0,[(3,106816417816),(9,25871974333)],[]⟩)
 else (if j < 480 then ⟨4026962611610,-767261237602,0,0,21050484977,126302909862,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-7122184281293,-423607105595,0,280041786988,99541121997,147353394839,0,0,[(2,92878888392),(9,39809503757)],[]⟩
 else ⟨0,0,0,0,21050484977,74582912838,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-12368952634275,-2522689586897,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨9011311873963,-6002343212528,0,35084141628,0,126302909862,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11629758709976,-1982607514118,0,0,0,280041786988,0,0,[],[]⟩
 else (if j < 520 then ⟨9611294514787,-5108779065064,0,28067313303,0,126302909862,0,0,0,[],[]⟩
 else ⟨0,-10890564785676,-1729580187653,0,0,0,280041786988,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10161626298872,-3836306188012,0,0,0,126302909862,0,0,0,[],[]⟩
 else ⟨0,-10151370861376,-1476552861188,0,0,0,280041786988,0,0,[],[]⟩)
 else (if j < 528 then ⟨10340887536475,-3069044950410,0,0,0,126302909862,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-9412176937077,-1223525534722,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨10185550780228,-2301783712807,0,0,0,126302909862,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8672983012777,-970919714998,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨13479757315755,-3297077921703,0,80116156659,0,126302909862,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7845276079839,-718313895273,0,0,0,280041786988,0,0,[],[]⟩
 else (if j < 540 then ⟨14484644708459,-767261237602,0,0,0,102958383461,0,0,0,[],[]⟩
 else ⟨0,-7122184281293,-465708075549,0,0,0,280041786988,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,126302909862,0,0,0,[],[]⟩
 else ⟨10852402036226,-7033100587513,0,81936749582,0,126302909862,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11525143575583,-2024286977331,0,0,0,280041786988,0,0,[],[]⟩
 else (if j < 580 then ⟨12006309583582,-5108779065064,0,28067313303,0,126302909862,0,0,0,[],[]⟩
 else ⟨0,-10785949651283,-1771259650866,0,0,0,280041786988,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨12821880537668,-3836306188012,0,0,42658748508,126302909862,0,0,0,[],[]⟩
 else ⟨0,-10046755726983,-1518232324401,0,0,0,280041786988,0,0,[],[]⟩)
 else (if j < 588 then ⟨13116587327347,-3321650770134,0,14033656651,103171824225,126302909862,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-9307561802684,-1265626504676,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨13411294117025,-2301783712807,0,0,73995640330,126302909862,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8568367878384,-1013020684952,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨13706000906704,-1671564888353,0,6229200598,224161131213,126302909862,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7827685611214,-760414865227,0,0,0,280041786988,0,0,[],[]⟩
 else (if j < 600 then ⟨13960817042443,-846052794250,0,0,296723487263,126302909862,0,0,0,[],[]⟩
 else ⟨0,-7122184281293,-507809045503,0,0,0,280041786988,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,257330359084,126300259717,0,0,0,[],[]⟩
 else ⟨13816009260279,-6123635883014,0,63822976928,0,84873461905,0,0,0,[],[⟨1,2,122,39822810874⟩,⟨3,1,435,81130086489⟩]⟩)
 else (if j < 641 then ⟨0,-10681334516890,-1812939114079,0,0,0,280041786988,0,0,[],[]⟩
 else (if j < 644 then ⟨15043165197747,-3789312704007,0,0,0,51067192824,0,0,0,[],[⟨2,1,286,143953093983⟩,⟨1,1,136,31200223726⟩]⟩
 else ⟨0,-9944189600975,-1560333294355,0,0,0,280041786988,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨16333257415955,-2919586891061,0,0,0,0,0,0,0,[],[⟨2,1,286,180534165042⟩]⟩
 else ⟨0,-9238688271055,-1307727474630,0,0,0,280041786988,0,0,[],[]⟩)
 else (if j < 652 then ⟨14098178268583,-2462561734261,0,14903490848,0,112668176074,0,0,0,[],[⟨2,1,286,122298337632⟩]⟩
 else (if j < 653 then ⟨0,-8533186941134,-1055121654906,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨14676337854265,-1301002185431,0,0,0,100128382295,0,0,0,[],[⟨2,1,286,127346313296⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7827685611214,-802515835182,0,0,0,280041786988,0,0,[],[]⟩
 else ⟨14518993284171,-452291341021,0,0,0,94891852767,0,0,0,[],[⟨2,1,286,131253817743⟩]⟩)
 else (if j < 661 then ⟨0,-7122184281293,-549910015457,0,0,0,280041786988,0,0,[],[]⟩
 else (if j < 701 then ⟨0,151647855051,0,2338942775,0,106840783534,0,0,0,[],[⟨1,2,122,30101358128⟩,⟨3,1,432,71465668768⟩]⟩
 else ⟨16217034682921,-4139619339424,0,0,53918658057,0,0,0,0,[],[⟨1,1,162,360043275885⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨16749425542116,-3311695471539,0,0,0,0,0,0,0,[],[⟨1,2,156,85973861678⟩,⟨1,1,162,327988072265⟩]⟩
 else ⟨16792710159823,-2409024646331,0,0,0,0,0,0,0,[],[⟨1,1,162,395275194612⟩]⟩)
 else (if j < 717 then ⟨16131806866721,-1655847735770,0,0,0,43221935977,0,0,0,[],[⟨1,1,162,370739997966⟩]⟩
 else (if j < 721 then ⟨16375561780692,-824122360514,0,0,39363185197,40088256170,0,0,0,[],[⟨1,1,162,334977747025⟩]⟩
 else ⟨0,56134626605,0,0,228776386315,52307567197,0,0,0,[],[⟨1,1,162,88513008639⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨15919586032115,-4315603962936,0,0,0,0,0,0,0,[],[⟨1,2,186,431560396294⟩]⟩
 else (if j < 769 then ⟨15865856615221,-3536595212087,0,7569089204,0,0,0,0,0,[],[⟨1,2,186,419367133899⟩]⟩
 else ⟨15427876609223,-2718728460812,0,10576435298,0,0,0,0,0,[],[⟨1,2,186,407547083177⟩]⟩))
 else (if j < 777 then ⟨14711140184037,-1972386672603,0,12778064023,0,0,0,0,0,[],[⟨1,2,186,416428284011⟩]⟩
 else (if j < 781 then ⟨12731481470184,-1128520767137,0,13047412167,0,0,0,0,0,[],[⟨1,2,186,407691437568⟩]⟩
 else ⟨0,-157815718707,0,0,352750664960,0,0,0,0,[],[]⟩))))))))

def p36_e34 : Book := ⟨36,true,false,97984960822918,-146765636050641,21151811931469,272218074087,5566510270841,1013095538247947,126302909862,21050484977,⟨108,20,24,1,0,2,0,0⟩,p36_e34Rates⟩
def p36_e34Root : AcrossRates := ⟨0,95157572747,3345672618876,553697090138,-1977357288024,4070823888449,3,40⟩
def p36_e34Exterior : FrontRates := ⟨20000000000,1406411851545,0,694163783855⟩

theorem p36_e34_upper : weightedUpper p36_e34 = -2442610266162 := by decide +kernel

theorem p36_e34_private : PrivOK p36_e34 := by
  have a : groups.all (fun p => (p36_e34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_e34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_e34Test0 : p36_e34Keys0.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_e34Test2 : p36_e34Keys2.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_e34Test4 : p36_e34Keys4.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_e34Test6 : p36_e34Keys6.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_e34Test8 : p36_e34Keys8.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_e34Test10 : p36_e34Keys10.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_e34Test12 : p36_e34Keys12.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_e34Test14 : p36_e34Keys14.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_e34Test16 : p36_e34Keys16.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_e34Test18 : p36_e34Keys18.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_e34Test20 : p36_e34Keys20.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_e34Test22 : p36_e34Keys22.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_e34Test24 : p36_e34Keys24.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_e34Test26 : p36_e34Keys26.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_e34Test28 : p36_e34Keys28.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_e34Test30 : p36_e34Keys30.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_e34Test32 : p36_e34Keys32.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_e34Test34 : p36_e34Keys34.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_e34Test36 : p36_e34Keys36.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_e34Test38 : p36_e34Keys38.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_e34Test40 : p36_e34Keys40.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_e34Test42 : p36_e34Keys42.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_e34Test44 : p36_e34Keys44.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_e34Test46 : p36_e34Keys46.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_e34Test48 : p36_e34Keys48.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_e34Test50 : p36_e34Keys50.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_e34Test52 : p36_e34Keys52.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_e34Test54 : p36_e34Keys54.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_e34Test56 : p36_e34Keys56.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_e34Test58 : p36_e34Keys58.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_e34Test60 : p36_e34Keys60.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_e34Test62 : p36_e34Keys62.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_e34Test64 : p36_e34Keys64.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_e34Test66 : p36_e34Keys66.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_e34Test68 : p36_e34Keys68.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_e34Test70 : p36_e34Keys70.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_e34Test72 : p36_e34Keys72.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_e34Test74 : p36_e34Keys74.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_e34Test76 : p36_e34Keys76.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_e34Test78 : p36_e34Keys78.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_e34Test80 : p36_e34Keys80.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_e34Test82 : p36_e34Keys82.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_e34Test84 : p36_e34Keys84.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_e34Test86 : p36_e34Keys86.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_e34Test88 : p36_e34Keys88.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_e34Test90 : p36_e34Keys90.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_e34Test92 : p36_e34Keys92.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_e34Test94 : p36_e34Keys94.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_e34Test96 : p36_e34Keys96.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_e34Test98 : p36_e34Keys98.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_e34Test100 : p36_e34Keys100.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_e34Test102 : p36_e34Keys102.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_e34Test104 : p36_e34Keys104.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_e34Test106 : p36_e34Keys106.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_e34Test108 : p36_e34Keys108.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_e34Test110 : p36_e34Keys110.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_e34Test112 : p36_e34Keys112.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_e34Test114 : p36_e34Keys114.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_e34Test116 : p36_e34Keys116.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_e34Test118 : p36_e34Keys118.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_e34Test120 : p36_e34Keys120.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_e34Test122 : p36_e34Keys122.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_e34Test124 : p36_e34Keys124.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_e34Test126 : p36_e34Keys126.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_e34Test128 : p36_e34Keys128.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_e34Test130 : p36_e34Keys130.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_e34Test132 : p36_e34Keys132.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_e34Test134 : p36_e34Keys134.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_e34Test136 : p36_e34Keys136.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_e34Test138 : p36_e34Keys138.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_e34Test140 : p36_e34Keys140.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_e34Test142 : p36_e34Keys142.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_e34Test144 : p36_e34Keys144.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_e34Test146 : p36_e34Keys146.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_e34Test148 : p36_e34Keys148.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_e34Test150 : p36_e34Keys150.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_e34Test152 : p36_e34Keys152.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_e34Test154 : p36_e34Keys154.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_e34Test156 : p36_e34Keys156.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_e34Test158 : p36_e34Keys158.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel
private def p36_e34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_e34Test160 : p36_e34Keys160.all (sevenFront36Test p36_e34 p36_e34Root p36_e34Exterior) = true := by decide +kernel

theorem p36_e34_checked : SevenFront36Checked p36_e34 p36_e34Root p36_e34Exterior := by
  apply sevenFront36_of_test
  rw [show groups = p36_e34Keys0 ++ p36_e34Keys2 ++ p36_e34Keys4 ++ p36_e34Keys6 ++ p36_e34Keys8 ++ p36_e34Keys10 ++ p36_e34Keys12 ++ p36_e34Keys14 ++ p36_e34Keys16 ++ p36_e34Keys18 ++ p36_e34Keys20 ++ p36_e34Keys22 ++ p36_e34Keys24 ++ p36_e34Keys26 ++ p36_e34Keys28 ++ p36_e34Keys30 ++ p36_e34Keys32 ++ p36_e34Keys34 ++ p36_e34Keys36 ++ p36_e34Keys38 ++ p36_e34Keys40 ++ p36_e34Keys42 ++ p36_e34Keys44 ++ p36_e34Keys46 ++ p36_e34Keys48 ++ p36_e34Keys50 ++ p36_e34Keys52 ++ p36_e34Keys54 ++ p36_e34Keys56 ++ p36_e34Keys58 ++ p36_e34Keys60 ++ p36_e34Keys62 ++ p36_e34Keys64 ++ p36_e34Keys66 ++ p36_e34Keys68 ++ p36_e34Keys70 ++ p36_e34Keys72 ++ p36_e34Keys74 ++ p36_e34Keys76 ++ p36_e34Keys78 ++ p36_e34Keys80 ++ p36_e34Keys82 ++ p36_e34Keys84 ++ p36_e34Keys86 ++ p36_e34Keys88 ++ p36_e34Keys90 ++ p36_e34Keys92 ++ p36_e34Keys94 ++ p36_e34Keys96 ++ p36_e34Keys98 ++ p36_e34Keys100 ++ p36_e34Keys102 ++ p36_e34Keys104 ++ p36_e34Keys106 ++ p36_e34Keys108 ++ p36_e34Keys110 ++ p36_e34Keys112 ++ p36_e34Keys114 ++ p36_e34Keys116 ++ p36_e34Keys118 ++ p36_e34Keys120 ++ p36_e34Keys122 ++ p36_e34Keys124 ++ p36_e34Keys126 ++ p36_e34Keys128 ++ p36_e34Keys130 ++ p36_e34Keys132 ++ p36_e34Keys134 ++ p36_e34Keys136 ++ p36_e34Keys138 ++ p36_e34Keys140 ++ p36_e34Keys142 ++ p36_e34Keys144 ++ p36_e34Keys146 ++ p36_e34Keys148 ++ p36_e34Keys150 ++ p36_e34Keys152 ++ p36_e34Keys154 ++ p36_e34Keys156 ++ p36_e34Keys158 ++ p36_e34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_e34Test0, p36_e34Test2, p36_e34Test4, p36_e34Test6, p36_e34Test8, p36_e34Test10, p36_e34Test12, p36_e34Test14, p36_e34Test16, p36_e34Test18, p36_e34Test20, p36_e34Test22, p36_e34Test24, p36_e34Test26, p36_e34Test28, p36_e34Test30, p36_e34Test32, p36_e34Test34, p36_e34Test36, p36_e34Test38, p36_e34Test40, p36_e34Test42, p36_e34Test44, p36_e34Test46, p36_e34Test48, p36_e34Test50, p36_e34Test52, p36_e34Test54, p36_e34Test56, p36_e34Test58, p36_e34Test60, p36_e34Test62, p36_e34Test64, p36_e34Test66, p36_e34Test68, p36_e34Test70, p36_e34Test72, p36_e34Test74, p36_e34Test76, p36_e34Test78, p36_e34Test80, p36_e34Test82, p36_e34Test84, p36_e34Test86, p36_e34Test88, p36_e34Test90, p36_e34Test92, p36_e34Test94, p36_e34Test96, p36_e34Test98, p36_e34Test100, p36_e34Test102, p36_e34Test104, p36_e34Test106, p36_e34Test108, p36_e34Test110, p36_e34Test112, p36_e34Test114, p36_e34Test116, p36_e34Test118, p36_e34Test120, p36_e34Test122, p36_e34Test124, p36_e34Test126, p36_e34Test128, p36_e34Test130, p36_e34Test132, p36_e34Test134, p36_e34Test136, p36_e34Test138, p36_e34Test140, p36_e34Test142, p36_e34Test144, p36_e34Test146, p36_e34Test148, p36_e34Test150, p36_e34Test152, p36_e34Test154, p36_e34Test156, p36_e34Test158, p36_e34Test160]

end Erdos151.Order67.Master
