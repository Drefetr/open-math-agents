import order67_lean.master.MiddleRows

/-! Integer prices for H = 32, with 30 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p32_e40Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,23666307,0,789917617,0,0,[],[]⟩
 else ⟨0,0,0,0,1576390332,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,3656773,23666307,0,27610692,0,21940639,[(10,968538955)],[]⟩
 else (if j < 57 then ⟨0,0,-51605698,0,23666307,0,858844043,0,0,[],[]⟩
 else ⟨-181348675208,0,0,0,23666307,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-54646161,0,23666307,0,114854406,0,0,[(9,947322158)],[]⟩
 else ⟨0,-75078604862,0,0,23666307,0,27610692,0,0,[(4,75425274),(9,564814353)],[]⟩)
 else (if j < 62 then ⟨0,-181443340437,0,0,23666307,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-9439497491,-7888769,3944385,23666307,0,27610692,0,23666307,[(9,1074417770)],[]⟩
 else ⟨-55221384,0,-103211396,0,23666307,0,939537372,0,0,[(10,295560724)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-81974337604,0,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨-55221384,0,-109292322,0,23666307,0,253267071,0,0,[(8,911718804)],[]⟩)
 else (if j < 117 then ⟨0,-61233555201,-51605698,0,23666307,0,144000733,0,0,[(8,523849586)],[]⟩
 else (if j < 118 then ⟨0,-164043340437,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨0,-11432544099,-61959708,0,23666307,0,108580891,0,0,[(8,1066651621)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-35370763127,0,0,23666307,0,27610692,0,0,[(8,670692305)],[]⟩
 else ⟨0,-82069002833,0,0,23666307,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-9392164876,-15777538,3944385,23666307,0,27610692,0,23666307,[(8,1207269608)],[]⟩
 else (if j < 169 then ⟨-110442768,0,-157775383,0,23666307,0,866499491,0,0,[(4,418814867)],[]⟩
 else ⟨-48849558403,0,0,0,23666307,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-110442768,0,-163938484,0,23666307,0,448596179,0,0,[(7,859069262)],[]⟩
 else ⟨-55221384,-14437916421,-103211396,0,23666307,0,807746674,0,0,[(7,422229606)],[]⟩)
 else (if j < 174 then ⟨-55221384,-146532897669,0,0,23666307,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-55221384,-26048006106,-116605869,0,23666307,0,27610692,0,0,[(7,1043009140)],[]⟩
 else ⟨0,-29653452156,-51605698,0,23666307,0,71949626,0,0,[(7,595900694)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-73369002833,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨0,-11432544099,-69273254,0,23666307,0,91966560,0,0,[(7,1217290668)],[]⟩)
 else (if j < 181 then ⟨0,-20859320852,0,0,23666307,0,27610692,0,0,[(7,763720944)],[]⟩
 else (if j < 182 then ⟨0,-48944223632,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨0,-9344832261,-23666307,3944385,23666307,0,27610692,0,23666307,[(7,1378079114)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-165664152,0,-212996767,0,23666307,0,1132982264,0,0,[(5,79113818)],[]⟩
 else ⟨-32287168802,0,0,0,23666307,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-165664152,0,-218584645,0,23666307,0,797468812,0,0,[(6,788869872)],[]⟩
 else (if j < 229 then ⟨-110442768,-16472251983,-157775383,0,23666307,0,806993802,0,0,[(6,279209911)],[]⟩
 else ⟨-110442768,-128912012134,0,0,23666307,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-110442768,-16472251983,-171252030,0,23666307,0,442462791,0,0,[(6,1003466397)],[]⟩
 else ⟨-55221384,-14437916421,-103211396,0,23666307,0,554886102,0,0,[(6,492601207)],[]⟩)
 else (if j < 234 then ⟨-55221384,-64613781449,0,0,23666307,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-55221384,-14437916421,-123919415,0,23666307,0,177416505,0,0,[(6,1218062921)],[]⟩
 else ⟨0,-11432544099,-51605698,0,23666307,0,451576532,0,0,[(6,691968837)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-43144223632,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨0,-11432544099,-76586800,0,23666307,0,68537007,0,0,[(6,1418142732)],[]⟩)
 else (if j < 241 then ⟨0,-13589794368,0,0,23666307,0,27610692,0,0,[(6,827157109)],[]⟩
 else (if j < 242 then ⟨0,-32381834032,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨0,-9330632477,-31555077,3944385,23666307,0,28363711,0,23666307,[(6,1546537897)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-220885536,0,-1153128318,0,23666307,0,1065328064,0,0,[],[]⟩
 else ⟨-22349735042,0,0,0,23666307,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-165664152,-19057326226,-212996767,0,23666307,0,741803431,0,0,[(7,56509870)],[]⟩
 else (if j < 288 then ⟨-165664152,-111180683830,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨-110442768,-16445705312,-158169821,0,23863527,0,360731112,0,0,[(5,335288556)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-110442768,-55803338682,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨-55221384,-14440546011,-103211396,0,23995006,0,76465912,0,0,[(5,591384407)],[]⟩)
 else (if j < 294 then ⟨-55221384,-37307409376,0,0,23666307,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-55221384,-14437916421,-131232962,0,23666307,0,73767136,0,0,[(10,594083184)],[]⟩
 else ⟨0,-11460154791,-55221384,0,27610692,0,27610692,0,0,[(5,736492680)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-28031834032,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨-31555077,-11519320559,-86776460,3944385,23666307,0,27610692,0,23666307,[(10,640239628)],[]⟩)
 else (if j < 301 then ⟨0,-9250364251,0,0,25802849,0,27610692,0,0,[(5,859000839)],[]⟩
 else (if j < 302 then ⟨0,-22444400271,0,0,23666307,0,0,0,0,[],[]⟩
 else ⟨0,-9316432692,-39443846,3944385,23666307,0,27610692,0,23666307,[(10,640239628)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4790692309,0,-10836780340,477872817,0,23666307,1299386428,0,0,[],[]⟩
 else ⟨-8507982404,0,0,3944385,0,23666307,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4841772089,-17915975613,-9229206855,477938556,189911763,23666307,1359503701,0,0,[(4,26626102)],[]⟩
 else (if j < 344 then ⟨8620183076,-94273945409,0,5637183,0,23666307,0,0,0,[],[]⟩
 else ⟨6016206924,-12303161052,-7774064736,337584914,330265405,23666307,856374759,0,0,[(10,176651479)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8663242608,-42969947281,0,6705454,0,23666307,0,0,0,[],[]⟩
 else ⟨6548740365,-9256162726,-7237915609,277468946,390381373,23666307,475333495,0,0,[(4,805547684)],[]⟩)
 else (if j < 352 then ⟨8721619500,-25832249538,0,3944385,0,23666307,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6571420577,-7409249806,-7211619712,281084632,386765687,23666307,219452874,0,0,[(4,983317339)],[]⟩
 else ⟨8768952114,-17241114893,0,3944385,0,23666307,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨8129706847,-3046062659,-6033619270,92749561,575100759,23666307,206721009,0,0,[(4,1356653437)],[]⟩
 else ⟨8816284729,-12067501061,0,3944385,0,23666307,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-665174282,-5331320907,0,643397573,23666307,137301827,0,0,[(2,70888564),(4,1333500049)],[]⟩
 else (if j < 392 then ⟨0,-8536907891,0,0,3944385,23666307,0,0,0,[],[]⟩
 else ⟨3599505260,0,-15302841870,667653100,197219,0,2262924606,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-4806842061,0,0,3944385,0,23666307,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4790166391,-20931338514,-10458403088,477938556,189911763,23666307,1706180830,0,0,[],[]⟩
 else ⟨8561346007,-85219697929,0,6541104,0,23666307,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5950138482,-14876948108,-7843748864,339392757,328457562,23666307,1187911101,0,0,[(2,237594241)],[]⟩
 else (if j < 404 then ⟨8604405538,-38506591092,0,7609375,0,23666307,0,0,0,[],[]⟩
 else ⟨7908930054,-7571353226,-6227059081,100994523,566855797,23666307,830615679,0,0,[(3,880125934)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨8647465070,-22906849125,0,8677646,0,23666307,0,0,0,[],[]⟩
 else ⟨8690524601,-4299954227,-5451854726,9745917,613173726,23666307,430863721,0,0,[(3,1216094536)],[]⟩)
 else (if j < 412 then ⟨8713730730,-15041936884,0,3944385,0,23666307,0,0,0,[],[]⟩
 else (if j < 413 then ⟨8776840883,-3159415383,-5525374878,0,667850320,23666307,284727927,0,0,[(3,1379722026)],[]⟩
 else ⟨8761063345,-10328669453,0,3944385,0,23666307,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨8823121662,-1888890824,-5478699660,262959,667587361,23666307,160618963,0,0,[(2,197832250),(3,1358357378)],[]⟩
 else ⟨8824173498,-7107603474,0,0,3944385,23666307,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-665958284,-5427554140,0,667455881,23666307,242417020,0,0,[(2,85554914),(3,1417562876)],[]⟩
 else (if j < 452 then ⟨0,-4847412874,0,0,3944385,23666307,0,0,0,[],[]⟩
 else ⟨5117221611,-23946701415,-11888768957,477938556,189911763,0,2379235678,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨8940730062,-75803717514,0,0,3944385,0,0,0,0,[],[]⟩
 else ⟨7319471632,-14497365700,-7231893671,209108016,458742303,0,1970028611,0,0,[],[]⟩)
 else (if j < 460 then ⟨8545568468,-34006091948,0,8513297,0,23666307,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7493397541,-10641965772,-6547994204,146485375,521364945,23666307,1092663958,0,0,[(10,117070377)],[]⟩
 else ⟨8588628000,-19949028063,0,9581568,0,23666307,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8631687531,-6177188383,-5684990973,10649838,657200481,23666307,702844901,0,0,[(2,1201425570)],[]⟩
 else ⟨8631687531,-12898966355,0,10649838,0,23666307,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨8721619500,-4385762836,-5573101931,0,667850320,23666307,362182591,0,0,[(2,1425596247)],[]⟩
 else (if j < 472 then ⟨8721619500,-8495172616,0,0,3944385,23666307,0,0,0,[],[]⟩
 else ⟨8768426196,-3113660522,-5525900795,131479,667718840,23666307,125589098,0,0,[(2,1591513004)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨8768952114,-5659891929,0,0,3944385,23666307,0,0,0,[],[]⟩
 else ⟨8816284729,-1837219386,-5476464509,0,667653100,23666307,133910101,0,0,[(2,1757692720)],[]⟩)
 else (if j < 480 then ⟨-9466807488,-1063391935,0,3944385,0,23666307,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-620203423,-5430709648,0,667850320,23666307,343431515,0,0,[(2,1734026412)],[]⟩
 else ⟨0,-2080291610,0,0,3944385,23666307,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-12494136215,-6718828928,0,0,0,667850320,0,0,[],[]⟩
 else ⟨-10275522424,-70142893673,0,2402031561,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9849656732,-5608479663,0,0,0,667850320,0,0,[],[]⟩
 else (if j < 520 then ⟨8992335760,-16661872802,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7259329529,-5561147048,0,0,0,667850320,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨8572850462,-10693912856,0,11553760,0,23666307,0,0,0,[],[]⟩
 else ⟨0,-5101260052,-5513814433,0,0,0,667850320,0,0,[],[]⟩)
 else (if j < 528 then ⟨8615909993,-6913169738,0,12622031,0,23666307,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-3718226798,-5466481819,0,0,0,667850320,0,0,[],[]⟩
 else ⟨8713730730,-4200347231,0,0,0,23666307,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-2335193544,-5419149204,0,0,0,667850320,0,0,[],[]⟩
 else ⟨8761063345,-2382526159,0,0,0,23666307,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-1189612241,-5371816589,0,0,0,667850320,0,0,[],[]⟩
 else (if j < 540 then ⟨8752032604,-1000281782,0,0,0,23666307,0,0,0,[],[]⟩
 else ⟨0,-189330459,-5324483974,0,0,0,667850320,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-37229506,0,0,495089337,23666307,0,0,0,[],[]⟩
 else ⟨-15044199902,-84466886261,0,2998116246,542669984,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9802324117,-5754126531,0,0,0,667850320,0,0,[],[]⟩
 else (if j < 580 then ⟨7468174958,-14087176027,0,190520100,467722380,0,0,0,0,[],[]⟩
 else ⟨0,-7211996914,-5568460595,0,0,0,667850320,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8611176732,-7487626395,0,0,555534379,23666307,0,0,0,[],[]⟩
 else ⟨0,-5053927437,-5521127980,0,0,0,667850320,0,0,[],[]⟩)
 else (if j < 588 then ⟨8658509346,-5431480363,0,0,607859118,23666307,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-3670894183,-5473795365,0,0,0,667850320,0,0,[],[]⟩
 else ⟨8705841961,-3821040201,0,0,613173726,23666307,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-2287860929,-5426462750,0,0,0,667850320,0,0,[],[]⟩
 else ⟨8753174576,-2661579036,0,0,632210210,23666307,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1142279626,-5379130135,0,0,0,667850320,0,0,[],[]⟩
 else (if j < 600 then ⟨6423958221,-1502117870,0,0,651246693,23666307,0,0,0,[],[]⟩
 else ⟨0,-141997844,-5331797521,0,0,0,667850320,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,406377828,23666307,0,0,0,[],[]⟩
 else ⟨11415357643,-11174229143,0,0,0,0,0,0,0,[],[⟨1,2,122,466606410⟩,⟨2,1,286,166006162⟩]⟩)
 else (if j < 641 then ⟨0,-7164664299,-5575774141,0,0,0,667850320,0,0,[],[]⟩
 else (if j < 644 then ⟨9802995938,-10031055689,0,0,0,0,0,0,0,[],[⟨3,1,435,334368523⟩]⟩
 else ⟨0,-5006594822,-5528441526,0,0,0,667850320,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10203044901,-6569311245,0,0,0,7099892,0,0,0,[],[⟨2,1,286,407032007⟩]⟩
 else ⟨0,-3623561568,-5481108911,0,0,0,667850320,0,0,[],[]⟩)
 else (if j < 652 then ⟨9894199589,-4926983433,0,0,0,23666307,0,0,0,[],[⟨2,1,286,398748799⟩]⟩
 else (if j < 653 then ⟨0,-2240528315,-5433776297,0,0,0,667850320,0,0,[],[]⟩
 else ⟨9933560292,-3621415717,0,0,0,23666307,0,0,0,[],[⟨2,1,286,396091495⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1094947012,-5386443682,0,0,0,667850320,0,0,[],[]⟩
 else ⟨7442020512,-2069828073,0,0,0,23666307,0,0,0,[],[⟨2,1,286,372932530⟩]⟩)
 else (if j < 661 then ⟨0,-94665230,-5339111067,0,0,0,667850320,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1488966046,0,0,712632419,23666307,0,0,0,[],[]⟩
 else ⟨10236163686,-10031055689,0,0,0,0,0,0,0,[],[⟨1,1,162,1003105569⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨10283496301,-8024844551,0,0,3944385,0,0,0,0,[],[⟨1,1,162,999161184⟩]⟩
 else ⟨9021283432,-7838050046,0,0,553860327,13667774,0,0,0,[],[⟨1,1,162,617519131⟩]⟩)
 else (if j < 717 then ⟨7753735102,-6156401286,0,0,1125888607,6833887,0,0,0,[],[]⟩
 else (if j < 721 then ⟨3476467025,-4474752525,0,0,1080397755,0,0,0,0,[],[]⟩
 else ⟨0,-5881636946,0,0,1271497294,23666307,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨8415201096,-13065993338,0,0,0,0,0,0,0,[],[⟨1,2,186,1306599334⟩]⟩
 else (if j < 769 then ⟨7799055845,-11889129534,0,0,0,0,0,0,0,[],[⟨1,2,186,1389534067⟩]⟩
 else ⟨7468422095,-10858841612,0,0,0,0,0,0,0,[],[⟨1,2,186,1436779863⟩]⟩))
 else (if j < 777 then ⟨5677755685,-8541869894,0,0,0,0,0,0,0,[],[⟨1,2,186,1348806166⟩]⟩
 else (if j < 781 then ⟨450756141,-6651778439,0,4490038,0,0,0,0,0,[],[⟨1,2,186,1262517218⟩]⟩
 else ⟨0,-8631364244,0,8980077,0,0,0,0,0,[],[⟨1,2,186,1498701374⟩]⟩))))))))

def p32_e40 : Book := ⟨32,true,false,-152631603845,-201777962556,0,4332062267,13200000000,331382490697,23666307,3944385,⟨132,21,16,1,0,1,0,17⟩,p32_e40Rates⟩
def p32_e40Root : RootRates := ⟨0,0,44⟩

theorem p32_e40_upper : weightedUpper p32_e40 = -8142442722 := by decide +kernel

theorem p32_e40_private : PrivOK p32_e40 := by
  have a : groups.all (fun p => (p32_e40.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p32_e40Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p32_e40Test0 : p32_e40Keys0.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p32_e40Test2 : p32_e40Keys2.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p32_e40Test4 : p32_e40Keys4.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p32_e40Test6 : p32_e40Keys6.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p32_e40Test8 : p32_e40Keys8.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p32_e40Test10 : p32_e40Keys10.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p32_e40Test12 : p32_e40Keys12.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p32_e40Test14 : p32_e40Keys14.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p32_e40Test16 : p32_e40Keys16.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p32_e40Test18 : p32_e40Keys18.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p32_e40Test20 : p32_e40Keys20.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p32_e40Test22 : p32_e40Keys22.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p32_e40Test24 : p32_e40Keys24.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p32_e40Test26 : p32_e40Keys26.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p32_e40Test28 : p32_e40Keys28.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p32_e40Test30 : p32_e40Keys30.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p32_e40Test32 : p32_e40Keys32.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p32_e40Test34 : p32_e40Keys34.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p32_e40Test36 : p32_e40Keys36.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p32_e40Test38 : p32_e40Keys38.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p32_e40Test40 : p32_e40Keys40.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p32_e40Test42 : p32_e40Keys42.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p32_e40Test44 : p32_e40Keys44.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p32_e40Test46 : p32_e40Keys46.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p32_e40Test48 : p32_e40Keys48.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p32_e40Test50 : p32_e40Keys50.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p32_e40Test52 : p32_e40Keys52.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p32_e40Test54 : p32_e40Keys54.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p32_e40Test56 : p32_e40Keys56.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p32_e40Test58 : p32_e40Keys58.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p32_e40Test60 : p32_e40Keys60.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p32_e40Test62 : p32_e40Keys62.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p32_e40Test64 : p32_e40Keys64.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p32_e40Test66 : p32_e40Keys66.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p32_e40Test68 : p32_e40Keys68.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p32_e40Test70 : p32_e40Keys70.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p32_e40Test72 : p32_e40Keys72.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p32_e40Test74 : p32_e40Keys74.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p32_e40Test76 : p32_e40Keys76.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p32_e40Test78 : p32_e40Keys78.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p32_e40Test80 : p32_e40Keys80.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p32_e40Test82 : p32_e40Keys82.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p32_e40Test84 : p32_e40Keys84.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p32_e40Test86 : p32_e40Keys86.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p32_e40Test88 : p32_e40Keys88.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p32_e40Test90 : p32_e40Keys90.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p32_e40Test92 : p32_e40Keys92.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p32_e40Test94 : p32_e40Keys94.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p32_e40Test96 : p32_e40Keys96.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p32_e40Test98 : p32_e40Keys98.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p32_e40Test100 : p32_e40Keys100.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p32_e40Test102 : p32_e40Keys102.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p32_e40Test104 : p32_e40Keys104.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p32_e40Test106 : p32_e40Keys106.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p32_e40Test108 : p32_e40Keys108.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p32_e40Test110 : p32_e40Keys110.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p32_e40Test112 : p32_e40Keys112.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p32_e40Test114 : p32_e40Keys114.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p32_e40Test116 : p32_e40Keys116.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p32_e40Test118 : p32_e40Keys118.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p32_e40Test120 : p32_e40Keys120.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p32_e40Test122 : p32_e40Keys122.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p32_e40Test124 : p32_e40Keys124.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p32_e40Test126 : p32_e40Keys126.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p32_e40Test128 : p32_e40Keys128.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p32_e40Test130 : p32_e40Keys130.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p32_e40Test132 : p32_e40Keys132.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p32_e40Test134 : p32_e40Keys134.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p32_e40Test136 : p32_e40Keys136.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p32_e40Test138 : p32_e40Keys138.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p32_e40Test140 : p32_e40Keys140.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p32_e40Test142 : p32_e40Keys142.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p32_e40Test144 : p32_e40Keys144.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p32_e40Test146 : p32_e40Keys146.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p32_e40Test148 : p32_e40Keys148.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p32_e40Test150 : p32_e40Keys150.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p32_e40Test152 : p32_e40Keys152.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p32_e40Test154 : p32_e40Keys154.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p32_e40Test156 : p32_e40Keys156.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p32_e40Test158 : p32_e40Keys158.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel
private def p32_e40Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p32_e40Test160 : p32_e40Keys160.all (middleTest p32_e40 p32_e40Root) = true := by decide +kernel

theorem p32_e40_checked : MiddleChecked p32_e40 p32_e40Root := by
  apply middle_of_test
  rw [show groups = p32_e40Keys0 ++ p32_e40Keys2 ++ p32_e40Keys4 ++ p32_e40Keys6 ++ p32_e40Keys8 ++ p32_e40Keys10 ++ p32_e40Keys12 ++ p32_e40Keys14 ++ p32_e40Keys16 ++ p32_e40Keys18 ++ p32_e40Keys20 ++ p32_e40Keys22 ++ p32_e40Keys24 ++ p32_e40Keys26 ++ p32_e40Keys28 ++ p32_e40Keys30 ++ p32_e40Keys32 ++ p32_e40Keys34 ++ p32_e40Keys36 ++ p32_e40Keys38 ++ p32_e40Keys40 ++ p32_e40Keys42 ++ p32_e40Keys44 ++ p32_e40Keys46 ++ p32_e40Keys48 ++ p32_e40Keys50 ++ p32_e40Keys52 ++ p32_e40Keys54 ++ p32_e40Keys56 ++ p32_e40Keys58 ++ p32_e40Keys60 ++ p32_e40Keys62 ++ p32_e40Keys64 ++ p32_e40Keys66 ++ p32_e40Keys68 ++ p32_e40Keys70 ++ p32_e40Keys72 ++ p32_e40Keys74 ++ p32_e40Keys76 ++ p32_e40Keys78 ++ p32_e40Keys80 ++ p32_e40Keys82 ++ p32_e40Keys84 ++ p32_e40Keys86 ++ p32_e40Keys88 ++ p32_e40Keys90 ++ p32_e40Keys92 ++ p32_e40Keys94 ++ p32_e40Keys96 ++ p32_e40Keys98 ++ p32_e40Keys100 ++ p32_e40Keys102 ++ p32_e40Keys104 ++ p32_e40Keys106 ++ p32_e40Keys108 ++ p32_e40Keys110 ++ p32_e40Keys112 ++ p32_e40Keys114 ++ p32_e40Keys116 ++ p32_e40Keys118 ++ p32_e40Keys120 ++ p32_e40Keys122 ++ p32_e40Keys124 ++ p32_e40Keys126 ++ p32_e40Keys128 ++ p32_e40Keys130 ++ p32_e40Keys132 ++ p32_e40Keys134 ++ p32_e40Keys136 ++ p32_e40Keys138 ++ p32_e40Keys140 ++ p32_e40Keys142 ++ p32_e40Keys144 ++ p32_e40Keys146 ++ p32_e40Keys148 ++ p32_e40Keys150 ++ p32_e40Keys152 ++ p32_e40Keys154 ++ p32_e40Keys156 ++ p32_e40Keys158 ++ p32_e40Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p32_e40Test0, p32_e40Test2, p32_e40Test4, p32_e40Test6, p32_e40Test8, p32_e40Test10, p32_e40Test12, p32_e40Test14, p32_e40Test16, p32_e40Test18, p32_e40Test20, p32_e40Test22, p32_e40Test24, p32_e40Test26, p32_e40Test28, p32_e40Test30, p32_e40Test32, p32_e40Test34, p32_e40Test36, p32_e40Test38, p32_e40Test40, p32_e40Test42, p32_e40Test44, p32_e40Test46, p32_e40Test48, p32_e40Test50, p32_e40Test52, p32_e40Test54, p32_e40Test56, p32_e40Test58, p32_e40Test60, p32_e40Test62, p32_e40Test64, p32_e40Test66, p32_e40Test68, p32_e40Test70, p32_e40Test72, p32_e40Test74, p32_e40Test76, p32_e40Test78, p32_e40Test80, p32_e40Test82, p32_e40Test84, p32_e40Test86, p32_e40Test88, p32_e40Test90, p32_e40Test92, p32_e40Test94, p32_e40Test96, p32_e40Test98, p32_e40Test100, p32_e40Test102, p32_e40Test104, p32_e40Test106, p32_e40Test108, p32_e40Test110, p32_e40Test112, p32_e40Test114, p32_e40Test116, p32_e40Test118, p32_e40Test120, p32_e40Test122, p32_e40Test124, p32_e40Test126, p32_e40Test128, p32_e40Test130, p32_e40Test132, p32_e40Test134, p32_e40Test136, p32_e40Test138, p32_e40Test140, p32_e40Test142, p32_e40Test144, p32_e40Test146, p32_e40Test148, p32_e40Test150, p32_e40Test152, p32_e40Test154, p32_e40Test156, p32_e40Test158, p32_e40Test160]

end Erdos151.Order67.Master
