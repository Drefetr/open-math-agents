import order67_lean.master.Width38

/-! Integer prices for H = 38 at 30 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p38_e30T28W1318Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,33961566556,0,442835360703,0,0,[(10,142871447851)],[]⟩
 else ⟨0,0,0,0,33961566556,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,33961566556,0,37293024983,570206077986,0,[(10,207354896886)],[]⟩
 else (if j < 57 then ⟨0,0,-67923133112,0,33961566556,0,487515324517,0,0,[(10,100734176788)],[]⟩
 else ⟨0,0,0,0,33961566556,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-67923133112,0,33961566556,0,112367246678,108555896479,0,[(9,132280675192)],[]⟩
 else ⟨0,-11125402818931,0,0,33961566556,0,419932888545,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-11016740046709,0,0,33961566556,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-11125402818931,0,0,33961566556,0,33961566556,392834306945,0,[(9,210686355313)],[]⟩
 else ⟨-67923133112,0,-135846266225,0,33961566556,0,426580447767,0,0,[(3,195323019085)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-67923133112,0,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨-67923133112,0,-135846266225,0,33961566556,0,199924883763,0,0,[(10,66059746962)],[]⟩)
 else (if j < 117 then ⟨0,-12402588152536,-67923133112,0,33961566556,0,244647921870,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-12402588152536,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,97701213170,93603489345,0,[(8,146946708699)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-11057479685818,0,0,33961566556,0,383684186744,0,0,[],[]⟩
 else ⟨0,-11016740046709,0,0,33961566556,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-11057479685818,0,0,33961566556,0,33961566556,182147951631,0,[(8,210686355313)],[]⟩
 else (if j < 169 then ⟨-135846266225,0,-203769399337,0,33961566556,0,221134158065,0,0,[(7,23513763804)],[]⟩
 else ⟨-135846266225,0,0,0,33961566556,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-135846266225,0,-203769399337,0,33961566556,0,314281208612,0,0,[(8,29903094874)],[]⟩
 else ⟨-67923133112,-13788436258362,-135846266225,0,33961566556,0,470548718650,0,0,[(11,53269914296)],[]⟩)
 else (if j < 174 then ⟨-67923133112,-13788436258362,0,0,33961566556,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-67923133112,-13788436258362,-135846266225,0,33961566556,0,174920106469,0,0,[(8,18340342190),(10,51387473210)],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,244647921870,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-12402588152536,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,77136079551,90612715980,0,[(7,167511842319)],[]⟩)
 else (if j < 181 then ⟨0,-11016740046709,0,0,33961566556,0,324343344101,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-11016740046709,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-11016740046709,0,0,33961566556,0,33961566556,0,0,[(7,213486450324)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-203769399337,0,-528468896448,0,33961566556,0,647501769177,0,0,[],[]⟩
 else ⟨-203769399337,0,0,0,33961566556,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-203769399337,0,-271692532450,0,33961566556,0,517662629167,182147951631,0,[],[]⟩
 else (if j < 229 then ⟨-135846266225,-14481360311275,-203769399337,0,33961566556,0,506763730081,0,0,[(6,27432724438)],[]⟩
 else ⟨-135846266225,-14481360311275,0,0,33961566556,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-135846266225,-14481360311275,-203769399337,0,33961566556,0,323014467877,0,0,[(8,29903094874)],[]⟩
 else ⟨-67923133112,-13788436258362,-135846266225,0,33961566556,0,343830355411,0,0,[(11,53269914296)],[]⟩)
 else (if j < 234 then ⟨-67923133112,-13788436258362,0,0,33961566556,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-67923133112,-13788436258362,-135846266225,0,33961566556,0,153544804042,0,0,[(7,79665295414),(9,11437822413)],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,254131198096,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-12402588152536,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,60056916222,25575853635,0,[(6,184591005647)],[]⟩)
 else (if j < 241 then ⟨0,-11016740046709,0,0,33961566556,0,222602691769,0,0,[(6,211568819098)],[]⟩
 else (if j < 242 then ⟨0,-11016740046709,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-11016740046709,0,0,33961566556,0,33961566556,0,0,[(6,224006887826)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-271692532450,0,-1017764740187,0,33961566556,0,652178983695,0,0,[],[]⟩
 else ⟨-271692532450,0,0,0,33961566556,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-203769399337,-15475728797891,-528468896448,0,33961566556,0,472755432433,0,0,[],[]⟩
 else (if j < 288 then ⟨-203769399337,-15475728797891,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨-135846266225,-14481360311275,-203769399337,0,33961566556,0,303014981584,0,0,[(4,41149086657)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-135846266225,-14481360311275,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨-67923133112,-13788436258362,-135846266225,0,33961566556,0,33961566556,0,0,[(2,46090008685),(3,164596346629)],[]⟩)
 else (if j < 294 then ⟨-67923133112,-13788436258362,0,0,33961566556,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-67923133112,-13788436258362,-135846266225,0,33961566556,0,111773011485,668151634228,0,[(10,132874910385)],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,33961566556,0,0,[(4,46090008685),(5,164596346629)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-12402588152536,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-12402588152536,-67923133112,0,33961566556,0,33961566556,1024893372885,0,[(10,210686355313)],[]⟩)
 else (if j < 301 then ⟨0,-11101570793464,0,0,33961566556,0,33961566556,0,0,[(5,223809817856)],[]⟩
 else (if j < 302 then ⟨0,-11101570793464,0,0,33961566556,0,0,0,0,[],[]⟩
 else ⟨0,-11101570793464,0,0,33961566556,0,33961566556,913186051486,0,[(10,210686355313)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5288363267926,0,-2184386553790,54198982497,62924336643,0,1084449686980,0,0,[],[]⟩
 else ⟨9797257669337,0,0,120587182321,546769750553,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5302659969389,-10994504867949,-1988959857957,60902286453,56221032687,0,201345502696,0,0,[(4,43302419173)],[]⟩
 else (if j < 344 then ⟨10705101262981,-4980159457333,0,6657708546,491358237187,0,0,0,0,[],[]⟩
 else ⟨4377429776109,-11456746638229,-2426128546903,117123319140,0,33961566556,376921231635,0,0,[(3,74513962415)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨10786049481624,-3496531014144,0,4486860958,431457800570,0,0,0,0,[],[]⟩
 else ⟨4579160429517,-10314155008594,-2299816644445,100397379103,144250542767,33961566556,33961566556,0,0,[(1,423760240216),(4,90681485603)],[]⟩)
 else (if j < 352 then ⟨10880893780484,-2323032644820,0,0,383724878654,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5258738854910,-7857482005998,-1563419545308,23940467568,192298117430,33961566556,161364446734,0,0,[(4,335778559991)],[]⟩
 else ⟨10878441172628,-1430716715407,0,4486860958,344047883389,2414143068,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5482434774131,-6686307340289,-1378666822613,4468869304,231241313957,33961566556,126307959368,0,0,[(4,317700895661)],[]⟩
 else ⟨10201662449360,-1239005693127,0,33961566556,279887181002,33961566556,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6204469524858,-1292868212284,0,244647921870,33961566556,33961566556,0,0,[(4,314306803488)],[]⟩
 else (if j < 392 then ⟨0,-179156215411,0,0,269722233040,33961566556,0,0,0,[],[]⟩
 else ⟨5382339462340,0,-2682530752811,33961566556,0,0,1325827704649,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨10237282232863,0,0,0,603863470794,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5270487790710,-11764205314007,-2224606377528,56433417149,60689901991,0,1145742175865,0,0,[],[]⟩
 else ⟨10221275682927,-6711165846136,0,18993695759,521276428993,18993695759,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5054615439480,-11770021947124,-2250849956218,91907852692,94291697596,0,870963276960,0,0,[(9,1683560551)],[]⟩
 else (if j < 404 then ⟨10740910906578,-4545772774613,0,689434614,452556301138,0,0,0,0,[],[]⟩
 else ⟨4712961027988,-10627430317489,-2006714482055,75181912655,89815227255,33961566556,53652443390,0,0,[(1,492170352320)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10683749051780,-3268705381605,0,5384233150,395127589827,5384233150,0,0,0,[],[]⟩
 else ⟨5346588507907,-8364285141275,-1514513088838,4468869304,211521928954,33961566556,238816611226,0,0,[(3,359689396488)],[]⟩)
 else (if j < 412 then ⟨10244602070092,-2787801999360,0,26512154600,340910278428,26512154600,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5321001936193,-7779653154394,-1516722234345,16157582407,207863887751,33961566556,94549517362,0,0,[(3,376055664646)],[]⟩
 else ⟨10206639746904,-1955567537565,0,30924048612,306076760139,30924048612,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5500310251348,-6653183639169,-1369729084005,2234434652,237944617913,33961566556,132176443787,0,0,[(3,375551554405)],[]⟩
 else ⟨11016740046709,-471601964273,0,0,235800982137,0,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6136546391746,-1292868212284,0,244647921870,33961566556,52087070379,0,0,[(3,382943082985)],[]⟩
 else (if j < 452 then ⟨0,-107757656926,0,0,234022953797,33961566556,0,0,0,[],[]⟩
 else ⟨5238315612031,-12794241466017,-2628993704488,51964547845,67393205947,0,1848013697589,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨10514217984694,-7969451025413,0,0,569246501815,0,0,0,0,[],[]⟩
 else ⟨5215949295255,-12263943208558,-2324289597926,63250729081,123196607946,0,1357325807055,0,0,[],[]⟩)
 else (if j < 460 then ⟨10670359366903,-5814928605451,0,1127502374,479430627315,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5576509152163,-10584866430049,-1783572970876,26671138606,179000009945,0,789613102554,0,0,[(2,141417346752)],[]⟩
 else ⟨10745047514259,-4181852668107,0,0,406726169159,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5582993283723,-9237270371489,-1564560744734,0,230745740479,17175506900,396961559436,0,0,[(10,60678834935)],[]⟩
 else ⟨10433548575059,-3270224182070,0,15809253013,346799785549,15809253013,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5382339462340,-8464179260837,-1496637611622,0,244647921870,33961566556,180050221510,0,0,[(2,370592609815)],[]⟩
 else (if j < 472 then ⟨10880893780484,-2118996764869,0,0,290626609536,0,0,0,0,[],[]⟩
 else ⟨5450262595452,-7644890546145,-1428714478509,0,244647921870,33961566556,33961566556,0,0,[(2,430922740855)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10948816913597,-1198117291948,0,0,260001419821,0,0,0,0,[],[]⟩
 else ⟨5518185728565,-6776834642414,-1360791345397,0,244647921870,33961566556,76283060246,0,0,[(2,491252871895)],[]⟩)
 else (if j < 480 then ⟨10283141727579,-769251717496,0,13591747001,228338569178,33961566556,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6219615665562,-1292868212284,0,244647921870,33961566556,33961566556,0,0,[(2,457291305338)],[]⟩
 else ⟨0,0,0,0,193056702008,21048989882,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-11623414902124,-2274991954137,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨9875602928905,-5023729480532,0,13591747001,0,33961566556,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10710641491004,-1785696110398,0,0,0,244647921870,0,0,[],[]⟩
 else (if j < 520 then ⟨9943526062017,-4249108531708,0,13591747001,0,33961566556,0,0,0,[],[]⟩
 else ⟨0,-9934838431754,-1632483877846,0,0,0,244647921870,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10745047514259,-3175469148852,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9177619283559,-1564560744734,0,0,0,244647921870,0,0,[],[]⟩)
 else (if j < 528 then ⟨10812970647372,-2400848200028,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8436450214809,-1496637611622,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨10880893780484,-1699573022562,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7695281146059,-1428714478509,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨10948816913597,-2055912300190,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6954112077309,-1360791345397,0,0,0,244647921870,0,0,[],[]⟩
 else (if j < 540 then ⟨10283141727579,-1202980835768,0,13591747001,0,33961566556,0,0,0,[],[]⟩
 else ⟨0,-6160000000000,-1292868212284,0,0,0,244647921870,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-365921554962,0,0,0,33961566556,0,0,0,[],[]⟩
 else ⟨10138767439954,-5259178979891,0,19601408670,0,19601408670,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10921750487281,-1785696110398,0,0,0,244647921870,0,0,[],[]⟩
 else (if j < 580 then ⟨8411781960666,-4053327040327,0,0,0,33961566556,0,0,0,[],[]⟩
 else ⟨0,-10096065787205,-1632483877846,0,0,0,244647921870,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9015013558796,-3278706091503,0,0,0,33961566556,0,0,0,[],[]⟩
 else ⟨0,-9354896718454,-1564560744734,0,0,0,244647921870,0,0,[],[]⟩)
 else (if j < 588 then ⟨9522550481578,-2504085142679,0,0,0,33961566556,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8613727649704,-1496637611622,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨9838698053666,-1729464193855,0,0,0,33961566556,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7872558580954,-1428714478509,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨10235730501393,-1145553659583,0,3335793538,0,33961566556,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7131389512203,-1360791345397,0,0,0,244647921870,0,0,[],[]⟩
 else (if j < 600 then ⟨10310325221582,-428211383780,0,0,180144125334,33961566556,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-1292868212284,0,0,0,244647921870,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,180144125334,33961566556,0,0,0,[],[]⟩
 else ⟨10933613776535,-3723365210440,0,0,0,0,0,0,0,[],[⟨1,2,122,181434813524⟩]⟩)
 else (if j < 641 then ⟨0,-10273343222099,-1632483877846,0,0,0,244647921870,0,0,[],[]⟩
 else (if j < 644 then ⟨11594289557714,-2968686563593,0,0,0,0,0,0,0,[],[⟨1,2,122,141540340576⟩]⟩
 else ⟨0,-9532174153349,-1564560744734,0,0,0,244647921870,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11849069688670,-1999666335102,0,0,0,0,0,0,0,[],[⟨1,2,122,208816658449⟩]⟩
 else ⟨0,-8791005084599,-1496637611622,0,0,0,244647921870,0,0,[],[]⟩)
 else (if j < 652 then ⟨11548377576027,-1265278302819,0,0,0,20369819555,0,0,0,[],[⟨1,2,122,179146697773⟩]⟩
 else (if j < 653 then ⟨0,-8049836015849,-1428714478509,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨12265495081288,-569911783281,0,0,0,0,0,0,0,[],[⟨1,2,122,219446361282⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7308666947098,-1360791345397,0,0,0,244647921870,0,0,[],[]⟩
 else ⟨10602654352188,-640695482272,0,7514752243,0,8435560238,0,0,0,[],[⟨2,1,286,168551594603⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-1292868212284,0,0,0,244647921870,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-112055427494,0,14945585646,0,9163089685,0,0,0,[],[⟨2,1,286,126460045133⟩]⟩
 else ⟨12033076080381,-3581169967306,0,0,0,0,0,0,0,[],[⟨1,2,156,322007141530⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12198818753198,-2825538543150,0,0,0,0,0,0,0,[],[⟨1,2,156,346462026457⟩]⟩
 else ⟨11627660164894,-2240299153229,0,0,0,0,0,0,0,[],[⟨1,1,162,373383192205⟩]⟩)
 else (if j < 717 then ⟨11762330659400,-2048793339784,0,3394541894,0,978498335,0,0,0,[],[⟨1,1,162,425746983596⟩]⟩
 else (if j < 721 then ⟨10665450024150,-2240143303211,0,65978629212,371379664183,0,0,0,0,[],[⟨1,1,162,45854132189⟩]⟩
 else ⟨0,-1523531136475,0,51618471325,336849998265,4921160363,0,0,0,[],[⟨1,1,162,45539315784⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3929548492512,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨11097369017855,-4328729421149,0,9633690028,0,0,0,0,0,[],[⟨1,2,186,512190107559⟩]⟩
 else ⟨11087357655401,-3899035000895,0,19375501974,0,0,0,0,0,[],[⟨1,2,186,512190107559⟩]⟩))
 else (if j < 777 then ⟨10965902466837,-3775811102446,0,43047792184,0,0,0,0,0,[],[⟨1,2,186,512190107559⟩]⟩
 else (if j < 781 then ⟨10645378756305,-3734870945939,0,105554498139,0,0,0,0,0,[],[⟨1,2,186,456386705560⟩]⟩
 else ⟨0,-2485276470601,0,88638717447,0,0,0,0,0,[],[⟨1,2,186,370584534375⟩]⟩))))))))

def p38_e30T28W1318 : Book := ⟨38,true,false,91849647725862,-122452525602291,1215226099207,74628412367,8762863347426,56622334617882,33961566556,33961566556,⟨146,22,10,1,0,0,0,0⟩,p38_e30T28W1318Rates⟩
def p38_e30T28W1318Root : AcrossRates := ⟨0,0,-338270026054,178270026054,-1108716955792,1108716955792,1,32⟩
def p38_e30T28W1318Exterior : FrontRates := ⟨20000000000,1108716955792,0,1947302966095⟩

theorem p38_e30T28W1318_upper : weightedUpper p38_e30T28W1318 = -7408905700045 := by decide +kernel

theorem p38_e30T28W1318_private : PrivOK p38_e30T28W1318 := by
  have a : groups.all (fun p => (p38_e30T28W1318.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_e30T28W1318Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_e30T28W1318Test0 : p38_e30T28W1318Keys0.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_e30T28W1318Test2 : p38_e30T28W1318Keys2.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_e30T28W1318Test4 : p38_e30T28W1318Keys4.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_e30T28W1318Test6 : p38_e30T28W1318Keys6.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_e30T28W1318Test8 : p38_e30T28W1318Keys8.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_e30T28W1318Test10 : p38_e30T28W1318Keys10.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_e30T28W1318Test12 : p38_e30T28W1318Keys12.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_e30T28W1318Test14 : p38_e30T28W1318Keys14.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_e30T28W1318Test16 : p38_e30T28W1318Keys16.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_e30T28W1318Test18 : p38_e30T28W1318Keys18.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_e30T28W1318Test20 : p38_e30T28W1318Keys20.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_e30T28W1318Test22 : p38_e30T28W1318Keys22.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_e30T28W1318Test24 : p38_e30T28W1318Keys24.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_e30T28W1318Test26 : p38_e30T28W1318Keys26.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_e30T28W1318Test28 : p38_e30T28W1318Keys28.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_e30T28W1318Test30 : p38_e30T28W1318Keys30.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_e30T28W1318Test32 : p38_e30T28W1318Keys32.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_e30T28W1318Test34 : p38_e30T28W1318Keys34.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_e30T28W1318Test36 : p38_e30T28W1318Keys36.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_e30T28W1318Test38 : p38_e30T28W1318Keys38.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_e30T28W1318Test40 : p38_e30T28W1318Keys40.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_e30T28W1318Test42 : p38_e30T28W1318Keys42.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_e30T28W1318Test44 : p38_e30T28W1318Keys44.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_e30T28W1318Test46 : p38_e30T28W1318Keys46.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_e30T28W1318Test48 : p38_e30T28W1318Keys48.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_e30T28W1318Test50 : p38_e30T28W1318Keys50.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_e30T28W1318Test52 : p38_e30T28W1318Keys52.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_e30T28W1318Test54 : p38_e30T28W1318Keys54.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_e30T28W1318Test56 : p38_e30T28W1318Keys56.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_e30T28W1318Test58 : p38_e30T28W1318Keys58.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_e30T28W1318Test60 : p38_e30T28W1318Keys60.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_e30T28W1318Test62 : p38_e30T28W1318Keys62.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_e30T28W1318Test64 : p38_e30T28W1318Keys64.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_e30T28W1318Test66 : p38_e30T28W1318Keys66.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_e30T28W1318Test68 : p38_e30T28W1318Keys68.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_e30T28W1318Test70 : p38_e30T28W1318Keys70.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_e30T28W1318Test72 : p38_e30T28W1318Keys72.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_e30T28W1318Test74 : p38_e30T28W1318Keys74.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_e30T28W1318Test76 : p38_e30T28W1318Keys76.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_e30T28W1318Test78 : p38_e30T28W1318Keys78.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_e30T28W1318Test80 : p38_e30T28W1318Keys80.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_e30T28W1318Test82 : p38_e30T28W1318Keys82.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_e30T28W1318Test84 : p38_e30T28W1318Keys84.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_e30T28W1318Test86 : p38_e30T28W1318Keys86.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_e30T28W1318Test88 : p38_e30T28W1318Keys88.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_e30T28W1318Test90 : p38_e30T28W1318Keys90.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_e30T28W1318Test92 : p38_e30T28W1318Keys92.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_e30T28W1318Test94 : p38_e30T28W1318Keys94.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_e30T28W1318Test96 : p38_e30T28W1318Keys96.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_e30T28W1318Test98 : p38_e30T28W1318Keys98.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_e30T28W1318Test100 : p38_e30T28W1318Keys100.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_e30T28W1318Test102 : p38_e30T28W1318Keys102.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_e30T28W1318Test104 : p38_e30T28W1318Keys104.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_e30T28W1318Test106 : p38_e30T28W1318Keys106.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_e30T28W1318Test108 : p38_e30T28W1318Keys108.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_e30T28W1318Test110 : p38_e30T28W1318Keys110.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_e30T28W1318Test112 : p38_e30T28W1318Keys112.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_e30T28W1318Test114 : p38_e30T28W1318Keys114.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_e30T28W1318Test116 : p38_e30T28W1318Keys116.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_e30T28W1318Test118 : p38_e30T28W1318Keys118.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_e30T28W1318Test120 : p38_e30T28W1318Keys120.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_e30T28W1318Test122 : p38_e30T28W1318Keys122.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_e30T28W1318Test124 : p38_e30T28W1318Keys124.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_e30T28W1318Test126 : p38_e30T28W1318Keys126.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_e30T28W1318Test128 : p38_e30T28W1318Keys128.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_e30T28W1318Test130 : p38_e30T28W1318Keys130.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_e30T28W1318Test132 : p38_e30T28W1318Keys132.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_e30T28W1318Test134 : p38_e30T28W1318Keys134.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_e30T28W1318Test136 : p38_e30T28W1318Keys136.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_e30T28W1318Test138 : p38_e30T28W1318Keys138.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_e30T28W1318Test140 : p38_e30T28W1318Keys140.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_e30T28W1318Test142 : p38_e30T28W1318Keys142.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_e30T28W1318Test144 : p38_e30T28W1318Keys144.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_e30T28W1318Test146 : p38_e30T28W1318Keys146.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_e30T28W1318Test148 : p38_e30T28W1318Keys148.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_e30T28W1318Test150 : p38_e30T28W1318Keys150.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_e30T28W1318Test152 : p38_e30T28W1318Keys152.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_e30T28W1318Test154 : p38_e30T28W1318Keys154.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_e30T28W1318Test156 : p38_e30T28W1318Keys156.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_e30T28W1318Test158 : p38_e30T28W1318Keys158.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel
private def p38_e30T28W1318Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_e30T28W1318Test160 : p38_e30T28W1318Keys160.all (width38Test p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000) = true := by decide +kernel

theorem p38_e30T28W1318_checked : Width38Checked p38_e30T28W1318 p38_e30T28W1318Root p38_e30T28W1318Exterior 1318 280000000000 := by
  apply width38_of_test
  rw [show groups = p38_e30T28W1318Keys0 ++ p38_e30T28W1318Keys2 ++ p38_e30T28W1318Keys4 ++ p38_e30T28W1318Keys6 ++ p38_e30T28W1318Keys8 ++ p38_e30T28W1318Keys10 ++ p38_e30T28W1318Keys12 ++ p38_e30T28W1318Keys14 ++ p38_e30T28W1318Keys16 ++ p38_e30T28W1318Keys18 ++ p38_e30T28W1318Keys20 ++ p38_e30T28W1318Keys22 ++ p38_e30T28W1318Keys24 ++ p38_e30T28W1318Keys26 ++ p38_e30T28W1318Keys28 ++ p38_e30T28W1318Keys30 ++ p38_e30T28W1318Keys32 ++ p38_e30T28W1318Keys34 ++ p38_e30T28W1318Keys36 ++ p38_e30T28W1318Keys38 ++ p38_e30T28W1318Keys40 ++ p38_e30T28W1318Keys42 ++ p38_e30T28W1318Keys44 ++ p38_e30T28W1318Keys46 ++ p38_e30T28W1318Keys48 ++ p38_e30T28W1318Keys50 ++ p38_e30T28W1318Keys52 ++ p38_e30T28W1318Keys54 ++ p38_e30T28W1318Keys56 ++ p38_e30T28W1318Keys58 ++ p38_e30T28W1318Keys60 ++ p38_e30T28W1318Keys62 ++ p38_e30T28W1318Keys64 ++ p38_e30T28W1318Keys66 ++ p38_e30T28W1318Keys68 ++ p38_e30T28W1318Keys70 ++ p38_e30T28W1318Keys72 ++ p38_e30T28W1318Keys74 ++ p38_e30T28W1318Keys76 ++ p38_e30T28W1318Keys78 ++ p38_e30T28W1318Keys80 ++ p38_e30T28W1318Keys82 ++ p38_e30T28W1318Keys84 ++ p38_e30T28W1318Keys86 ++ p38_e30T28W1318Keys88 ++ p38_e30T28W1318Keys90 ++ p38_e30T28W1318Keys92 ++ p38_e30T28W1318Keys94 ++ p38_e30T28W1318Keys96 ++ p38_e30T28W1318Keys98 ++ p38_e30T28W1318Keys100 ++ p38_e30T28W1318Keys102 ++ p38_e30T28W1318Keys104 ++ p38_e30T28W1318Keys106 ++ p38_e30T28W1318Keys108 ++ p38_e30T28W1318Keys110 ++ p38_e30T28W1318Keys112 ++ p38_e30T28W1318Keys114 ++ p38_e30T28W1318Keys116 ++ p38_e30T28W1318Keys118 ++ p38_e30T28W1318Keys120 ++ p38_e30T28W1318Keys122 ++ p38_e30T28W1318Keys124 ++ p38_e30T28W1318Keys126 ++ p38_e30T28W1318Keys128 ++ p38_e30T28W1318Keys130 ++ p38_e30T28W1318Keys132 ++ p38_e30T28W1318Keys134 ++ p38_e30T28W1318Keys136 ++ p38_e30T28W1318Keys138 ++ p38_e30T28W1318Keys140 ++ p38_e30T28W1318Keys142 ++ p38_e30T28W1318Keys144 ++ p38_e30T28W1318Keys146 ++ p38_e30T28W1318Keys148 ++ p38_e30T28W1318Keys150 ++ p38_e30T28W1318Keys152 ++ p38_e30T28W1318Keys154 ++ p38_e30T28W1318Keys156 ++ p38_e30T28W1318Keys158 ++ p38_e30T28W1318Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_e30T28W1318Test0, p38_e30T28W1318Test2, p38_e30T28W1318Test4, p38_e30T28W1318Test6, p38_e30T28W1318Test8, p38_e30T28W1318Test10, p38_e30T28W1318Test12, p38_e30T28W1318Test14, p38_e30T28W1318Test16, p38_e30T28W1318Test18, p38_e30T28W1318Test20, p38_e30T28W1318Test22, p38_e30T28W1318Test24, p38_e30T28W1318Test26, p38_e30T28W1318Test28, p38_e30T28W1318Test30, p38_e30T28W1318Test32, p38_e30T28W1318Test34, p38_e30T28W1318Test36, p38_e30T28W1318Test38, p38_e30T28W1318Test40, p38_e30T28W1318Test42, p38_e30T28W1318Test44, p38_e30T28W1318Test46, p38_e30T28W1318Test48, p38_e30T28W1318Test50, p38_e30T28W1318Test52, p38_e30T28W1318Test54, p38_e30T28W1318Test56, p38_e30T28W1318Test58, p38_e30T28W1318Test60, p38_e30T28W1318Test62, p38_e30T28W1318Test64, p38_e30T28W1318Test66, p38_e30T28W1318Test68, p38_e30T28W1318Test70, p38_e30T28W1318Test72, p38_e30T28W1318Test74, p38_e30T28W1318Test76, p38_e30T28W1318Test78, p38_e30T28W1318Test80, p38_e30T28W1318Test82, p38_e30T28W1318Test84, p38_e30T28W1318Test86, p38_e30T28W1318Test88, p38_e30T28W1318Test90, p38_e30T28W1318Test92, p38_e30T28W1318Test94, p38_e30T28W1318Test96, p38_e30T28W1318Test98, p38_e30T28W1318Test100, p38_e30T28W1318Test102, p38_e30T28W1318Test104, p38_e30T28W1318Test106, p38_e30T28W1318Test108, p38_e30T28W1318Test110, p38_e30T28W1318Test112, p38_e30T28W1318Test114, p38_e30T28W1318Test116, p38_e30T28W1318Test118, p38_e30T28W1318Test120, p38_e30T28W1318Test122, p38_e30T28W1318Test124, p38_e30T28W1318Test126, p38_e30T28W1318Test128, p38_e30T28W1318Test130, p38_e30T28W1318Test132, p38_e30T28W1318Test134, p38_e30T28W1318Test136, p38_e30T28W1318Test138, p38_e30T28W1318Test140, p38_e30T28W1318Test142, p38_e30T28W1318Test144, p38_e30T28W1318Test146, p38_e30T28W1318Test148, p38_e30T28W1318Test150, p38_e30T28W1318Test152, p38_e30T28W1318Test154, p38_e30T28W1318Test156, p38_e30T28W1318Test158, p38_e30T28W1318Test160]

end Erdos151.Order67.Master
