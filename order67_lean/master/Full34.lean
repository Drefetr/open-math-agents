import order67_lean.master.Restricted

/-! Full excess ceiling at 34 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,3129291,207195,0,7192334,0,0,[(10,460396)],[]⟩
 else ⟨0,0,0,0,1672928,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,5005875,207195,0,5213070,17915048,4468346,[],[]⟩
 else (if j < 57 then ⟨-10367046,0,-6672971,3129291,207195,0,7760461,0,0,[],[]⟩
 else ⟨-199339723,0,0,537530,207195,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-25379719,0,-10426140,5005875,207195,0,5992233,17915048,4468346,[],[]⟩
 else ⟨0,-154462903,-6471807,3232221,207195,0,6465694,0,0,[(11,230249)],[]⟩)
 else (if j < 62 then ⟨0,-200168502,0,537530,207195,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-113217227,-10011750,5002548,207195,0,5213070,15171238,4465018,[],[]⟩
 else ⟨-11856494,0,-16248318,3129291,207195,0,8124758,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-99669861,0,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-26869168,0,-20852280,5005875,207195,0,7190705,17915048,0,[],[]⟩)
 else (if j < 117 then ⟨-11442105,-202348913,-13130048,3129291,207195,0,6085965,0,0,[],[]⟩
 else (if j < 118 then ⟨-1075059,-199093443,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-26454778,-191595603,-20437890,5005875,207195,0,5213070,15211168,4468346,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-101228138,-20355962,3991306,207195,0,7309824,0,0,[],[]⟩
 else ⟨0,-100498640,0,537530,207195,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-113842197,-20023501,5005875,207195,0,5265295,12507287,4468346,[],[]⟩
 else (if j < 169 then ⟨-28358616,0,-49193467,5005875,207195,0,9866003,0,0,[],[]⟩
 else ⟨-66446574,0,0,537530,207195,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-15601753,0,-31278419,3411267,207195,0,5213070,0,0,[(9,135583)],[]⟩
 else ⟨-12931553,-220213045,-23556188,3129291,207195,0,5651947,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2564508,-195039487,0,537530,207195,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-27944227,-131510153,-30864030,5005875,207195,0,7388971,15211168,0,[],[]⟩
 else ⟨-24262972,-113152841,-38056630,4597517,207195,0,7725645,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2150118,-99423581,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-27529837,-122952058,-30449640,5005875,207195,0,6202528,12507287,4468346,[],[]⟩)
 else (if j < 181 then ⟨0,-90128417,-20745266,3400907,207195,0,6584917,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-67275353,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨0,-114393963,-30035251,5005875,207195,0,5213070,9803407,4468346,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-35361492,0,-59619607,5005875,207195,0,10672789,0,0,[],[]⟩
 else ⟨-49834931,0,0,537530,207195,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-35361492,0,-41704559,5005875,207195,0,12142470,17915048,0,[],[]⟩
 else (if j < 229 then ⟨-34287294,-207740291,-56501337,5005875,207195,0,7623593,0,0,[],[]⟩
 else ⟨-9237479,-172456065,0,537530,207195,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-34287294,-350739851,-41290170,5005875,207195,0,5213070,15211168,0,[],[]⟩
 else ⟨-32167821,-128103650,-51212547,4824998,207195,0,7728899,0,0,[],[]⟩)
 else (if j < 234 then ⟨-8823090,-91675551,0,537530,207195,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-33614835,-132444692,-40875780,5005875,207195,0,8139089,12507287,0,[],[]⟩
 else ⟨-23943089,-97940445,-36765866,3880964,207195,0,6816661,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-8408700,-64472453,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-32942377,-123886597,-40461391,5005875,207195,0,6758348,9803407,4468346,[],[]⟩)
 else (if j < 241 then ⟨0,-76358428,-25847947,3230993,207195,0,6610709,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-50663710,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨0,-115328502,-40047001,5005875,207195,0,5634492,7099527,4468346,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-42364368,0,-70045747,5005875,207195,0,11670085,0,0,[],[]⟩
 else ⟨-39867945,0,0,537530,207195,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-41290170,-153878301,-66927477,5005875,207195,0,9274727,0,0,[],[]⟩
 else (if j < 288 then ⟨-15910451,-136526700,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-37975007,-135772167,-59458048,4643279,207195,0,7119164,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-15496061,-77254549,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-26108527,-90682776,-34872882,2964339,537099,0,6145204,0,0,[],[]⟩)
 else (if j < 294 then ⟨-15081672,-57220906,0,537530,207195,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-40461391,-135070671,-50887530,5005875,207195,0,8694438,9803407,0,[],[]⟩
 else ⟨-24890657,-79358726,-32558093,2964339,336229,0,5831942,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-28813155,-43460421,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨-40047001,-125666856,-50473141,5005875,207195,0,7055821,7099527,0,[],[]⟩)
 else (if j < 301 then ⟨0,-74594554,-32143703,3146651,207195,0,5213070,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-40696724,0,537530,207195,0,0,0,0,[],[]⟩
 else ⟨0,-116263041,-50058751,5005875,207195,0,6118680,4395647,4468346,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-7641275,0,-78281716,5111344,0,207195,16423337,0,0,[],[]⟩
 else ⟨-9412695,0,0,744724,0,207195,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-7226886,-129477049,-75027812,5111344,33908,207195,12498711,0,0,[],[]⟩
 else (if j < 344 then ⟨27706076,-195835329,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨-6812496,-143463560,-71773909,5111344,67817,207195,7385312,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨28120466,-85307795,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨-288966,-92492907,-56301723,4347702,865368,207195,9711882,0,0,[],[]⟩)
 else (if j < 352 then ⟨28534855,-48189024,0,744724,0,207195,0,0,0,[],[]⟩
 else (if j < 353 then ⟨7449137,-63334704,-42155454,3432238,1055630,207195,8989722,0,0,[(2,359310)],[]⟩
 else ⟨28949245,-29422443,0,744724,0,207195,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6089948,-60738773,-41741064,3653935,1174654,207195,7154593,0,0,[],[]⟩
 else ⟨29363634,-17996739,0,744724,0,207195,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-56025486,-41326675,3653935,1559135,207195,5213070,0,0,[(2,1804758)],[]⟩
 else (if j < 392 then ⟨0,-10241474,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨-9857462,0,-88707856,5111344,0,207195,24170649,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-7424646,0,0,744724,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-9443072,-138895217,-85318318,5111344,67817,207195,17829897,0,0,[],[]⟩
 else ⟨25489889,-227288887,0,744724,0,207195,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-4336137,-115489221,-72679324,4524776,688294,207195,14654672,0,0,[],[]⟩
 else (if j < 404 then ⟨25904279,-102349862,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨6110437,-99378749,-52995983,3270753,1538023,207195,8695874,0,0,[(1,1882125)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨26318668,-60427261,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨3851881,-81245665,-53517089,3604871,1538023,207195,11513933,0,0,[(3,267208)],[]⟩)
 else (if j < 412 then ⟨26733058,-39258765,0,744724,0,207195,0,0,0,[],[]⟩
 else (if j < 413 then ⟨3873761,-68077437,-52167204,3653935,959257,207195,8866699,0,0,[(4,94160)],[]⟩
 else ⟨27147447,-26391912,0,744724,0,207195,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨4288151,-61768709,-51752815,3653935,1184194,207195,7386689,0,0,[],[]⟩
 else ⟨27561837,-17675880,0,744724,0,207195,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-58046514,-51338425,3653935,1367432,207195,5213070,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-11331746,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨-12835647,-148313385,-96437603,5111344,101725,0,25695332,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨22097315,-224527103,0,744724,0,0,0,0,0,[],[]⟩
 else ⟨-15041167,-136899406,-91100141,5024444,188626,207195,16562206,0,0,[],[]⟩)
 else (if j < 460 then ⟨22511704,-102458063,0,744724,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-1123306,-94197525,-63422123,3336510,1672204,207195,16539257,0,0,[(3,277841)],[]⟩
 else ⟨19610978,-63702200,0,744724,0,207195,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-1782363,-88859769,-63007733,3470691,1672204,207195,12558032,0,0,[(2,808324)],[]⟩
 else ⟨20025367,-43495490,0,744724,0,207195,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-1417334,-81089808,-62593344,3476861,1736209,207195,9392137,0,0,[(2,2031957)],[]⟩
 else (if j < 472 then ⟨20439757,-31205708,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨-1334469,-72433712,-62178954,3518301,1626952,207195,7538263,0,0,[(2,2550744)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨20854146,-22874390,0,744724,0,207195,0,0,0,[],[]⟩
 else ⟨3370409,-57263142,-61764565,2981990,2231080,207195,7437542,0,0,[],[]⟩)
 else (if j < 480 then ⟨-20483124,-10840529,0,744724,0,207195,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-62341981,-61350175,3653935,1559135,207195,5213070,0,0,[(2,1593819)],[]⟩
 else ⟨0,-12149451,0,744724,0,207195,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-32422051,-74262652,0,0,0,5213070,0,0,[],[]⟩
 else ⟨-46991761,-232614710,0,8594196,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-25319996,-73848262,0,0,0,5213070,0,0,[],[]⟩
 else (if j < 520 then ⟨18861081,-52079206,0,0,0,207195,0,0,0,[],[]⟩
 else ⟨0,-21758328,-73433873,0,0,0,5213070,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨19275471,-35069316,0,0,0,207195,0,0,0,[],[]⟩
 else ⟨0,-18225669,-73019484,0,0,0,5213070,0,0,[],[]⟩)
 else (if j < 528 then ⟨19689860,-24697626,0,0,0,207195,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-14693010,-72605094,0,0,0,5213070,0,0,[],[]⟩
 else ⟨20104250,-17645036,0,0,0,207195,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-11160351,-72190705,0,0,0,5213070,0,0,[],[]⟩
 else ⟨20518639,-12403519,0,0,0,207195,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7627691,-71776315,0,0,0,5213070,0,0,[],[]⟩
 else (if j < 540 then ⟨9657735,-22964977,0,1409412,0,207195,0,0,0,[],[]⟩
 else ⟨0,-4095032,-71361926,0,0,0,5213070,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-5338201,0,0,0,207195,0,0,0,[],[]⟩
 else ⟨-76415326,-303328739,0,11485479,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-32184468,-83860013,0,0,0,5213070,0,0,[],[]⟩
 else (if j < 580 then ⟨-394367,-67656368,0,2034658,0,0,0,0,0,[],[]⟩
 else ⟨0,-28651809,-83445623,0,0,0,5213070,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6381959,-40762524,0,1239416,0,0,0,0,0,[],[]⟩
 else ⟨0,-25119150,-83031234,0,0,0,5213070,0,0,[],[]⟩)
 else (if j < 588 then ⟨4986418,-38253026,0,1372482,1001965,46588,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-21586490,-82616844,0,0,0,5213070,0,0,[],[]⟩
 else ⟨-479599,-41107233,0,1786318,1285055,207195,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-18053831,-82202455,0,0,0,5213070,0,0,[],[]⟩
 else ⟨10283079,-24639213,0,492782,2918410,207195,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-14521172,-81788065,0,0,0,5213070,0,0,[],[]⟩
 else (if j < 600 then ⟨4639577,-23304962,0,712623,2533929,207195,0,0,0,[],[]⟩
 else ⟨0,-10988513,-81373676,0,0,0,5213070,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-14251829,0,0,2952327,207195,0,0,0,[],[]⟩
 else ⟨7581696,-40759043,0,250987,2804633,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-35545289,-93457374,0,0,0,5213070,0,0,[],[]⟩
 else (if j < 644 then ⟨7796921,-38943487,0,275883,3342583,0,0,0,0,[],[]⟩
 else ⟨0,-32012630,-93042984,0,0,0,5213070,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨3081099,-40355445,0,917159,2751532,0,0,0,0,[],[]⟩
 else ⟨0,-28479971,-92628595,0,0,0,5213070,0,0,[],[]⟩)
 else (if j < 652 then ⟨3969959,-36229697,0,857850,2869292,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-24947312,-92214205,0,0,0,5213070,0,0,[],[]⟩
 else ⟨15344,-32118851,0,483564,3616562,136423,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-21414652,-91799816,0,0,0,5213070,0,0,[],[]⟩
 else ⟨-4747852,-24879224,0,250768,3633962,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-17881993,-91385426,0,0,0,5213070,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-21797021,0,0,3777123,0,0,0,0,[],[]⟩
 else ⟨1503620,-44783209,0,275883,3871379,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-1470373,-49193312,0,699431,4000413,0,0,0,0,[],[]⟩
 else ⟨617643,-44257924,0,286393,4697227,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-11353979,-38038353,0,125444,4889522,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-18766956,-33497214,0,0,4699259,0,0,0,0,[],[]⟩
 else ⟨0,-34904945,0,78207,4699259,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-9273677,-54004946,0,467270,4279048,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-15625046,-70384395,0,1312989,4701908,0,0,0,0,[],[]⟩
 else ⟨-16756169,-61882439,0,661620,5546466,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-31596245,-76521521,0,2346118,4426332,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-10296627,-50410753,0,467270,4949174,0,0,0,0,[],[]⟩
 else ⟨0,-40286057,0,44904,4664180,0,0,0,0,[],[]⟩))))))))

def full34Book : Book := ⟨34,false,false,-20694100,-227518208,0,0,0,0,207195,744724,⟨115,28,14,0,0,2,0,0⟩,full34Rates⟩

private def full34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full34Test0 : full34Keys0.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full34Test2 : full34Keys2.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full34Test4 : full34Keys4.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full34Test6 : full34Keys6.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full34Test8 : full34Keys8.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full34Test10 : full34Keys10.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full34Test12 : full34Keys12.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full34Test14 : full34Keys14.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full34Test16 : full34Keys16.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full34Test18 : full34Keys18.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full34Test20 : full34Keys20.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full34Test22 : full34Keys22.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full34Test24 : full34Keys24.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full34Test26 : full34Keys26.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full34Test28 : full34Keys28.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full34Test30 : full34Keys30.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full34Test32 : full34Keys32.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full34Test34 : full34Keys34.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full34Test36 : full34Keys36.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full34Test38 : full34Keys38.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full34Test40 : full34Keys40.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full34Test42 : full34Keys42.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full34Test44 : full34Keys44.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full34Test46 : full34Keys46.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full34Test48 : full34Keys48.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full34Test50 : full34Keys50.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full34Test52 : full34Keys52.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full34Test54 : full34Keys54.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full34Test56 : full34Keys56.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full34Test58 : full34Keys58.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full34Test60 : full34Keys60.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full34Test62 : full34Keys62.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full34Test64 : full34Keys64.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full34Test66 : full34Keys66.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full34Test68 : full34Keys68.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full34Test70 : full34Keys70.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full34Test72 : full34Keys72.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full34Test74 : full34Keys74.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full34Test76 : full34Keys76.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full34Test78 : full34Keys78.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full34Test80 : full34Keys80.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full34Test82 : full34Keys82.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full34Test84 : full34Keys84.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full34Test86 : full34Keys86.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full34Test88 : full34Keys88.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full34Test90 : full34Keys90.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full34Test92 : full34Keys92.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full34Test94 : full34Keys94.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full34Test96 : full34Keys96.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full34Test98 : full34Keys98.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full34Test100 : full34Keys100.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full34Test102 : full34Keys102.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full34Test104 : full34Keys104.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full34Test106 : full34Keys106.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full34Test108 : full34Keys108.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full34Test110 : full34Keys110.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full34Test112 : full34Keys112.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full34Test114 : full34Keys114.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full34Test116 : full34Keys116.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full34Test118 : full34Keys118.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full34Test120 : full34Keys120.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full34Test122 : full34Keys122.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full34Test124 : full34Keys124.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full34Test126 : full34Keys126.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full34Test128 : full34Keys128.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full34Test130 : full34Keys130.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full34Test132 : full34Keys132.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full34Test134 : full34Keys134.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full34Test136 : full34Keys136.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full34Test138 : full34Keys138.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full34Test140 : full34Keys140.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full34Test142 : full34Keys142.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full34Test144 : full34Keys144.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full34Test146 : full34Keys146.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full34Test148 : full34Keys148.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full34Test150 : full34Keys150.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full34Test152 : full34Keys152.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full34Test154 : full34Keys154.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full34Test156 : full34Keys156.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full34Test158 : full34Keys158.all (reducedTest full34Book) = true := by decide +kernel
private def full34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full34Test160 : full34Keys160.all (reducedTest full34Book) = true := by decide +kernel

theorem full34Checked : Restricted full34Book := by
  apply restrictedOfTest
  rw [show groups = full34Keys0 ++ full34Keys2 ++ full34Keys4 ++ full34Keys6 ++ full34Keys8 ++ full34Keys10 ++ full34Keys12 ++ full34Keys14 ++ full34Keys16 ++ full34Keys18 ++ full34Keys20 ++ full34Keys22 ++ full34Keys24 ++ full34Keys26 ++ full34Keys28 ++ full34Keys30 ++ full34Keys32 ++ full34Keys34 ++ full34Keys36 ++ full34Keys38 ++ full34Keys40 ++ full34Keys42 ++ full34Keys44 ++ full34Keys46 ++ full34Keys48 ++ full34Keys50 ++ full34Keys52 ++ full34Keys54 ++ full34Keys56 ++ full34Keys58 ++ full34Keys60 ++ full34Keys62 ++ full34Keys64 ++ full34Keys66 ++ full34Keys68 ++ full34Keys70 ++ full34Keys72 ++ full34Keys74 ++ full34Keys76 ++ full34Keys78 ++ full34Keys80 ++ full34Keys82 ++ full34Keys84 ++ full34Keys86 ++ full34Keys88 ++ full34Keys90 ++ full34Keys92 ++ full34Keys94 ++ full34Keys96 ++ full34Keys98 ++ full34Keys100 ++ full34Keys102 ++ full34Keys104 ++ full34Keys106 ++ full34Keys108 ++ full34Keys110 ++ full34Keys112 ++ full34Keys114 ++ full34Keys116 ++ full34Keys118 ++ full34Keys120 ++ full34Keys122 ++ full34Keys124 ++ full34Keys126 ++ full34Keys128 ++ full34Keys130 ++ full34Keys132 ++ full34Keys134 ++ full34Keys136 ++ full34Keys138 ++ full34Keys140 ++ full34Keys142 ++ full34Keys144 ++ full34Keys146 ++ full34Keys148 ++ full34Keys150 ++ full34Keys152 ++ full34Keys154 ++ full34Keys156 ++ full34Keys158 ++ full34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full34Test0, full34Test2, full34Test4, full34Test6, full34Test8, full34Test10, full34Test12, full34Test14, full34Test16, full34Test18, full34Test20, full34Test22, full34Test24, full34Test26, full34Test28, full34Test30, full34Test32, full34Test34, full34Test36, full34Test38, full34Test40, full34Test42, full34Test44, full34Test46, full34Test48, full34Test50, full34Test52, full34Test54, full34Test56, full34Test58, full34Test60, full34Test62, full34Test64, full34Test66, full34Test68, full34Test70, full34Test72, full34Test74, full34Test76, full34Test78, full34Test80, full34Test82, full34Test84, full34Test86, full34Test88, full34Test90, full34Test92, full34Test94, full34Test96, full34Test98, full34Test100, full34Test102, full34Test104, full34Test106, full34Test108, full34Test110, full34Test112, full34Test114, full34Test116, full34Test118, full34Test120, full34Test122, full34Test124, full34Test126, full34Test128, full34Test130, full34Test132, full34Test134, full34Test136, full34Test138, full34Test140, full34Test142, full34Test144, full34Test146, full34Test148, full34Test150, full34Test152, full34Test154, full34Test156, full34Test158, full34Test160]

end Erdos151.Order67.Master
