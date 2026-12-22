import order67_lean.master.Restricted

/-! Full excess ceiling at 39 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full39Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,2892226,148398,0,6929814,0,0,[],[]⟩
 else ⟨0,0,0,0,1587133,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,4267696,148398,0,4416094,11003754,3785223,[],[]⟩
 else (if j < 57 then ⟨-6311328,0,-8070343,3140863,148398,0,7798827,0,0,[(11,202685)],[]⟩
 else ⟨-224442617,0,0,482473,148398,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-13433424,0,-14503008,4031125,148398,0,4416094,2020947,0,[],[]⟩
 else ⟨0,-186174572,-5784453,2892226,148398,0,5633274,0,0,[(8,547663)],[]⟩)
 else (if j < 62 then ⟨0,-225036209,0,482473,148398,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-104015973,-8535391,4267696,148398,0,4416094,9373392,3785223,[],[]⟩
 else ⟨-7573069,0,-14537147,3140863,148398,0,8699874,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-112221308,0,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-7573069,0,-17664375,3140863,148398,0,4416094,0,0,[],[]⟩)
 else (if j < 117 then ⟨-5784453,-232075578,-11865702,2892226,148398,0,5555389,0,0,[],[]⟩
 else (if j < 118 then ⟨-964945,-224071264,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-15747532,-174946401,-17367579,4199771,148398,0,4416094,8422440,0,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-119833894,-11568906,2892226,148398,0,5582371,0,0,[(9,324826)],[]⟩
 else ⟨0,-112814900,0,482473,148398,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-104808016,-17070783,4267696,148398,0,4448282,8080321,3785223,[],[]⟩
 else (if j < 169 then ⟨-16569728,0,-32286424,3895275,148398,0,10066539,0,0,[],[]⟩
 else ⟨-74814206,0,0,482473,148398,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-19549095,0,-26496562,4267696,148398,0,8336927,11003754,0,[],[]⟩
 else ⟨-19252299,-229714912,-35573158,4267696,148398,0,7041309,0,0,[],[]⟩)
 else (if j < 174 then ⟨-7046194,-210943821,0,482473,148398,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-19252299,-262214969,-26199766,4267696,148398,0,4416094,9373392,0,[],[]⟩
 else ⟨-11877251,-135814510,-18266845,2969313,148398,0,5655821,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-6749398,-109440201,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-14610437,-98027328,-25902970,3652609,148398,0,4416094,563433,3170137,[],[]⟩)
 else (if j < 181 then ⟨0,-96060033,-20284492,3258618,148398,0,6148389,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-75407798,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨0,-105600060,-25606174,4267696,148398,0,4416094,6787249,3785223,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-23916154,0,-40167659,3827350,148398,0,11016481,0,0,[],[]⟩
 else ⟨-56110654,0,0,482473,148398,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-17541567,0,-35328749,2313917,148398,0,4416094,0,0,[(6,2220381)],[]⟩
 else (if j < 229 then ⟨-27142126,-127960132,-44405346,4267696,148398,0,9508587,0,0,[],[]⟩
 else ⟨-13127443,-185653881,0,482473,148398,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-27142126,-346034159,-35031953,4267696,148398,0,4416094,9373392,0,[],[]⟩
 else ⟨-22483334,-142701027,-35704506,3697756,148398,0,6289244,0,0,[],[]⟩)
 else (if j < 234 then ⟨-12830647,-99984254,0,482473,148398,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-26845330,-120770789,-34735157,4267696,148398,0,7531044,7808620,0,[],[]⟩
 else ⟨-22186538,-104810096,-34250489,3697756,148398,0,6450802,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-12533851,-71229847,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-21513574,-95865116,-34438361,3529515,148398,0,4416094,0,3047043,[],[]⟩)
 else (if j < 241 then ⟨0,-82352371,-23137811,2892226,148398,0,5537464,0,0,[(7,1100)],[]⟩
 else (if j < 242 then ⟨0,-56704246,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨0,-100513371,-34141565,4022748,148398,0,4416094,2554811,3540276,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-35328749,0,-55164691,4267696,148398,0,12584552,0,0,[],[]⟩
 else ⟨-44888523,0,0,482473,148398,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-35031953,-137077377,-53237533,4267696,148398,0,10097770,0,0,[],[]⟩
 else (if j < 288 then ⟨-19705965,-146212349,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-34735157,-121979396,-41009755,3628298,787795,0,8122062,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-19409169,-83701147,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-30668921,-110254511,-44131936,3796516,148398,0,6318249,0,0,[],[]⟩)
 else (if j < 294 then ⟨-19112373,-62666216,0,482473,148398,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-34438361,-121562833,-43270549,4267696,148398,0,8371475,6515548,0,[],[]⟩
 else ⟨-27455058,-85562768,-33926719,3067249,148398,0,5406101,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-18815577,-52000352,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨-34141565,-114373490,-42973753,4267696,148398,0,6649527,5358327,0,[],[]⟩)
 else (if j < 301 then ⟨0,-76774427,-31673202,3000624,148398,0,4416094,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-45482115,0,482473,148398,0,0,0,0,[],[]⟩
 else ⟨0,-107184147,-42676957,4267696,148398,0,5476651,4201106,3785223,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨3844661,0,-66498632,4416094,0,148398,18174158,0,0,[],[]⟩
 else ⟨-12119938,0,0,630871,0,148398,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4141457,-115462330,-64098332,4416094,0,148398,13989686,0,0,[],[]⟩
 else (if j < 344 then ⟨34423242,-245429431,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨4438253,-105081549,-61698033,4416094,0,148398,10645546,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨34720038,-106393483,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨16772212,-62982199,-40505390,2911448,0,148398,7306335,0,0,[(3,599850)],[]⟩)
 else (if j < 352 then ⟨35016834,-59850302,0,630871,0,148398,0,0,0,[],[]⟩
 else (if j < 353 then ⟨8535064,-76648542,-51713082,3978191,0,148398,6167131,0,0,[],[]⟩
 else ⟨35313630,-36430314,0,630871,0,148398,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨16901936,-48804837,-39911798,2969432,0,148398,4416094,0,0,[],[]⟩
 else ⟨35610426,-22259603,0,630871,0,148398,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-54170884,-39952293,3621160,727009,148398,4416094,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-12713530,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨2582920,0,-75655787,4416094,0,67156,27367089,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-12466704,0,0,630871,0,148398,0,0,0,[],[]⟩
 else (if j < 397 then ⟨3472406,-122000360,-69145391,4179523,0,148398,19947215,0,0,[],[]⟩
 else ⟨33161501,-279680221,0,630871,0,67156,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨1876638,-117297272,-70530220,4416094,0,148398,14462297,0,0,[],[]⟩
 else (if j < 404 then ⟨32158423,-124623114,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨9522414,-84869550,-55742347,3497471,0,148398,9909135,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨32455219,-72956194,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨13158230,-66731146,-49040781,3080094,294618,148398,7844807,0,0,[(5,449470)],[]⟩)
 else (if j < 412 then ⟨32752015,-46974336,0,630871,0,148398,0,0,0,[],[]⟩
 else (if j < 413 then ⟨12474797,-61513201,-48743985,3202622,948658,148398,8171856,0,0,[(2,315502),(6,644977)],[]⟩
 else ⟨33048811,-31266502,0,630871,0,148398,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨10772455,-59646204,-48447189,3452515,881151,148398,6128973,0,0,[(8,304859)],[]⟩
 else ⟨33345607,-20695682,0,630871,0,148398,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-53281145,-48150393,3452515,963579,148398,4416094,0,0,[(2,1962904)],[]⟩
 else (if j < 452 then ⟨0,-13060296,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨-451270,-134216083,-78571170,4179523,0,0,29546542,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-107181836,-454407781,0,17520844,0,0,0,0,0,[],[]⟩
 else ⟨-2047038,-129512995,-79956000,4416094,0,0,19861014,0,0,[],[]⟩)
 else (if j < 460 then ⟨25860379,-129081844,0,630871,0,148398,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-4124610,-119132213,-77435249,4416094,0,148398,11518708,0,0,[],[]⟩
 else ⟨26157175,-78126960,0,630871,0,148398,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨9297517,-69869237,-57872968,2775427,0,148398,4416094,0,0,[(2,2430362)],[]⟩
 else ⟨26453971,-52501121,0,630871,0,148398,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5807819,-71654680,-57576172,3248739,156472,148398,4416094,0,0,[(8,120512)],[]⟩
 else (if j < 472 then ⟨26750767,-37006898,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨4568472,-67945504,-57279376,3440757,941160,148398,7040550,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨27047563,-26578485,0,630871,0,148398,0,0,0,[],[]⟩
 else ⟨5830307,-59409106,-56982580,3320127,1095967,148398,5191118,0,0,[],[]⟩)
 else (if j < 480 then ⟨-28951953,-11002489,0,630871,0,148398,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-51168752,-56685784,3215944,1200150,148398,4655408,0,0,[(2,2760788)],[]⟩
 else ⟨0,-13320371,0,630871,0,148398,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-39983053,-67298748,0,0,0,4416094,0,0,[],[]⟩
 else ⟨-67705286,-319809328,0,11836119,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-33617994,-67001952,0,0,0,4416094,0,0,[],[]⟩
 else (if j < 520 then ⟨27280463,-70662572,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-27252934,-66705156,0,0,0,4416094,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨25202891,-46993002,0,0,0,148398,0,0,0,[],[]⟩
 else ⟨0,-20887875,-66408360,0,0,0,4416094,0,0,[],[]⟩)
 else (if j < 528 then ⟨25499687,-32909979,0,0,0,148398,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-14522815,-66111564,0,0,0,4416094,0,0,[],[]⟩
 else ⟨25796483,-23422364,0,0,0,148398,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8456484,-65814768,0,0,0,4416094,0,0,[],[]⟩
 else ⟨26093279,-16560698,0,0,0,148398,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6705671,-65517972,0,0,0,4416094,0,0,[],[]⟩
 else (if j < 540 then ⟨-3563446,-7596059,0,0,0,148398,0,0,0,[],[]⟩
 else ⟨0,-4954858,-65221176,0,0,0,4416094,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-7213946,0,0,0,148398,0,0,0,[],[]⟩
 else ⟨-137980938,-507344378,0,19573624,0,148398,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-35763871,-75537343,0,0,0,4416094,0,0,[],[]⟩
 else (if j < 580 then ⟨-5283065,-107080472,0,3320285,0,0,0,0,0,[],[]⟩
 else ⟨0,-29398811,-75240547,0,0,0,4416094,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8229931,-54085164,0,1371464,0,148398,0,0,0,[],[]⟩
 else ⟨0,-23033752,-74943751,0,0,0,4416094,0,0,[],[]⟩)
 else (if j < 588 then ⟨19498439,-23424150,0,0,0,148398,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-17152821,-74646955,0,0,0,4416094,0,0,[],[]⟩
 else ⟨18123922,-20429147,0,208914,0,148398,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-15402008,-74350159,0,0,0,4416094,0,0,[],[]⟩
 else ⟨15486858,-22681736,0,687672,2167787,92385,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-13651195,-74053363,0,0,0,4416094,0,0,[],[]⟩
 else (if j < 600 then ⟨16072252,-21124486,0,836368,2963288,0,0,0,0,[],[]⟩
 else ⟨0,-11900382,-73756567,0,0,0,4416094,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-21739379,0,1072938,3182530,0,0,0,0,[],[]⟩
 else ⟨11842070,-46059343,0,429487,3014640,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-31544688,-83775939,0,0,0,4416094,0,0,[],[]⟩
 else (if j < 644 then ⟨15574763,-31544688,0,0,3154469,0,0,0,0,[],[]⟩
 else ⟨0,-25849159,-83479143,0,0,0,4416094,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨15768430,-25255567,0,0,2973196,0,0,0,0,[],[]⟩
 else ⟨0,-24098345,-83182347,0,0,0,4416094,0,0,[],[]⟩)
 else (if j < 652 then ⟨10019606,-32649254,0,768594,2715985,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-22347532,-82885551,0,0,0,4416094,0,0,[],[]⟩
 else ⟨10317609,-29438367,0,768443,2793750,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-20596719,-82588755,0,0,0,4416094,0,0,[],[]⟩
 else ⟨8178439,-30868362,0,1072938,2810330,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-18845906,-82291959,0,0,0,4416094,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-20132512,0,188020,3834258,0,0,0,0,[],[]⟩
 else ⟨8790992,-35451243,0,97815,3329930,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨4807141,-40563160,0,632896,3329930,0,0,0,0,[],[]⟩
 else ⟨1076317,-44346720,0,1136349,3224508,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨186943,-37168411,0,611664,4123933,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-9665252,-36831903,0,604167,4610827,0,0,0,0,[],[]⟩
 else ⟨0,-33207123,0,442326,4478049,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨404092,-45451238,0,396022,3594671,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-3890955,-51469497,0,828020,3878636,0,0,0,0,[],[]⟩
 else ⟨-10865778,-53433583,0,1167878,3978320,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-13700478,-61576819,0,1648171,4358874,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-42587170,-52886925,0,1164370,4943491,0,0,0,0,[],[]⟩
 else ⟨0,-51602532,0,917471,5190391,0,0,0,0,[],[]⟩))))))))

def full39Book : Book := ⟨39,false,false,-48304937,-247592704,0,0,0,0,148398,630871,⟨122,18,12,0,0,0,1,0⟩,full39Rates⟩

private def full39Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full39Test0 : full39Keys0.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full39Test2 : full39Keys2.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full39Test4 : full39Keys4.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full39Test6 : full39Keys6.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full39Test8 : full39Keys8.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full39Test10 : full39Keys10.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full39Test12 : full39Keys12.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full39Test14 : full39Keys14.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full39Test16 : full39Keys16.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full39Test18 : full39Keys18.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full39Test20 : full39Keys20.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full39Test22 : full39Keys22.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full39Test24 : full39Keys24.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full39Test26 : full39Keys26.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full39Test28 : full39Keys28.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full39Test30 : full39Keys30.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full39Test32 : full39Keys32.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full39Test34 : full39Keys34.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full39Test36 : full39Keys36.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full39Test38 : full39Keys38.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full39Test40 : full39Keys40.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full39Test42 : full39Keys42.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full39Test44 : full39Keys44.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full39Test46 : full39Keys46.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full39Test48 : full39Keys48.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full39Test50 : full39Keys50.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full39Test52 : full39Keys52.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full39Test54 : full39Keys54.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full39Test56 : full39Keys56.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full39Test58 : full39Keys58.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full39Test60 : full39Keys60.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full39Test62 : full39Keys62.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full39Test64 : full39Keys64.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full39Test66 : full39Keys66.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full39Test68 : full39Keys68.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full39Test70 : full39Keys70.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full39Test72 : full39Keys72.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full39Test74 : full39Keys74.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full39Test76 : full39Keys76.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full39Test78 : full39Keys78.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full39Test80 : full39Keys80.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full39Test82 : full39Keys82.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full39Test84 : full39Keys84.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full39Test86 : full39Keys86.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full39Test88 : full39Keys88.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full39Test90 : full39Keys90.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full39Test92 : full39Keys92.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full39Test94 : full39Keys94.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full39Test96 : full39Keys96.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full39Test98 : full39Keys98.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full39Test100 : full39Keys100.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full39Test102 : full39Keys102.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full39Test104 : full39Keys104.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full39Test106 : full39Keys106.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full39Test108 : full39Keys108.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full39Test110 : full39Keys110.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full39Test112 : full39Keys112.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full39Test114 : full39Keys114.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full39Test116 : full39Keys116.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full39Test118 : full39Keys118.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full39Test120 : full39Keys120.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full39Test122 : full39Keys122.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full39Test124 : full39Keys124.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full39Test126 : full39Keys126.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full39Test128 : full39Keys128.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full39Test130 : full39Keys130.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full39Test132 : full39Keys132.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full39Test134 : full39Keys134.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full39Test136 : full39Keys136.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full39Test138 : full39Keys138.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full39Test140 : full39Keys140.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full39Test142 : full39Keys142.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full39Test144 : full39Keys144.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full39Test146 : full39Keys146.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full39Test148 : full39Keys148.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full39Test150 : full39Keys150.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full39Test152 : full39Keys152.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full39Test154 : full39Keys154.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full39Test156 : full39Keys156.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full39Test158 : full39Keys158.all (reducedTest full39Book) = true := by decide +kernel
private def full39Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full39Test160 : full39Keys160.all (reducedTest full39Book) = true := by decide +kernel

theorem full39Checked : Restricted full39Book := by
  apply restrictedOfTest
  rw [show groups = full39Keys0 ++ full39Keys2 ++ full39Keys4 ++ full39Keys6 ++ full39Keys8 ++ full39Keys10 ++ full39Keys12 ++ full39Keys14 ++ full39Keys16 ++ full39Keys18 ++ full39Keys20 ++ full39Keys22 ++ full39Keys24 ++ full39Keys26 ++ full39Keys28 ++ full39Keys30 ++ full39Keys32 ++ full39Keys34 ++ full39Keys36 ++ full39Keys38 ++ full39Keys40 ++ full39Keys42 ++ full39Keys44 ++ full39Keys46 ++ full39Keys48 ++ full39Keys50 ++ full39Keys52 ++ full39Keys54 ++ full39Keys56 ++ full39Keys58 ++ full39Keys60 ++ full39Keys62 ++ full39Keys64 ++ full39Keys66 ++ full39Keys68 ++ full39Keys70 ++ full39Keys72 ++ full39Keys74 ++ full39Keys76 ++ full39Keys78 ++ full39Keys80 ++ full39Keys82 ++ full39Keys84 ++ full39Keys86 ++ full39Keys88 ++ full39Keys90 ++ full39Keys92 ++ full39Keys94 ++ full39Keys96 ++ full39Keys98 ++ full39Keys100 ++ full39Keys102 ++ full39Keys104 ++ full39Keys106 ++ full39Keys108 ++ full39Keys110 ++ full39Keys112 ++ full39Keys114 ++ full39Keys116 ++ full39Keys118 ++ full39Keys120 ++ full39Keys122 ++ full39Keys124 ++ full39Keys126 ++ full39Keys128 ++ full39Keys130 ++ full39Keys132 ++ full39Keys134 ++ full39Keys136 ++ full39Keys138 ++ full39Keys140 ++ full39Keys142 ++ full39Keys144 ++ full39Keys146 ++ full39Keys148 ++ full39Keys150 ++ full39Keys152 ++ full39Keys154 ++ full39Keys156 ++ full39Keys158 ++ full39Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full39Test0, full39Test2, full39Test4, full39Test6, full39Test8, full39Test10, full39Test12, full39Test14, full39Test16, full39Test18, full39Test20, full39Test22, full39Test24, full39Test26, full39Test28, full39Test30, full39Test32, full39Test34, full39Test36, full39Test38, full39Test40, full39Test42, full39Test44, full39Test46, full39Test48, full39Test50, full39Test52, full39Test54, full39Test56, full39Test58, full39Test60, full39Test62, full39Test64, full39Test66, full39Test68, full39Test70, full39Test72, full39Test74, full39Test76, full39Test78, full39Test80, full39Test82, full39Test84, full39Test86, full39Test88, full39Test90, full39Test92, full39Test94, full39Test96, full39Test98, full39Test100, full39Test102, full39Test104, full39Test106, full39Test108, full39Test110, full39Test112, full39Test114, full39Test116, full39Test118, full39Test120, full39Test122, full39Test124, full39Test126, full39Test128, full39Test130, full39Test132, full39Test134, full39Test136, full39Test138, full39Test140, full39Test142, full39Test144, full39Test146, full39Test148, full39Test150, full39Test152, full39Test154, full39Test156, full39Test158, full39Test160]

end Erdos151.Order67.Master
