import order67_lean.master.Restricted

/-! Full excess ceiling at 37 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full37Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-119058,3171874,150512,0,7318603,0,0,[],[]⟩
 else ⟨0,0,0,0,1622842,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,4539133,150512,0,4689644,13791649,4019695,[],[]⟩
 else (if j < 57 then ⟨-18236821,0,-10772795,3558908,150512,0,8088793,0,0,[],[]⟩
 else ⟨-217904855,0,0,519438,150512,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-26078622,0,-9379289,4539133,150512,0,5439149,13791649,4019695,[],[]⟩
 else ⟨0,-163023038,-6426250,3213125,244049,0,6358482,0,0,[(6,341215)],[]⟩)
 else (if j < 62 then ⟨0,-218506902,0,519438,150512,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-108066245,-9078266,4539133,150512,0,4689644,11586936,4019695,[],[]⟩
 else ⟨-19576720,0,-20152084,3558908,150512,0,8513559,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-108952428,0,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-19576720,0,-18758578,3558908,150512,0,4689644,5108460,0,[],[]⟩)
 else (if j < 117 then ⟨-19275697,-199304891,-18281790,3558908,150512,0,6431298,0,0,[],[]⟩
 else (if j < 118 then ⟨-1038875,-217468026,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-27117497,-182855372,-18457555,4539133,150512,0,4689644,11586936,4019695,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-115603854,-13206878,3301719,180101,0,6396075,0,0,[],[]⟩
 else ⟨0,-109554474,0,519438,150512,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-107838246,-18156531,4519812,150512,0,4689644,9785813,4000374,[],[]⟩
 else (if j < 169 then ⟨-16058559,0,-19815255,2749231,150512,0,8515480,0,0,[],[]⟩
 else ⟨-72634952,0,0,519438,150512,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-17975558,0,-28137867,3068731,150512,0,4689644,0,0,[],[]⟩
 else ⟨-28457395,-200862059,-39423780,4539133,150512,0,7312769,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2378774,-213749354,0,519438,150512,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-28457395,-250945007,-27836844,4539133,150512,0,4689644,11586936,0,[],[]⟩
 else ⟨-20314572,-125713424,-25790786,3558908,150512,0,6323528,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2077750,-108515599,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-84280839,-117174737,-27535820,4539133,150512,0,4689644,10017666,4019695,[],[]⟩)
 else (if j < 181 then ⟨0,-86221652,-21198547,3425915,432020,0,7139189,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-73236998,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨0,-108460377,-27234797,4539133,150512,0,4689644,8448396,4019695,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-22256517,0,-38910662,3558908,150512,0,10187714,0,0,[],[]⟩
 else ⟨-54476214,0,0,519438,150512,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-30098317,0,-37517156,4539133,150512,0,11780441,13791649,0,[],[]⟩
 else (if j < 229 then ⟨-29797294,-135813464,-48803069,4539133,150512,0,9268431,0,0,[],[]⟩
 else ⟨-3718672,-207350885,0,519438,150512,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-29797294,-348512408,-37216133,4539133,150512,0,4689644,11586936,0,[],[]⟩
 else ⟨-29496271,-137305437,-46932776,4539133,150512,0,7290966,0,0,[],[]⟩)
 else (if j < 234 then ⟨-3417649,-106136825,0,519438,150512,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-95199579,-126192828,-36915109,4539133,150512,0,4689644,10017666,0,[],[]⟩
 else ⟨-23750765,-102128463,-36895760,3858573,150512,0,6591362,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-3116626,-72198123,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-99569627,-117371803,-36614086,4539133,150512,0,4689644,8448396,4019695,[],[]⟩)
 else (if j < 241 then ⟨0,-82357511,-28846772,3343681,150512,0,6112651,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-55078260,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨0,-108657443,-36313063,4539133,150512,0,4689644,28814915,4019695,[(6,3655965)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-37517156,0,-60688094,4539133,150512,0,12267300,0,0,[],[]⟩
 else ⟨-43580971,0,0,519438,150512,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-37216133,-147337053,-58182358,4539133,150512,0,9680010,0,0,[],[]⟩
 else (if j < 288 then ⟨-11137511,-173956858,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-36915109,-137716417,-60496246,4539133,150512,0,6506903,0,0,[(11,380380)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-10836488,-93299743,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-28772286,-104570380,-42679071,3558908,150512,0,5793374,0,0,[],[]⟩)
 else (if j < 294 then ⟨-10535464,-66213355,0,519438,150512,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-36614086,-128095781,-45993375,4539133,150512,0,8328824,8448396,0,[],[]⟩
 else ⟨-24910873,-80693781,-31900703,2853804,262218,0,5360476,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-10234441,-52519650,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨-36313063,-118475145,-45692352,4539133,150512,0,6776077,6879126,0,[],[]⟩)
 else (if j < 301 then ⟨0,-73835083,-31599680,2947341,150512,0,4689644,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-44183018,0,519438,150512,0,0,0,0,[],[]⟩
 else ⟨0,-108854509,-45391329,4539133,150512,0,5805806,5309856,0,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-33631,0,-71087139,4689644,0,150512,17551049,0,0,[],[]⟩
 else ⟨-10506078,0,0,669949,0,150512,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨267393,-122280924,-67629354,4689644,0,150512,13553731,0,0,[],[]⟩
 else (if j < 344 then ⟨32424955,-225763287,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨568416,-111647596,-64171568,4689644,0,150512,10417438,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨32725978,-97572236,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨869439,-101014268,-66242959,4689644,0,150512,6529495,0,0,[(10,394168)],[]⟩)
 else (if j < 352 then ⟨33027001,-54641203,0,669949,0,150512,0,0,0,[],[]⟩
 else (if j < 353 then ⟨10858142,-63739821,-50058872,3478685,0,150512,4689644,0,0,[(4,1294029)],[]⟩
 else ⟨33328025,-33025175,0,669949,0,150512,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨12242725,-54260028,-40376923,3343240,694903,150512,6113105,0,0,[(4,442353)],[]⟩
 else ⟨33629048,-19935149,0,669949,0,150512,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-56013270,-40711342,3754498,935147,150512,4689644,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-11108124,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨-3264488,0,-80466428,4689644,0,150512,25836684,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-11216172,0,0,669949,0,150512,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-2963464,-134208300,-77008643,4689644,0,150512,19099877,0,0,[],[]⟩
 else ⟨29194098,-254279835,0,669949,0,150512,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-2662441,-123335650,-73550857,4689644,0,150512,13684524,0,0,[],[]⟩
 else (if j < 404 then ⟨29495121,-113596450,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨1705412,-100463813,-62911461,4181291,413037,150512,11034671,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨29796144,-66501306,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨2006436,-89830485,-61937214,4181291,189026,150512,7058057,0,0,[],[]⟩)
 else (if j < 412 then ⟨30097168,-42803222,0,669949,0,150512,0,0,0,[],[]⟩
 else (if j < 413 then ⟨9898321,-59974423,-49756212,3232433,763550,150512,7418783,0,0,[(5,674736)],[]⟩
 else ⟨30398191,-28463963,0,669949,0,150512,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨8564594,-58003205,-49455188,3436777,954432,150512,6109077,0,0,[(6,542392)],[]⟩
 else ⟨30699214,-18804116,0,669949,0,150512,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-58072778,-49789607,3754498,935147,150512,4736735,0,0,[(2,357842)],[]⟩
 else (if j < 452 then ⟨0,-11818218,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨-6750983,-146135676,-86989978,4689644,0,0,28045969,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨22998393,-255580734,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨-6449960,-135263026,-83532192,4689644,0,0,18191537,0,0,[],[]⟩)
 else (if j < 460 then ⟨23299416,-117495263,0,669949,0,150512,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-4490292,-112661305,-71909485,4181291,508354,150512,13375757,0,0,[],[]⟩
 else ⟨23600440,-71266091,0,669949,0,150512,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨1766842,-85916679,-59436524,3436777,1162861,150512,12207570,0,0,[],[]⟩
 else ⟨23901463,-48000993,0,669949,0,150512,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨2067866,-75363637,-59135501,3436777,978993,150512,8341923,0,0,[(3,594442)],[]⟩
 else (if j < 472 then ⟨24202486,-33921525,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨2368889,-67514113,-58834477,3436777,1062235,150512,6520404,0,0,[(5,737113)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨24503509,-24434872,0,669949,0,150512,0,0,0,[],[]⟩
 else ⟨5977687,-53748121,-58533454,3023305,1552646,150512,5907086,0,0,[],[]⟩)
 else (if j < 480 then ⟨-26385546,-10259816,0,669949,0,150512,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-49019838,-58232431,2960752,1728893,150512,4689644,0,0,[(2,3064594)],[]⟩
 else ⟨0,-12350788,0,669949,0,150512,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-40375402,-69417859,0,0,0,4689644,0,0,[],[]⟩
 else ⟨-55900415,-276954652,0,10096488,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-29742073,-69116836,0,0,0,4689644,0,0,[],[]⟩
 else (if j < 520 then ⟨22764329,-62521117,0,0,0,150512,0,0,0,[],[]⟩
 else ⟨0,-22857866,-68815813,0,0,0,4689644,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨23065352,-41726546,0,0,0,150512,0,0,0,[],[]⟩
 else ⟨0,-17208459,-68514790,0,0,0,4689644,0,0,[],[]⟩)
 else (if j < 528 then ⟨23366375,-29129395,0,0,0,150512,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-11776738,-68213766,0,0,0,4689644,0,0,[],[]⟩
 else ⟨23667398,-20630952,0,0,0,150512,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-9605422,-67912743,0,0,0,4689644,0,0,[],[]⟩
 else ⟨10086938,-10508492,0,0,0,150512,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7434106,-67611720,0,0,0,4689644,0,0,[],[]⟩
 else (if j < 540 then ⟨12709789,-8337175,0,0,0,150512,0,0,0,[],[]⟩
 else ⟨0,-5262789,-67310697,0,0,0,4689644,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4058696,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-105593096,-409403377,0,15571238,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-30566780,-78195102,0,0,0,4689644,0,0,[],[]⟩
 else (if j < 580 then ⟨-1886656,-88314477,0,2645561,0,0,0,0,0,[],[]⟩
 else ⟨0,-24917374,-77894079,0,0,0,4689644,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨19578856,-26884509,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-21156027,-77593055,0,0,0,4689644,0,0,[],[]⟩)
 else (if j < 588 then ⟨14379540,-26225313,0,386519,124225,150512,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-18984711,-77292032,0,0,0,4689644,0,0,[],[]⟩
 else ⟨12451004,-26840945,0,665214,2074245,150512,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-16813394,-76991009,0,0,0,4689644,0,0,[],[]⟩
 else ⟨8631616,-29820142,0,1180265,1993329,150512,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-14642078,-76689986,0,0,0,4689644,0,0,[],[]⟩
 else (if j < 600 then ⟨15016049,-20947633,0,720862,3064948,0,0,0,0,[],[]⟩
 else ⟨0,-12470762,-76388962,0,0,0,4689644,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-21865230,0,1029754,2824703,0,0,0,0,[],[]⟩
 else ⟨13383151,-35165811,0,0,2458412,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-30535316,-86972344,0,0,0,4689644,0,0,[],[]⟩
 else (if j < 644 then ⟨13684175,-29933270,0,0,2666089,0,0,0,0,[],[]⟩
 else ⟨0,-28364000,-86671321,0,0,0,4689644,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨9277122,-33647049,0,588510,2532340,0,0,0,0,[],[]⟩
 else ⟨0,-26192683,-86370298,0,0,0,4689644,0,0,[],[]⟩)
 else (if j < 652 then ⟨7586220,-33965639,0,837500,2651858,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-24021367,-86069275,0,0,0,4689644,0,0,[],[]⟩
 else ⟨6349214,-33716859,0,1029754,2733710,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-21850050,-85768251,0,0,0,4689644,0,0,[],[]⟩
 else ⟨-2201597,-30577643,0,932964,3219929,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-19678734,-85467228,0,0,0,4689644,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-25173829,0,579817,3385447,0,0,0,0,[],[]⟩
 else ⟨7001229,-38427596,0,98533,3625987,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨7302252,-38708742,0,0,4517272,0,0,0,0,[],[]⟩
 else ⟨-1902079,-39359702,0,626007,3806037,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-641422,-35716339,0,107154,4908785,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-12641750,-38187952,0,366255,5092653,0,0,0,0,[],[]⟩
 else ⟨0,-34057896,0,0,5316664,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-2077037,-45936592,0,98533,4357180,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-8599562,-62224258,0,951477,4810318,0,0,0,0,[],[]⟩
 else ⟨-14378954,-71256247,0,1676179,4845668,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-13940746,-58020020,0,661975,5842723,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-37518489,-52684808,0,910777,5092653,0,0,0,0,[],[]⟩
 else ⟨0,-49907423,0,527363,5436325,0,0,0,0,[],[]⟩))))))))

def full37Book : Book := ⟨37,false,false,-36528264,-240180576,0,0,0,0,150512,669949,⟨110,15,8,1,0,1,0,0⟩,full37Rates⟩

private def full37Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full37Test0 : full37Keys0.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full37Test2 : full37Keys2.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full37Test4 : full37Keys4.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full37Test6 : full37Keys6.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full37Test8 : full37Keys8.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full37Test10 : full37Keys10.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full37Test12 : full37Keys12.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full37Test14 : full37Keys14.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full37Test16 : full37Keys16.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full37Test18 : full37Keys18.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full37Test20 : full37Keys20.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full37Test22 : full37Keys22.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full37Test24 : full37Keys24.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full37Test26 : full37Keys26.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full37Test28 : full37Keys28.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full37Test30 : full37Keys30.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full37Test32 : full37Keys32.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full37Test34 : full37Keys34.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full37Test36 : full37Keys36.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full37Test38 : full37Keys38.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full37Test40 : full37Keys40.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full37Test42 : full37Keys42.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full37Test44 : full37Keys44.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full37Test46 : full37Keys46.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full37Test48 : full37Keys48.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full37Test50 : full37Keys50.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full37Test52 : full37Keys52.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full37Test54 : full37Keys54.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full37Test56 : full37Keys56.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full37Test58 : full37Keys58.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full37Test60 : full37Keys60.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full37Test62 : full37Keys62.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full37Test64 : full37Keys64.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full37Test66 : full37Keys66.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full37Test68 : full37Keys68.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full37Test70 : full37Keys70.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full37Test72 : full37Keys72.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full37Test74 : full37Keys74.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full37Test76 : full37Keys76.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full37Test78 : full37Keys78.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full37Test80 : full37Keys80.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full37Test82 : full37Keys82.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full37Test84 : full37Keys84.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full37Test86 : full37Keys86.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full37Test88 : full37Keys88.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full37Test90 : full37Keys90.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full37Test92 : full37Keys92.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full37Test94 : full37Keys94.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full37Test96 : full37Keys96.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full37Test98 : full37Keys98.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full37Test100 : full37Keys100.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full37Test102 : full37Keys102.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full37Test104 : full37Keys104.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full37Test106 : full37Keys106.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full37Test108 : full37Keys108.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full37Test110 : full37Keys110.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full37Test112 : full37Keys112.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full37Test114 : full37Keys114.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full37Test116 : full37Keys116.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full37Test118 : full37Keys118.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full37Test120 : full37Keys120.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full37Test122 : full37Keys122.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full37Test124 : full37Keys124.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full37Test126 : full37Keys126.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full37Test128 : full37Keys128.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full37Test130 : full37Keys130.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full37Test132 : full37Keys132.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full37Test134 : full37Keys134.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full37Test136 : full37Keys136.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full37Test138 : full37Keys138.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full37Test140 : full37Keys140.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full37Test142 : full37Keys142.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full37Test144 : full37Keys144.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full37Test146 : full37Keys146.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full37Test148 : full37Keys148.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full37Test150 : full37Keys150.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full37Test152 : full37Keys152.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full37Test154 : full37Keys154.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full37Test156 : full37Keys156.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full37Test158 : full37Keys158.all (reducedTest full37Book) = true := by decide +kernel
private def full37Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full37Test160 : full37Keys160.all (reducedTest full37Book) = true := by decide +kernel

theorem full37Checked : Restricted full37Book := by
  apply restrictedOfTest
  rw [show groups = full37Keys0 ++ full37Keys2 ++ full37Keys4 ++ full37Keys6 ++ full37Keys8 ++ full37Keys10 ++ full37Keys12 ++ full37Keys14 ++ full37Keys16 ++ full37Keys18 ++ full37Keys20 ++ full37Keys22 ++ full37Keys24 ++ full37Keys26 ++ full37Keys28 ++ full37Keys30 ++ full37Keys32 ++ full37Keys34 ++ full37Keys36 ++ full37Keys38 ++ full37Keys40 ++ full37Keys42 ++ full37Keys44 ++ full37Keys46 ++ full37Keys48 ++ full37Keys50 ++ full37Keys52 ++ full37Keys54 ++ full37Keys56 ++ full37Keys58 ++ full37Keys60 ++ full37Keys62 ++ full37Keys64 ++ full37Keys66 ++ full37Keys68 ++ full37Keys70 ++ full37Keys72 ++ full37Keys74 ++ full37Keys76 ++ full37Keys78 ++ full37Keys80 ++ full37Keys82 ++ full37Keys84 ++ full37Keys86 ++ full37Keys88 ++ full37Keys90 ++ full37Keys92 ++ full37Keys94 ++ full37Keys96 ++ full37Keys98 ++ full37Keys100 ++ full37Keys102 ++ full37Keys104 ++ full37Keys106 ++ full37Keys108 ++ full37Keys110 ++ full37Keys112 ++ full37Keys114 ++ full37Keys116 ++ full37Keys118 ++ full37Keys120 ++ full37Keys122 ++ full37Keys124 ++ full37Keys126 ++ full37Keys128 ++ full37Keys130 ++ full37Keys132 ++ full37Keys134 ++ full37Keys136 ++ full37Keys138 ++ full37Keys140 ++ full37Keys142 ++ full37Keys144 ++ full37Keys146 ++ full37Keys148 ++ full37Keys150 ++ full37Keys152 ++ full37Keys154 ++ full37Keys156 ++ full37Keys158 ++ full37Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full37Test0, full37Test2, full37Test4, full37Test6, full37Test8, full37Test10, full37Test12, full37Test14, full37Test16, full37Test18, full37Test20, full37Test22, full37Test24, full37Test26, full37Test28, full37Test30, full37Test32, full37Test34, full37Test36, full37Test38, full37Test40, full37Test42, full37Test44, full37Test46, full37Test48, full37Test50, full37Test52, full37Test54, full37Test56, full37Test58, full37Test60, full37Test62, full37Test64, full37Test66, full37Test68, full37Test70, full37Test72, full37Test74, full37Test76, full37Test78, full37Test80, full37Test82, full37Test84, full37Test86, full37Test88, full37Test90, full37Test92, full37Test94, full37Test96, full37Test98, full37Test100, full37Test102, full37Test104, full37Test106, full37Test108, full37Test110, full37Test112, full37Test114, full37Test116, full37Test118, full37Test120, full37Test122, full37Test124, full37Test126, full37Test128, full37Test130, full37Test132, full37Test134, full37Test136, full37Test138, full37Test140, full37Test142, full37Test144, full37Test146, full37Test148, full37Test150, full37Test152, full37Test154, full37Test156, full37Test158, full37Test160]

end Erdos151.Order67.Master
