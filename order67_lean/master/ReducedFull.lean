import order67_lean.master.Restricted

/-! Universal full excess ceiling through 31 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def simpleFullRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,3974726,0,0,7462610,0,0,[(6,353991),(9,399258)],[]⟩
 else ⟨0,0,0,0,1059725,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,6833359,0,0,6833359,28586333,5857165,[],[]⟩
 else (if j < 57 then ⟨-17991190,0,-7949452,3974726,0,0,7130964,0,0,[(3,1450162)],[]⟩
 else ⟨-131405922,0,0,976194,0,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-36659029,0,-13666718,6308206,0,0,6833359,20183878,5332012,[],[]⟩
 else ⟨0,-76100450,-7949452,3974726,0,0,7438416,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-131405922,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-120558377,-13666718,6809117,0,0,6833359,22626645,5832923,[(10,9697)],[]⟩
 else ⟨-26301356,0,-23846126,4769448,0,0,9242015,0,0,[(7,135562)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-65702961,0,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-34636248,0,-27333437,5811310,0,0,6833359,12233538,0,[],[]⟩)
 else (if j < 117 then ⟨-19943579,-126638569,-15898904,3974726,0,0,7226774,0,0,[],[]⟩
 else (if j < 118 then ⟨-1952388,-129453533,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-38361561,-117625173,-27333437,6276974,0,0,6833359,13966899,5300780,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-73291074,-15898904,3974726,0,0,7226774,0,0,[],[]⟩
 else ⟨0,-65702961,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-120025676,-27333437,6768838,0,0,6833359,16506589,5792644,[(7,36869)],[]⟩
 else (if j < 169 then ⟨-21895967,0,-23848355,3974726,0,0,9442225,0,0,[],[]⟩
 else ⟨-43801974,0,0,976194,0,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-33014888,0,-41000155,5364591,0,0,6833359,5086042,0,[],[]⟩
 else ⟨-27256743,-142146180,-30069630,4579410,87217,0,8192942,0,0,[(9,189898)],[]⟩)
 else (if j < 174 then ⟨-3904777,-123596368,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-44765033,-146186952,-41000155,6833359,0,0,8613520,22869066,5857165,[],[]⟩
 else ⟨-29570099,-88407963,-33441021,4933992,0,0,8345829,0,0,[(5,473908)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-3904777,-63750572,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-41434881,-124002308,-41000155,6417090,0,0,6833359,10491496,5440896,[],[]⟩)
 else (if j < 181 then ⟨0,-67793756,-25999755,4189866,0,0,7455702,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-43801974,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨0,-121798575,-41000155,6833359,0,0,6833359,11434533,5857165,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-23848355,0,-37515074,3974726,0,0,9514692,0,0,[],[]⟩
 else ⟨-32851480,0,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-46717421,0,-54666873,6833359,0,0,13521656,28586333,0,[],[]⟩
 else (if j < 229 then ⟨-23848355,-187935356,-31797807,3974726,0,0,7066179,0,0,[],[]⟩
 else ⟨-5857165,-113834427,0,976194,0,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-46717421,-161395481,-54666873,6833359,0,0,11045274,22869066,0,[],[]⟩
 else ⟨-30206133,-99667427,-45324708,4769448,0,0,7428559,0,0,[(5,1305722)],[]⟩)
 else (if j < 234 then ⟨-5857165,-59845796,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-46717421,-149201292,-54666873,6833359,0,0,9256291,17151800,5857165,[],[]⟩
 else ⟨-28418993,-81675730,-37271256,4513349,43609,0,7684548,0,0,[(4,838513)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-5857165,-41849586,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-42636106,-124763157,-54666873,6323195,0,0,6833359,3271902,5347001,[],[]⟩)
 else (if j < 241 then ⟨0,-65476931,-32790794,4074025,0,0,7220644,0,0,[(6,962792)],[]⟩
 else (if j < 242 then ⟨0,-32851480,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨0,-121735926,-54666873,6705151,0,0,6833359,4679656,5728957,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-54666873,0,-96919924,6833359,0,0,10403440,0,0,[],[]⟩
 else ⟨-26281184,0,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-46698528,-152698976,-75265968,5837316,0,0,8103702,0,0,[],[]⟩
 else (if j < 288 then ⟨-13806617,-76179455,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-36669808,-110418627,-49491262,4583726,0,0,7564770,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-13806617,-44993036,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-32146676,-84655042,-40183345,4018335,0,0,7032085,0,0,[(6,403326)],[]⟩)
 else (if j < 294 then ⟨-15897902,-33203373,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-48863293,-134804892,-68333591,6107912,0,0,6833359,0,0,[],[]⟩
 else ⟨-31797807,-71414245,-39747259,3974726,0,0,6833359,0,0,[(5,701736)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-19407238,-27999671,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-51950823,-131873294,-68333591,6493853,0,0,6833359,285167,5517659,[],[]⟩)
 else (if j < 301 then ⟨0,-63490957,-39747259,3974726,0,0,6833359,0,0,[(3,244822),(5,755144)],[]⟩
 else (if j < 302 then ⟨0,-26281184,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨0,-126467711,-68333591,6776712,0,0,6833359,721531,5800517,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-37026526,0,-101500031,6693221,140138,0,18872283,0,0,[],[]⟩
 else ⟨-24829569,0,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-32542110,-286542043,-86685269,6132669,700690,0,11045050,0,0,[],[]⟩
 else (if j < 344 then ⟨8709689,-192525863,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-46337446,-158506435,-94572864,6833359,0,0,9918251,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8709689,-91908087,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-32278709,-125656501,-72904417,5852393,980966,0,13013743,0,0,[(7,101967)],[]⟩)
 else (if j < 352 then ⟨8709689,-58368828,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-24921263,-97291478,-64260270,5180063,500754,0,10297049,0,0,[(7,299930)],[]⟩
 else ⟨8709689,-41599199,0,976194,0,0,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-15403393,-68183285,-53796890,3990329,859243,0,8941837,0,0,[],[]⟩
 else ⟨8709689,-31537421,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-59175405,-53413977,3942465,715651,0,8340116,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-24829569,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-40100019,0,-116568130,6833359,0,0,26393863,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-24629439,0,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-35615602,-168711652,-101753367,6272807,560552,0,21528826,0,0,[],[]⟩
 else ⟨6757301,-212949883,0,976194,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-34494498,-154359935,-94506057,6132669,700690,0,17231546,0,0,[],[]⟩
 else (if j < 404 then ⟨6757301,-103096291,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-33373394,-140008218,-96224423,5992531,840828,0,11296033,0,0,[(10,896568)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨6757301,-66478427,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-19165822,-92025724,-67080695,3974726,1826678,0,12025499,0,0,[(4,1006461)],[]⟩)
 else (if j < 412 then ⟨6757301,-48169495,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-20260148,-81082705,-69352592,4353375,663246,0,8507721,0,0,[(3,2014247)],[]⟩
 else ⟨6757301,-37184136,0,976194,0,0,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-18244272,-73260037,-67080695,3974726,1365903,0,7225313,0,0,[(2,4435629)],[]⟩
 else ⟨6757301,-29860563,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-65772668,-67080695,3974726,1269060,0,6833359,0,0,[(2,4442506),(3,713954)],[]⟩
 else (if j < 452 then ⟨0,-24629439,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-46822078,-195554102,-124517581,6833359,0,0,25651417,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨35242,-196081428,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-42337662,-168711652,-109574156,6272807,560552,0,20030884,0,0,[],[]⟩)
 else (if j < 460 then ⟨35242,-98023093,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-23438359,-113844579,-80747414,3910394,2922965,0,22426791,0,0,[(4,160829)],[]⟩
 else ⟨35242,-65336982,0,976194,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-23438359,-105924254,-80747414,3910394,2782827,0,16574354,0,0,[(2,1442762)],[]⟩
 else ⟨35242,-48993926,0,976194,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-23438359,-100806688,-80747414,3910394,2922965,0,13202865,0,0,[(4,721381)],[]⟩
 else (if j < 472 then ⟨35242,-39188092,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-20075047,-85038635,-80747414,3489980,2922965,0,8949011,0,0,[(2,4946212)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨35242,-32650870,0,976194,0,0,0,0,0,[],[]⟩
 else ⟨-23438359,-82163278,-80747414,3910394,2362413,0,7848769,0,0,[(2,4806074)],[]⟩)
 else (if j < 480 then ⟨-100167708,-13666718,0,976194,0,0,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-84847542,-80747414,3974726,2858633,0,6833359,0,0,[(5,749860)],[]⟩
 else ⟨0,-24479342,0,976194,0,0,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-104657,-37853195,-94414132,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-38714004,-147381525,0,4826168,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-104657,-24810551,-94414132,0,0,0,6833359,0,0,[],[]⟩
 else (if j < 520 then ⟨-104657,-43592660,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-104657,-16393186,-94414132,0,0,0,6833359,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-104657,-32720659,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-104657,-10470494,-94414132,0,0,0,6833359,0,0,[],[]⟩)
 else (if j < 528 then ⟨-104657,-26197459,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-104657,-8197946,-94414132,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-27406082,-8197946,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-104657,-6766644,-94414132,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-42019707,-6766644,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-104657,-5335342,-94414132,0,0,0,6833359,0,0,[],[]⟩
 else (if j < 540 then ⟨-88723184,-5335342,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-3904040,-94414132,0,0,0,6833359,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-14600658,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-20653533,-69351755,0,1574928,1620812,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-8054109,-24810551,-108080850,0,0,0,6833359,0,0,[],[]⟩
 else (if j < 580 then ⟨-13252009,-37805301,0,649738,937994,0,0,0,0,[],[]⟩
 else ⟨-8054109,-18945480,-108080850,0,0,0,6833359,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-17223559,-37024449,0,1146181,0,0,0,0,0,[],[]⟩
 else ⟨-8054109,-17514178,-108080850,0,0,0,6833359,0,0,[],[]⟩)
 else (if j < 588 then ⟨-18897266,-25460664,0,794649,0,0,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-8054109,-16082877,-108080850,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-8054109,-16082877,0,0,166767,0,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-8054109,-14651575,-108080850,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-8054109,-14651575,0,0,53191,0,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-8054109,-13220273,-108080850,0,0,0,6833359,0,0,[],[]⟩
 else (if j < 600 then ⟨-130877300,-13220273,0,0,2961346,0,0,0,0,[],[]⟩
 else ⟨0,-11788971,-108080850,0,0,0,6833359,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-13140592,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-16003560,-28950575,0,0,2278507,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨-16003560,-26830411,-121747569,0,0,0,6833359,0,0,[],[]⟩
 else (if j < 644 then ⟨-23123664,-57187347,0,890013,3796050,0,0,0,0,[],[]⟩
 else ⟨-16003560,-25399109,-121747569,0,0,0,6833359,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨-28103163,-60776736,0,1512450,3437521,0,0,0,0,[],[]⟩
 else ⟨-16003560,-23967807,-121747569,0,0,0,6833359,0,0,[],[]⟩)
 else (if j < 652 then ⟨-21944457,-52564275,0,547903,4740479,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨-16003560,-22536505,-121747569,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-73103717,-22874954,0,0,3559292,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-16003560,-21105204,-121747569,0,0,0,6833359,0,0,[],[]⟩
 else ⟨-151078826,-21586038,0,0,3568686,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-19673902,-121747569,0,0,0,6833359,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-53445316,0,0,6521322,0,0,0,0,[],[]⟩
 else ⟨-29242198,-36482521,0,176718,3259473,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-38257145,-72577535,0,1788017,3961644,0,0,0,0,[],[]⟩
 else ⟨-32260542,-57567595,0,0,5896147,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-80192262,-37430134,0,0,4689302,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-163032720,-37324673,0,0,4913313,0,0,0,0,[],[]⟩
 else ⟨0,-68943200,0,0,7403324,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-48230724,-97143022,0,1507170,6097094,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-54412364,-107580065,0,2222369,6154600,0,0,0,0,[],[]⟩
 else ⟨-58753830,-114336760,0,2822558,6097094,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-106328909,-60812376,0,1490883,4217622,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-166893836,-50568908,0,0,5634340,0,0,0,0,[],[]⟩
 else ⟨0,-86921780,0,0,8462519,0,0,0,0,[],[]⟩))))))))

def simpleFullBook : Book := ⟨31,false,false,-131405922,-131405922,0,0,0,0,0,976194,⟨122,14,10,0,0,1,0,0⟩,simpleFullRates⟩

def simpleFullKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
theorem simpleFullTest0 : simpleFullKeys0.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
theorem simpleFullTest2 : simpleFullKeys2.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
theorem simpleFullTest4 : simpleFullKeys4.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
theorem simpleFullTest6 : simpleFullKeys6.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
theorem simpleFullTest8 : simpleFullKeys8.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
theorem simpleFullTest10 : simpleFullKeys10.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
theorem simpleFullTest12 : simpleFullKeys12.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
theorem simpleFullTest14 : simpleFullKeys14.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
theorem simpleFullTest16 : simpleFullKeys16.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
theorem simpleFullTest18 : simpleFullKeys18.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
theorem simpleFullTest20 : simpleFullKeys20.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
theorem simpleFullTest22 : simpleFullKeys22.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
theorem simpleFullTest24 : simpleFullKeys24.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
theorem simpleFullTest26 : simpleFullKeys26.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
theorem simpleFullTest28 : simpleFullKeys28.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
theorem simpleFullTest30 : simpleFullKeys30.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
theorem simpleFullTest32 : simpleFullKeys32.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
theorem simpleFullTest34 : simpleFullKeys34.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
theorem simpleFullTest36 : simpleFullKeys36.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
theorem simpleFullTest38 : simpleFullKeys38.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
theorem simpleFullTest40 : simpleFullKeys40.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
theorem simpleFullTest42 : simpleFullKeys42.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
theorem simpleFullTest44 : simpleFullKeys44.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
theorem simpleFullTest46 : simpleFullKeys46.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
theorem simpleFullTest48 : simpleFullKeys48.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
theorem simpleFullTest50 : simpleFullKeys50.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
theorem simpleFullTest52 : simpleFullKeys52.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
theorem simpleFullTest54 : simpleFullKeys54.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
theorem simpleFullTest56 : simpleFullKeys56.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
theorem simpleFullTest58 : simpleFullKeys58.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
theorem simpleFullTest60 : simpleFullKeys60.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
theorem simpleFullTest62 : simpleFullKeys62.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
theorem simpleFullTest64 : simpleFullKeys64.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
theorem simpleFullTest66 : simpleFullKeys66.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
theorem simpleFullTest68 : simpleFullKeys68.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
theorem simpleFullTest70 : simpleFullKeys70.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
theorem simpleFullTest72 : simpleFullKeys72.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
theorem simpleFullTest74 : simpleFullKeys74.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
theorem simpleFullTest76 : simpleFullKeys76.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
theorem simpleFullTest78 : simpleFullKeys78.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
theorem simpleFullTest80 : simpleFullKeys80.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
theorem simpleFullTest82 : simpleFullKeys82.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
theorem simpleFullTest84 : simpleFullKeys84.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
theorem simpleFullTest86 : simpleFullKeys86.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
theorem simpleFullTest88 : simpleFullKeys88.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
theorem simpleFullTest90 : simpleFullKeys90.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
theorem simpleFullTest92 : simpleFullKeys92.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
theorem simpleFullTest94 : simpleFullKeys94.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
theorem simpleFullTest96 : simpleFullKeys96.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
theorem simpleFullTest98 : simpleFullKeys98.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
theorem simpleFullTest100 : simpleFullKeys100.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
theorem simpleFullTest102 : simpleFullKeys102.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
theorem simpleFullTest104 : simpleFullKeys104.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
theorem simpleFullTest106 : simpleFullKeys106.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
theorem simpleFullTest108 : simpleFullKeys108.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
theorem simpleFullTest110 : simpleFullKeys110.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
theorem simpleFullTest112 : simpleFullKeys112.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
theorem simpleFullTest114 : simpleFullKeys114.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
theorem simpleFullTest116 : simpleFullKeys116.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
theorem simpleFullTest118 : simpleFullKeys118.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
theorem simpleFullTest120 : simpleFullKeys120.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
theorem simpleFullTest122 : simpleFullKeys122.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
theorem simpleFullTest124 : simpleFullKeys124.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
theorem simpleFullTest126 : simpleFullKeys126.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
theorem simpleFullTest128 : simpleFullKeys128.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
theorem simpleFullTest130 : simpleFullKeys130.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
theorem simpleFullTest132 : simpleFullKeys132.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
theorem simpleFullTest134 : simpleFullKeys134.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
theorem simpleFullTest136 : simpleFullKeys136.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
theorem simpleFullTest138 : simpleFullKeys138.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
theorem simpleFullTest140 : simpleFullKeys140.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
theorem simpleFullTest142 : simpleFullKeys142.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
theorem simpleFullTest144 : simpleFullKeys144.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
theorem simpleFullTest146 : simpleFullKeys146.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
theorem simpleFullTest148 : simpleFullKeys148.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
theorem simpleFullTest150 : simpleFullKeys150.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
theorem simpleFullTest152 : simpleFullKeys152.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
theorem simpleFullTest154 : simpleFullKeys154.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
theorem simpleFullTest156 : simpleFullKeys156.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
theorem simpleFullTest158 : simpleFullKeys158.all (reducedTest simpleFullBook) = true := by decide +kernel
def simpleFullKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
theorem simpleFullTest160 : simpleFullKeys160.all (reducedTest simpleFullBook) = true := by decide +kernel

theorem simpleFullChecked : Restricted simpleFullBook := by
  apply restrictedOfTest
  rw [show groups = simpleFullKeys0 ++ simpleFullKeys2 ++ simpleFullKeys4 ++ simpleFullKeys6 ++ simpleFullKeys8 ++ simpleFullKeys10 ++ simpleFullKeys12 ++ simpleFullKeys14 ++ simpleFullKeys16 ++ simpleFullKeys18 ++ simpleFullKeys20 ++ simpleFullKeys22 ++ simpleFullKeys24 ++ simpleFullKeys26 ++ simpleFullKeys28 ++ simpleFullKeys30 ++ simpleFullKeys32 ++ simpleFullKeys34 ++ simpleFullKeys36 ++ simpleFullKeys38 ++ simpleFullKeys40 ++ simpleFullKeys42 ++ simpleFullKeys44 ++ simpleFullKeys46 ++ simpleFullKeys48 ++ simpleFullKeys50 ++ simpleFullKeys52 ++ simpleFullKeys54 ++ simpleFullKeys56 ++ simpleFullKeys58 ++ simpleFullKeys60 ++ simpleFullKeys62 ++ simpleFullKeys64 ++ simpleFullKeys66 ++ simpleFullKeys68 ++ simpleFullKeys70 ++ simpleFullKeys72 ++ simpleFullKeys74 ++ simpleFullKeys76 ++ simpleFullKeys78 ++ simpleFullKeys80 ++ simpleFullKeys82 ++ simpleFullKeys84 ++ simpleFullKeys86 ++ simpleFullKeys88 ++ simpleFullKeys90 ++ simpleFullKeys92 ++ simpleFullKeys94 ++ simpleFullKeys96 ++ simpleFullKeys98 ++ simpleFullKeys100 ++ simpleFullKeys102 ++ simpleFullKeys104 ++ simpleFullKeys106 ++ simpleFullKeys108 ++ simpleFullKeys110 ++ simpleFullKeys112 ++ simpleFullKeys114 ++ simpleFullKeys116 ++ simpleFullKeys118 ++ simpleFullKeys120 ++ simpleFullKeys122 ++ simpleFullKeys124 ++ simpleFullKeys126 ++ simpleFullKeys128 ++ simpleFullKeys130 ++ simpleFullKeys132 ++ simpleFullKeys134 ++ simpleFullKeys136 ++ simpleFullKeys138 ++ simpleFullKeys140 ++ simpleFullKeys142 ++ simpleFullKeys144 ++ simpleFullKeys146 ++ simpleFullKeys148 ++ simpleFullKeys150 ++ simpleFullKeys152 ++ simpleFullKeys154 ++ simpleFullKeys156 ++ simpleFullKeys158 ++ simpleFullKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, simpleFullTest0, simpleFullTest2, simpleFullTest4, simpleFullTest6, simpleFullTest8, simpleFullTest10, simpleFullTest12, simpleFullTest14, simpleFullTest16, simpleFullTest18, simpleFullTest20, simpleFullTest22, simpleFullTest24, simpleFullTest26, simpleFullTest28, simpleFullTest30, simpleFullTest32, simpleFullTest34, simpleFullTest36, simpleFullTest38, simpleFullTest40, simpleFullTest42, simpleFullTest44, simpleFullTest46, simpleFullTest48, simpleFullTest50, simpleFullTest52, simpleFullTest54, simpleFullTest56, simpleFullTest58, simpleFullTest60, simpleFullTest62, simpleFullTest64, simpleFullTest66, simpleFullTest68, simpleFullTest70, simpleFullTest72, simpleFullTest74, simpleFullTest76, simpleFullTest78, simpleFullTest80, simpleFullTest82, simpleFullTest84, simpleFullTest86, simpleFullTest88, simpleFullTest90, simpleFullTest92, simpleFullTest94, simpleFullTest96, simpleFullTest98, simpleFullTest100, simpleFullTest102, simpleFullTest104, simpleFullTest106, simpleFullTest108, simpleFullTest110, simpleFullTest112, simpleFullTest114, simpleFullTest116, simpleFullTest118, simpleFullTest120, simpleFullTest122, simpleFullTest124, simpleFullTest126, simpleFullTest128, simpleFullTest130, simpleFullTest132, simpleFullTest134, simpleFullTest136, simpleFullTest138, simpleFullTest140, simpleFullTest142, simpleFullTest144, simpleFullTest146, simpleFullTest148, simpleFullTest150, simpleFullTest152, simpleFullTest154, simpleFullTest156, simpleFullTest158, simpleFullTest160]

end Erdos151.Order67.Master
