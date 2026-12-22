import order67_lean.master.Restricted

/-! Full excess ceiling at 33 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full33Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-2099651,3597186,111082,0,7518216,0,0,[],[]⟩
 else ⟨0,0,0,0,1585584,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,5136930,111082,0,5248012,17497091,4498296,[],[]⟩
 else (if j < 57 then ⟨-11178243,0,-7548292,3433195,111082,0,8001192,0,0,[],[]⟩
 else ⟨-194634259,0,0,638634,111082,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-24808126,0,-10496024,5136930,111082,0,6027326,17497091,4498296,[],[]⟩
 else ⟨0,-147576495,-6774442,3387221,111082,0,6562693,0,0,[(9,311059)],[]⟩)
 else (if j < 62 then ⟨0,-195078587,0,638634,111082,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-110176129,-10273860,5132345,111082,0,5248012,14642534,4493711,[],[]⟩
 else ⟨-12677675,0,-18044316,3433195,111082,0,8289828,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-97317130,0,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-26307558,0,-20992049,5136930,111082,0,7226292,17497091,0,[],[]⟩)
 else (if j < 117 then ⟨-12455511,-192696864,-15022618,3433195,111082,0,6367275,0,0,[],[]⟩
 else (if j < 118 then ⟨-1277268,-193801319,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-21454838,-105936270,-20769885,4558111,111082,0,5248012,7751723,3919477,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-105348889,-13548884,3387221,111082,0,6400944,0,0,[(10,209965)],[]⟩
 else ⟨0,-97761458,0,638634,111082,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-110192561,-20547720,5099218,111082,0,5248012,11445482,4460584,[],[]⟩
 else (if j < 169 then ⟨-14177107,0,-28540341,3433195,111082,0,8765584,0,0,[],[]⟩
 else ⟨-64878086,0,0,638634,111082,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-15086886,0,-31488073,3546917,111082,0,5248012,0,0,[(9,175896)],[]⟩
 else ⟨-12091327,-221949451,-19927794,2967291,111082,0,5248012,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2776700,-189525187,0,638634,111082,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-27584826,-131206157,-31265909,5136930,111082,0,7379647,14697557,0,[],[]⟩
 else ⟨-24018143,-111331303,-37924988,4718865,111082,0,7799375,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2554536,-96484190,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-27362662,-121364860,-31043745,5136930,111082,0,6197093,11898022,4498296,[],[]⟩)
 else (if j < 181 then ⟨0,-87200889,-20323326,3387221,111082,0,6363595,0,0,[(10,139977)],[]⟩
 else (if j < 182 then ⟨0,-65322415,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨0,-111767430,-30821581,5136930,111082,0,5248012,9098487,4498296,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-34634824,0,-59481188,5136930,111082,0,10802055,0,0,[],[]⟩
 else ⟨-48658565,0,0,638634,111082,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-34634824,0,-41984097,5136930,111082,0,12201620,17497091,0,[],[]⟩
 else (if j < 229 then ⟨-21825656,-216188116,-37578985,3563555,111082,0,5623589,0,0,[],[]⟩
 else ⟨-9865254,-165482826,0,638634,111082,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-34412660,-142584377,-41761933,5136930,111082,0,9882535,14697557,0,[],[]⟩
 else ⟨-31860845,-125754129,-49943315,4845724,111082,0,7668892,0,0,[],[]⟩)
 else (if j < 234 then ⟨-9643090,-88118368,0,638634,111082,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-34190496,-132743081,-41539769,5136930,111082,0,8000684,11898022,0,[],[]⟩
 else ⟨-25076342,-96225815,-37078108,4025431,111082,0,6910913,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-9420926,-62182106,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-33968332,-122901784,-41317605,5136930,111082,0,6658300,9098487,4498296,[],[]⟩)
 else (if j < 241 then ⟨0,-78147639,-27097768,3387221,111082,0,6317945,0,0,[(10,69988)],[]⟩
 else (if j < 242 then ⟨0,-49102893,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨0,-113060488,-41095441,5136930,111082,0,5650915,6298953,4498296,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-41984097,0,-69977213,5136930,111082,0,11794892,0,0,[],[]⟩
 else ⟨-38926852,0,0,638634,111082,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-41761933,-217780698,-66955514,5136930,111082,0,7374597,0,0,[],[]⟩
 else (if j < 288 then ⟨-16953808,-127263357,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-37598489,-132297461,-58021896,4644270,111082,0,7013320,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-16731643,-72663993,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-28730602,-96518994,-42031612,3563555,111082,0,5769959,0,0,[],[]⟩)
 else (if j < 294 then ⟨-16509479,-54316095,0,638634,111082,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-41317605,-134280004,-51813629,5136930,111082,0,8503539,9098487,0,[],[]⟩
 else ⟨-26944119,-80420424,-35881276,3302835,111082,0,5756591,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-24035685,-43093972,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨-41095441,-124438708,-51591465,5136930,111082,0,7045567,6298953,4498296,[],[]⟩)
 else (if j < 301 then ⟨0,-74764255,-33872210,3387221,111082,0,5248012,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-39371180,0,638634,111082,0,0,0,0,[],[]⟩
 else ⟨0,-114597411,-51369301,5136930,111082,0,6048219,3499418,4498296,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-4434546,0,-66805199,4538571,0,111082,16195050,0,0,[],[]⟩
 else ⟨-9225985,0,0,749716,0,111082,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-2362722,-109236022,-59127713,4307363,470324,111082,13940880,0,0,[],[]⟩
 else (if j < 344 then ⟨26098456,-186292515,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨1123918,-129388433,-49718957,3899304,842910,111082,9092835,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨26320620,-80763522,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨-6382855,-100834065,-61563487,4865421,382591,111082,9134925,0,0,[],[]⟩)
 else (if j < 352 then ⟨26542784,-45439082,0,749716,0,111082,0,0,0,[],[]⟩
 else (if j < 353 then ⟨2618380,-68172891,-44772115,3768037,663249,111082,8733488,0,0,[],[]⟩
 else ⟨26764948,-27665779,0,749716,0,111082,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨3087538,-61051736,-43923906,3737163,932741,111082,6378104,0,0,[(2,424389)],[]⟩
 else ⟨26987112,-16912932,0,749716,0,111082,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-56402311,-43701742,3737163,1510849,111082,5248012,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-9670313,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨-5933978,0,-77301223,4538571,0,111082,23598731,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-10414966,0,0,749716,0,111082,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-7624750,-131530702,-77148928,4777688,0,111082,17979512,0,0,[],[]⟩
 else ⟨24599024,-220943235,0,749716,0,111082,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-375514,-101314177,-60214981,3899304,842910,111082,15921633,0,0,[],[]⟩
 else (if j < 404 then ⟨24821188,-98949680,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨-8885809,-123021676,-73663612,4990861,0,111082,7612121,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨25043352,-58137052,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨3281657,-78409977,-54642095,3497698,1750314,111082,11810978,0,0,[],[]⟩)
 else (if j < 412 then ⟨25265516,-37619656,0,749716,0,111082,0,0,0,[],[]⟩
 else (if j < 413 then ⟨1588106,-71042698,-54419931,3737163,1397834,111082,9818320,0,0,[],[]⟩
 else ⟨25487680,-25220353,0,749716,0,111082,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨3799448,-57090186,-54197766,3488516,1300873,111082,7272070,0,0,[(7,690752)],[]⟩
 else ⟨25709844,-16880096,0,749716,0,111082,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-50011495,-53975602,3124539,1999320,111082,5248012,0,0,[(2,2320216)],[]⟩
 else (if j < 452 then ⟨0,-10859295,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨-15973921,-153825381,-95614472,5248012,0,0,26183491,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨20012448,-218988227,0,749716,0,0,0,0,0,[],[]⟩
 else ⟨-13329582,-130329250,-82793003,4723076,293728,111082,18291663,0,0,[],[]⟩)
 else (if j < 460 then ⟨18457300,-101043038,0,749716,0,111082,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-5988765,-99870770,-67497401,3833245,692709,111082,13451372,0,0,[],[]⟩
 else ⟨18679464,-61727975,0,749716,0,111082,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-404895,-81053806,-65138119,3163031,2084981,111082,13161505,0,0,[(2,1844466)],[]⟩
 else ⟨18901628,-41959361,0,749716,0,111082,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-2362679,-76811067,-64915955,3435525,1812487,111082,10563086,0,0,[(2,1486320)],[]⟩
 else (if j < 472 then ⟨19123792,-30009328,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨-727747,-67179252,-64693791,3258929,1989083,111082,8268233,0,0,[(2,2375351)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨19345956,-21968584,0,749716,0,111082,0,0,0,[],[]⟩
 else ⟨6408064,-45022383,-64471627,2394723,2282644,111082,5248012,0,0,[(9,1394503)],[]⟩)
 else (if j < 480 then ⟨-18536600,-10718188,0,749716,0,111082,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-43620679,-64249463,2511916,2487791,111082,6321021,0,0,[(2,4640432)],[]⟩
 else ⟨0,-11751031,0,749716,0,111082,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-38369113,-76078472,0,0,0,5248012,0,0,[],[]⟩
 else ⟨-44062162,-212544063,0,7690073,0,111082,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-28645115,-75856307,0,0,0,5248012,0,0,[],[]⟩
 else (if j < 520 then ⟨17680586,-49314845,0,0,0,111082,0,0,0,[],[]⟩
 else ⟨0,-23447368,-75634143,0,0,0,5248012,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨17902750,-32954775,0,0,0,111082,0,0,0,[],[]⟩
 else ⟨0,-18249621,-75411979,0,0,0,5248012,0,0,[],[]⟩)
 else (if j < 528 then ⟨18124914,-23049867,0,0,0,111082,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-14012539,-75189815,0,0,0,5248012,0,0,[],[]⟩
 else ⟨18347078,-16372540,0,0,0,111082,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-10768677,-74967651,0,0,0,5248012,0,0,[],[]⟩
 else ⟨18569242,-11539545,0,0,0,111082,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7524814,-74745487,0,0,0,5248012,0,0,[],[]⟩
 else (if j < 540 then ⟨8165884,-21473209,0,1328190,0,111082,0,0,0,[],[]⟩
 else ⟨0,-4280951,-74523323,0,0,0,5248012,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4947443,0,0,0,111082,0,0,0,[],[]⟩
 else ⟨-44112377,-199175022,0,7071709,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-33446783,-86130168,0,0,0,5248012,0,0,[],[]⟩
 else (if j < 580 then ⟨6324738,-43908048,0,794840,808650,0,0,0,0,[],[]⟩
 else ⟨0,-28249036,-85908004,0,0,0,5248012,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8032448,-36110597,0,609147,2290939,0,0,0,0,[],[]⟩
 else ⟨0,-24508564,-85685839,0,0,0,5248012,0,0,[],[]⟩)
 else (if j < 588 then ⟨10213236,-27485258,0,364319,2509595,0,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-21264701,-85463675,0,0,0,5248012,0,0,[],[]⟩
 else ⟨8037698,-27238523,0,664031,2547660,0,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-18020838,-85241511,0,0,0,5248012,0,0,[],[]⟩
 else ⟨11794800,-18909494,0,0,3001715,111082,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-14776975,-85019347,0,0,0,5248012,0,0,[],[]⟩
 else (if j < 600 then ⟨-1518966,-16964394,0,0,3441120,111082,0,0,0,[],[]⟩
 else ⟨0,-11533113,-84797183,0,0,0,5248012,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-12421769,0,0,2213631,111082,0,0,0,[],[]⟩
 else ⟨5909015,-37804123,0,0,3103667,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-35004588,-96181864,0,0,0,5248012,0,0,[],[]⟩
 else (if j < 644 then ⟨3006399,-41289373,0,372606,3383725,0,0,0,0,[],[]⟩
 else ⟨0,-31760725,-95959700,0,0,0,5248012,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨-2086941,-41085817,0,976942,2693372,0,0,0,0,[],[]⟩
 else ⟨0,-28516862,-95737536,0,0,0,5248012,0,0,[],[]⟩)
 else (if j < 652 then ⟨6575507,-28214711,0,0,3531427,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-25273000,-95515372,0,0,0,5248012,0,0,[],[]⟩
 else ⟨-13420540,-39448543,0,1223584,3218794,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-22029137,-95293207,0,0,0,5248012,0,0,[],[]⟩
 else ⟨-35203900,-29324375,0,503772,3887535,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-18785274,-95071043,0,0,0,5248012,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-21750342,0,0,3140754,111082,0,0,0,[],[]⟩
 else ⟨-3624114,-45760649,0,372606,3756331,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-9455766,-55270608,0,1108521,3839582,0,0,0,0,[],[]⟩
 else ⟨-6398081,-51366976,0,418634,5181368,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-26967730,-40157442,0,305348,4820680,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-40694864,-39499646,0,155147,5125939,0,0,0,0,[],[]⟩
 else ⟨0,-45263675,0,0,5973771,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-15725263,-67649567,0,768462,4920648,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-24092511,-82519317,0,1743027,5052797,0,0,0,0,[],[]⟩
 else ⟨-25392408,-76660388,0,1069098,6205046,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-34651000,-97443926,0,3076438,5108719,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-55626667,-55094163,0,846934,4950241,0,0,0,0,[],[]⟩
 else ⟨0,-49175157,0,54611,5448835,0,0,0,0,[],[]⟩))))))))

def full33Book : Book := ⟨33,false,false,-29419831,-209297089,0,0,0,0,111082,749716,⟨94,18,9,0,0,0,0,0⟩,full33Rates⟩

private def full33Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full33Test0 : full33Keys0.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full33Test2 : full33Keys2.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full33Test4 : full33Keys4.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full33Test6 : full33Keys6.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full33Test8 : full33Keys8.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full33Test10 : full33Keys10.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full33Test12 : full33Keys12.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full33Test14 : full33Keys14.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full33Test16 : full33Keys16.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full33Test18 : full33Keys18.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full33Test20 : full33Keys20.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full33Test22 : full33Keys22.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full33Test24 : full33Keys24.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full33Test26 : full33Keys26.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full33Test28 : full33Keys28.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full33Test30 : full33Keys30.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full33Test32 : full33Keys32.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full33Test34 : full33Keys34.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full33Test36 : full33Keys36.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full33Test38 : full33Keys38.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full33Test40 : full33Keys40.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full33Test42 : full33Keys42.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full33Test44 : full33Keys44.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full33Test46 : full33Keys46.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full33Test48 : full33Keys48.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full33Test50 : full33Keys50.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full33Test52 : full33Keys52.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full33Test54 : full33Keys54.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full33Test56 : full33Keys56.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full33Test58 : full33Keys58.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full33Test60 : full33Keys60.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full33Test62 : full33Keys62.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full33Test64 : full33Keys64.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full33Test66 : full33Keys66.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full33Test68 : full33Keys68.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full33Test70 : full33Keys70.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full33Test72 : full33Keys72.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full33Test74 : full33Keys74.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full33Test76 : full33Keys76.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full33Test78 : full33Keys78.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full33Test80 : full33Keys80.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full33Test82 : full33Keys82.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full33Test84 : full33Keys84.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full33Test86 : full33Keys86.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full33Test88 : full33Keys88.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full33Test90 : full33Keys90.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full33Test92 : full33Keys92.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full33Test94 : full33Keys94.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full33Test96 : full33Keys96.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full33Test98 : full33Keys98.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full33Test100 : full33Keys100.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full33Test102 : full33Keys102.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full33Test104 : full33Keys104.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full33Test106 : full33Keys106.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full33Test108 : full33Keys108.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full33Test110 : full33Keys110.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full33Test112 : full33Keys112.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full33Test114 : full33Keys114.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full33Test116 : full33Keys116.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full33Test118 : full33Keys118.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full33Test120 : full33Keys120.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full33Test122 : full33Keys122.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full33Test124 : full33Keys124.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full33Test126 : full33Keys126.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full33Test128 : full33Keys128.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full33Test130 : full33Keys130.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full33Test132 : full33Keys132.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full33Test134 : full33Keys134.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full33Test136 : full33Keys136.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full33Test138 : full33Keys138.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full33Test140 : full33Keys140.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full33Test142 : full33Keys142.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full33Test144 : full33Keys144.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full33Test146 : full33Keys146.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full33Test148 : full33Keys148.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full33Test150 : full33Keys150.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full33Test152 : full33Keys152.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full33Test154 : full33Keys154.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full33Test156 : full33Keys156.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full33Test158 : full33Keys158.all (reducedTest full33Book) = true := by decide +kernel
private def full33Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full33Test160 : full33Keys160.all (reducedTest full33Book) = true := by decide +kernel

theorem full33Checked : Restricted full33Book := by
  apply restrictedOfTest
  rw [show groups = full33Keys0 ++ full33Keys2 ++ full33Keys4 ++ full33Keys6 ++ full33Keys8 ++ full33Keys10 ++ full33Keys12 ++ full33Keys14 ++ full33Keys16 ++ full33Keys18 ++ full33Keys20 ++ full33Keys22 ++ full33Keys24 ++ full33Keys26 ++ full33Keys28 ++ full33Keys30 ++ full33Keys32 ++ full33Keys34 ++ full33Keys36 ++ full33Keys38 ++ full33Keys40 ++ full33Keys42 ++ full33Keys44 ++ full33Keys46 ++ full33Keys48 ++ full33Keys50 ++ full33Keys52 ++ full33Keys54 ++ full33Keys56 ++ full33Keys58 ++ full33Keys60 ++ full33Keys62 ++ full33Keys64 ++ full33Keys66 ++ full33Keys68 ++ full33Keys70 ++ full33Keys72 ++ full33Keys74 ++ full33Keys76 ++ full33Keys78 ++ full33Keys80 ++ full33Keys82 ++ full33Keys84 ++ full33Keys86 ++ full33Keys88 ++ full33Keys90 ++ full33Keys92 ++ full33Keys94 ++ full33Keys96 ++ full33Keys98 ++ full33Keys100 ++ full33Keys102 ++ full33Keys104 ++ full33Keys106 ++ full33Keys108 ++ full33Keys110 ++ full33Keys112 ++ full33Keys114 ++ full33Keys116 ++ full33Keys118 ++ full33Keys120 ++ full33Keys122 ++ full33Keys124 ++ full33Keys126 ++ full33Keys128 ++ full33Keys130 ++ full33Keys132 ++ full33Keys134 ++ full33Keys136 ++ full33Keys138 ++ full33Keys140 ++ full33Keys142 ++ full33Keys144 ++ full33Keys146 ++ full33Keys148 ++ full33Keys150 ++ full33Keys152 ++ full33Keys154 ++ full33Keys156 ++ full33Keys158 ++ full33Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full33Test0, full33Test2, full33Test4, full33Test6, full33Test8, full33Test10, full33Test12, full33Test14, full33Test16, full33Test18, full33Test20, full33Test22, full33Test24, full33Test26, full33Test28, full33Test30, full33Test32, full33Test34, full33Test36, full33Test38, full33Test40, full33Test42, full33Test44, full33Test46, full33Test48, full33Test50, full33Test52, full33Test54, full33Test56, full33Test58, full33Test60, full33Test62, full33Test64, full33Test66, full33Test68, full33Test70, full33Test72, full33Test74, full33Test76, full33Test78, full33Test80, full33Test82, full33Test84, full33Test86, full33Test88, full33Test90, full33Test92, full33Test94, full33Test96, full33Test98, full33Test100, full33Test102, full33Test104, full33Test106, full33Test108, full33Test110, full33Test112, full33Test114, full33Test116, full33Test118, full33Test120, full33Test122, full33Test124, full33Test126, full33Test128, full33Test130, full33Test132, full33Test134, full33Test136, full33Test138, full33Test140, full33Test142, full33Test144, full33Test146, full33Test148, full33Test150, full33Test152, full33Test154, full33Test156, full33Test158, full33Test160]

end Erdos151.Order67.Master
