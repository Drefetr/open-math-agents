import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 18 ≤ E ≤ 20. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_q8Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,12482540908,0,12482540908,0,0,[(9,9682330686)],[]⟩
 else ⟨0,0,0,0,57481503827,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,12482540908,0,12482540908,0,0,[(10,9639433821)],[]⟩
 else (if j < 57 then ⟨0,0,-24965081816,0,12482540908,0,13639211162,0,0,[(8,8482763566)],[]⟩
 else ⟨-5296703072878,0,0,0,12482540908,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-24965081816,0,12482540908,0,15031818196,0,0,[(9,8568385618)],[]⟩
 else ⟨0,-880485612999,0,0,12482540908,0,22121974729,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5476393268903,0,0,12482540908,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-880485612999,0,0,12482540908,0,12746882148,0,0,[(9,9835629318)],[]⟩
 else ⟨-24965081816,0,-49930163632,0,12482540908,0,15181511745,0,0,[(7,6940462984)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2326771520242,0,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨-24965081816,0,-49930163632,0,12482540908,0,17777436797,0,0,[(8,7229575365)],[]⟩)
 else (if j < 117 then ⟨0,-922247135068,-24965081816,0,12482540908,0,13552198416,0,0,[(7,8569776313)],[]⟩
 else (if j < 118 then ⟨0,-4865233236510,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-1078873059151,-24965081816,0,12482540908,0,12482540908,7873674340,0,[(8,9639433821)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-870465751941,0,0,12482540908,0,30342691283,0,0,[],[]⟩
 else ⟨0,-2538461716267,0,0,12482540908,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-870465751941,0,0,12482540908,0,12934404154,0,0,[(8,9958558827)],[]⟩
 else (if j < 169 then ⟨-49930163632,0,-74895245448,0,12482540908,0,14795881417,0,0,[(4,7326093312)],[]⟩
 else ⟨-1336794336030,0,0,0,12482540908,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-49930163632,0,-74895245448,0,12482540908,0,20277937977,0,0,[(7,5508247897)],[]⟩
 else ⟨-24965081816,-977463129929,-49930163632,0,12482540908,0,15337046971,0,0,[(6,6784927758)],[]⟩)
 else (if j < 174 then ⟨-24965081816,-4204143040484,0,0,12482540908,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-24965081816,-977463129929,-49930163632,0,12482540908,0,16514166948,0,0,[(7,7137561226)],[]⟩
 else ⟨0,-919349258909,-24965081816,0,12482540908,0,13599267906,0,0,[(6,8522706823)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2248881700071,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-919349258909,-24965081816,0,12482540908,0,13855355559,0,0,[(7,8627086139)],[]⟩)
 else (if j < 181 then ⟨0,-861235387889,0,0,12482540908,0,29096952854,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-1580484532056,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-861235387889,0,0,12482540908,0,12482540908,0,0,[(7,9639433821)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-74895245448,0,-99860327263,0,12482540908,0,19615598327,0,0,[(4,2506376401)],[]⟩
 else ⟨-841805743924,0,0,0,12482540908,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-74895245448,0,-99860327263,0,12482540908,0,25405050778,0,0,[(8,2409858455)],[]⟩
 else (if j < 229 then ⟨-49930163632,-1015304709764,-74895245448,0,12482540908,0,16764300002,0,0,[(4,5357674727)],[]⟩
 else ⟨-875869487319,-1015304709764,0,0,12482540908,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-49930163632,-1015304709764,-74895245448,0,12482540908,0,20343624420,0,0,[(7,4383437277)],[]⟩
 else ⟨-24965081816,-974604228495,-49930163632,0,12482540908,0,15750500069,0,0,[(5,6371474659)],[]⟩)
 else (if j < 234 then ⟨-24965081816,-1934336602058,0,0,12482540908,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-24965081816,-974604228495,-49930163632,0,12482540908,0,15997443492,0,0,[(6,5251821654),(11,872709582)],[]⟩
 else ⟨0,-916451382750,-24965081816,0,12482540908,0,14333213315,0,0,[(5,7788761413)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1398097854591,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-916451382750,-24965081816,0,12482540908,0,13472335944,3700663603,0,[(6,8649638784)],[]⟩)
 else (if j < 241 then ⟨0,-858337511730,0,0,12482540908,0,25400978981,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-1117495939950,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-858337511730,0,0,12482540908,0,12482540908,6067205657,0,[(6,9639433821)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-99860327263,0,-134078771115,0,12482540908,0,22121974729,0,0,[],[]⟩
 else ⟨-544812588661,0,0,0,12482540908,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-74895245448,-1066180311351,-99860327263,0,12482540908,0,21691608475,0,0,[(5,430366253)],[]⟩
 else (if j < 288 then ⟨-491393206994,-1066180311351,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨-49930163632,-1015304709764,-74895245448,0,12482540908,0,17929139511,0,0,[(3,4192835218)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-436277971942,-1015304709764,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨-24965081816,-974604228495,-49930163632,0,12482540908,0,15899028498,0,0,[(3,6554979809)],[]⟩)
 else (if j < 294 then ⟨-24965081816,-1199067789249,0,0,12482540908,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-24965081816,-974604228495,-49930163632,0,12482540908,0,13939565906,52905786765,0,[(10,8182408823)],[]⟩
 else ⟨0,-913553506590,-24965081816,0,12482540908,0,12482540908,0,0,[(2,5681133872),(3,3958299949)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-300609701043,-913553506590,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-913553506590,-24965081816,0,12482540908,0,12482540908,63903808580,0,[(10,9639433821)],[]⟩)
 else (if j < 301 then ⟨0,-855439635571,0,0,12482540908,0,12482540908,0,0,[(2,7385366166),(3,2437509763)],[]⟩
 else (if j < 302 then ⟨0,-852502784686,0,0,12482540908,0,0,0,0,[],[]⟩
 else ⟨0,-855439635571,0,0,12482540908,0,12482540908,65057714551,0,[(10,9639433821)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨418373783110,0,-264330620118,14064973607,8057001122,12482540908,22121974729,0,0,[],[]⟩
 else ⟨143533204995,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨451036038528,-575481548449,-228006776133,13102826907,9019147822,12482540908,18944605862,0,0,[(3,3177368866)],[]⟩
 else (if j < 344 then ⟨481044303946,-3269330368413,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨497881181459,-498507369960,-190076415385,11806299013,10315675715,11763301035,12482540908,0,0,[(2,9530772422),(8,108661398)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨506009385762,-1607704944348,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨518054232834,-444546690873,-157161772532,11011342910,11110631819,12460280989,13875721220,0,0,[(4,8246253509)],[]⟩)
 else (if j < 352 then ⟨530974467578,-1015853081782,0,0,0,12482540908,0,0,0,[],[]⟩
 else (if j < 353 then ⟨545753940692,-382489371358,-124247129678,10216386806,11905587923,12482540908,22507723495,0,0,[(4,10835077974)],[]⟩
 else ⟨555939549393,-702111276258,0,0,0,12482540908,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨570719022508,-329704406063,-99282047862,10216386806,11905587923,12482540908,20198518967,0,0,[(4,11728135015)],[]⟩
 else ⟨580904631209,-503880160217,0,0,0,12482540908,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-276919440769,-74316966047,10216386806,11905587923,12482540908,12482540908,0,0,[(2,18771254590),(3,3498481801),(9,137209457)],[]⟩
 else (if j < 392 then ⟨0,-363404388918,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨604541034968,0,-329073460424,12271407353,8057001122,183553180,41756202118,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨277133223329,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨450633055831,-598133099497,-259400469338,12574356228,9547618500,11211645052,22121974729,0,0,[],[]⟩
 else ⟨727677375607,-2756022979865,0,0,0,183553180,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨482436863905,-527262810922,-201128271704,10414976464,11706998265,11863914543,26884642705,0,0,[(11,601792057)],[]⟩
 else (if j < 404 then ⟨660386953033,-1280910404964,0,0,0,5009930529,0,0,0,[],[]⟩
 else ⟨512168097508,-469711693840,-174177293310,10216386806,11905587923,11665324885,20824434740,0,0,[(3,4568715465)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨506009385762,-836669962898,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨520788858876,-426733320815,-149212211494,10216386806,11905587923,12482540908,17513501150,0,0,[(3,8020481419)],[]⟩)
 else (if j < 412 then ⟨530974467578,-593539811336,0,0,0,12482540908,0,0,0,[],[]⟩
 else (if j < 413 then ⟨549762648325,-361922232622,-116229714412,9214209898,12907764831,12482540908,18050205385,0,0,[(3,12386979826)],[]⟩
 else ⟨555939549393,-433409021006,0,0,0,12482540908,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨574727730141,-311141621144,-91264632596,9214209898,12907764831,12482540908,12885255562,0,0,[(2,19005693662)],[]⟩
 else ⟨580904631209,-318333466848,0,0,0,12482540908,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-252343594400,-58282135515,8212032989,13909941739,12482540908,12482540908,0,0,[(2,22190197297)],[]⟩
 else (if j < 452 then ⟨0,-229003761930,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨602117443965,-592058553140,-347756786283,12574356228,9547618500,183553180,32185755300,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-502266458069,-3638521390301,0,139857403463,0,5566023440,0,0,0,[],[]⟩
 else ⟨697995497975,-348304394256,-198613690481,2979257478,19142717250,549041793,28950702499,0,0,[],[]⟩)
 else (if j < 460 then ⟨707431217217,-1035434569127,0,0,0,1448938080,0,0,0,[],[]⟩
 else (if j < 461 then ⟨699286093839,-311470558721,-162036221618,2979257478,19142717250,2028697165,19256357539,0,0,[(2,3813293562)],[]⟩
 else ⟨752642457423,-596612853131,0,0,0,183553180,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨677299001590,-299645202127,-137071139802,3936837170,18185137559,4484418198,12482540908,0,0,[(2,9639433821)],[]⟩
 else ⟨506009385762,-467152472174,0,0,0,12482540908,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨636017256235,-309501635798,-119765058132,6096216935,16025757794,7545155014,12482540908,0,0,[(2,10177345824)],[]⟩
 else (if j < 472 then ⟨530974467578,-365751849069,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨625559071112,-285602209263,-99569712939,6891173038,15230801690,9157327140,17183234687,0,0,[(2,10439868780)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨555939549393,-280940850839,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨588916725554,-286878607006,-80377511324,7853319739,14268654990,12045269169,16427163737,0,0,[(2,12752359751)],[]⟩)
 else (if j < 480 then ⟨580904631209,-208657257298,0,0,0,12482540908,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-241514088378,-55412429508,7853319739,13526229813,12288964814,17892398843,0,0,[(2,11783911965)],[]⟩
 else ⟨0,-148203291689,0,0,0,12482540908,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-348404017752,-227976551753,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨62603823880,-2202269116913,0,80013558739,0,183553180,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-295619052458,-204165375907,0,0,0,22121974729,0,0,[],[]⟩
 else (if j < 520 then ⟨727677375607,-501740993288,0,0,0,183553180,0,0,0,[],[]⟩
 else ⟨0,-242834087164,-180354200062,0,0,0,22121974729,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨752642457423,-319109639848,0,0,0,183553180,0,0,0,[],[]⟩
 else ⟨0,-195534681457,-156543024217,0,0,0,22121974729,0,0,[],[]⟩)
 else (if j < 528 then ⟨506009385762,-277441977739,0,0,0,12482540908,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-156972633381,-132731848371,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨497108906766,-207627093819,0,0,0,12482540908,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-112785190056,-108920672526,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨509794923429,-158850836157,0,0,0,12482540908,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-72118044814,-85109496680,0,0,0,22121974729,0,0,[],[]⟩
 else (if j < 540 then ⟨450300458094,-110074578496,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨0,-31694750374,-61298320835,0,0,0,22121974729,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-85358481501,0,0,0,12482540908,0,0,0,[],[]⟩
 else ⟨74639946350,-2174491045985,0,78509043430,9547618500,183553180,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-287078036621,-224598149519,0,0,0,22121974729,0,0,[],[]⟩
 else (if j < 580 then ⟨691966134410,-336869959566,0,4463905150,3883338919,183553180,0,0,0,[],[]⟩
 else ⟨0,-234293071327,-200786973674,0,0,0,22121974729,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨732396299033,-197312179841,0,0,11010530215,1448938080,0,0,0,[],[]⟩
 else ⟨0,-183572148425,-176975797828,0,0,0,22121974729,0,0,[],[]⟩)
 else (if j < 588 then ⟨709369055260,-155960313408,0,0,12539584981,3848554359,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-142220281991,-153164621983,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨691110662183,-145807764640,0,1162121732,12423211613,5777303757,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-100868415557,-129353446137,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨724264896218,-81093824121,0,0,13899642048,5468984790,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-52537279649,-105542270292,0,0,0,22121974729,0,0,[],[]⟩
 else (if j < 600 then ⟨714208472722,-52746777892,0,0,12968358961,6928214178,0,0,0,[],[]⟩
 else ⟨0,-11251507744,-81731094447,0,0,0,22121974729,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-50078220147,0,0,9990025905,10221621315,0,0,0,[],[]⟩
 else ⟨776484231659,-314456836526,0,4074263311,0,0,0,0,0,[],[⟨1,2,122,13566827090⟩]⟩)
 else (if j < 641 then ⟨0,-225752055489,-221219747285,0,0,0,22121974729,0,0,[],[]⟩
 else (if j < 644 then ⟨819807430136,-180791891585,0,0,0,0,0,0,0,[],[⟨1,2,122,9612385472⟩,⟨2,1,286,3163553295⟩]⟩
 else ⟨0,-179674664228,-197408571440,0,0,0,22121974729,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨784242451675,-154957215712,0,0,0,1448938080,0,0,0,[],[⟨2,1,286,8960356942⟩]⟩
 else ⟨0,-138322797794,-173597395595,0,0,0,22121974729,0,0,[],[]⟩)
 else (if j < 652 then ⟨741133288650,-116217911784,0,0,0,4615182026,0,0,0,[],[⟨2,1,286,7377234969⟩]⟩
 else (if j < 653 then ⟨0,-96970931361,-149786219749,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨756425804436,-73956232125,0,0,0,5009930529,0,0,0,[],[⟨2,1,286,7047868652⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-39545104213,-125975043904,0,0,0,22121974729,0,0,[],[]⟩
 else ⟨706396737929,-24894907122,0,0,0,4933881014,0,0,0,[],[⟨2,1,286,6787993359⟩]⟩)
 else (if j < 661 then ⟨0,0,-102163868058,0,0,0,22121974729,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-22955379176,0,0,0,8030233541,0,0,0,[],[⟨2,1,286,5625395249⟩]⟩
 else ⟨787711973670,-212887348051,0,0,3753976681,0,0,0,0,[],[⟨1,1,162,17534758124⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨818308020508,-162801925078,0,0,0,0,0,0,0,[],[⟨1,1,162,20350240635⟩]⟩
 else ⟨819137125905,-120094853670,0,0,0,1448938080,0,0,0,[],[⟨1,1,162,18405331620⟩]⟩)
 else (if j < 717 then ⟨795509428631,-103924822627,0,0,21127679274,2038043872,0,0,0,[],[]⟩
 else (if j < 721 then ⟨824433773320,-90522562301,0,0,24451499827,1840080728,0,0,0,[],[]⟩
 else ⟨0,-57205299611,0,2653230405,0,4601972503,0,0,0,[],[⟨1,1,162,16073960714⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨762817577740,-254378007935,0,0,0,0,0,0,0,[],[⟨1,2,186,25437800794⟩]⟩
 else (if j < 769 then ⟨768083658245,-236424289963,0,0,0,0,0,0,0,[],[⟨1,2,186,27900175957⟩]⟩
 else ⟨754789484356,-165438137307,0,0,0,0,0,0,0,[],[⟨1,2,186,25059307653⟩]⟩))
 else (if j < 777 then ⟨729988274524,-181309861443,0,0,0,0,0,0,0,[],[⟨1,2,186,30904227027⟩]⟩
 else (if j < 781 then ⟨477544770613,-73652799371,0,0,0,0,0,0,0,[],[⟨1,2,186,24604604262⟩]⟩
 else ⟨0,-83508591256,0,0,0,0,0,0,0,[],[⟨1,2,186,26103735603⟩]⟩))))))))

def p33_q8 : Book := ⟨33,true,false,6324799229969,-7587558505117,792693712063,9253362036,351393846863,37686381598579,12482540908,0,⟨120,17,19,1,0,0,0,122⟩,p33_q8Rates⟩
def p33_q8Root : AcrossRates := ⟨8000000000,2715556455,97760032394,-12426699060,5802853927,112779728518,6,20⟩

theorem p33_q8_upper : weightedUpper p33_q8 = -50966979304 := by decide +kernel

theorem p33_q8_private : PrivOK p33_q8 := by
  have a : groups.all (fun p => (p33_q8.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_q8Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_q8Test0 : p33_q8Keys0.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_q8Test2 : p33_q8Keys2.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_q8Test4 : p33_q8Keys4.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_q8Test6 : p33_q8Keys6.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_q8Test8 : p33_q8Keys8.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_q8Test10 : p33_q8Keys10.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_q8Test12 : p33_q8Keys12.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_q8Test14 : p33_q8Keys14.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_q8Test16 : p33_q8Keys16.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_q8Test18 : p33_q8Keys18.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_q8Test20 : p33_q8Keys20.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_q8Test22 : p33_q8Keys22.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_q8Test24 : p33_q8Keys24.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_q8Test26 : p33_q8Keys26.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_q8Test28 : p33_q8Keys28.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_q8Test30 : p33_q8Keys30.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_q8Test32 : p33_q8Keys32.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_q8Test34 : p33_q8Keys34.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_q8Test36 : p33_q8Keys36.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_q8Test38 : p33_q8Keys38.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_q8Test40 : p33_q8Keys40.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_q8Test42 : p33_q8Keys42.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_q8Test44 : p33_q8Keys44.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_q8Test46 : p33_q8Keys46.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_q8Test48 : p33_q8Keys48.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_q8Test50 : p33_q8Keys50.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_q8Test52 : p33_q8Keys52.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_q8Test54 : p33_q8Keys54.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_q8Test56 : p33_q8Keys56.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_q8Test58 : p33_q8Keys58.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_q8Test60 : p33_q8Keys60.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_q8Test62 : p33_q8Keys62.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_q8Test64 : p33_q8Keys64.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_q8Test66 : p33_q8Keys66.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_q8Test68 : p33_q8Keys68.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_q8Test70 : p33_q8Keys70.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_q8Test72 : p33_q8Keys72.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_q8Test74 : p33_q8Keys74.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_q8Test76 : p33_q8Keys76.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_q8Test78 : p33_q8Keys78.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_q8Test80 : p33_q8Keys80.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_q8Test82 : p33_q8Keys82.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_q8Test84 : p33_q8Keys84.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_q8Test86 : p33_q8Keys86.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_q8Test88 : p33_q8Keys88.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_q8Test90 : p33_q8Keys90.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_q8Test92 : p33_q8Keys92.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_q8Test94 : p33_q8Keys94.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_q8Test96 : p33_q8Keys96.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_q8Test98 : p33_q8Keys98.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_q8Test100 : p33_q8Keys100.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_q8Test102 : p33_q8Keys102.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_q8Test104 : p33_q8Keys104.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_q8Test106 : p33_q8Keys106.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_q8Test108 : p33_q8Keys108.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_q8Test110 : p33_q8Keys110.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_q8Test112 : p33_q8Keys112.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_q8Test114 : p33_q8Keys114.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_q8Test116 : p33_q8Keys116.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_q8Test118 : p33_q8Keys118.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_q8Test120 : p33_q8Keys120.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_q8Test122 : p33_q8Keys122.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_q8Test124 : p33_q8Keys124.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_q8Test126 : p33_q8Keys126.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_q8Test128 : p33_q8Keys128.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_q8Test130 : p33_q8Keys130.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_q8Test132 : p33_q8Keys132.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_q8Test134 : p33_q8Keys134.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_q8Test136 : p33_q8Keys136.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_q8Test138 : p33_q8Keys138.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_q8Test140 : p33_q8Keys140.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_q8Test142 : p33_q8Keys142.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_q8Test144 : p33_q8Keys144.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_q8Test146 : p33_q8Keys146.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_q8Test148 : p33_q8Keys148.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_q8Test150 : p33_q8Keys150.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_q8Test152 : p33_q8Keys152.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_q8Test154 : p33_q8Keys154.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_q8Test156 : p33_q8Keys156.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_q8Test158 : p33_q8Keys158.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel
private def p33_q8Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_q8Test160 : p33_q8Keys160.all (acrossTest p33_q8 p33_q8Root) = true := by decide +kernel

theorem p33_q8_checked : AcrossChecked p33_q8 p33_q8Root := by
  apply across_of_test
  rw [show groups = p33_q8Keys0 ++ p33_q8Keys2 ++ p33_q8Keys4 ++ p33_q8Keys6 ++ p33_q8Keys8 ++ p33_q8Keys10 ++ p33_q8Keys12 ++ p33_q8Keys14 ++ p33_q8Keys16 ++ p33_q8Keys18 ++ p33_q8Keys20 ++ p33_q8Keys22 ++ p33_q8Keys24 ++ p33_q8Keys26 ++ p33_q8Keys28 ++ p33_q8Keys30 ++ p33_q8Keys32 ++ p33_q8Keys34 ++ p33_q8Keys36 ++ p33_q8Keys38 ++ p33_q8Keys40 ++ p33_q8Keys42 ++ p33_q8Keys44 ++ p33_q8Keys46 ++ p33_q8Keys48 ++ p33_q8Keys50 ++ p33_q8Keys52 ++ p33_q8Keys54 ++ p33_q8Keys56 ++ p33_q8Keys58 ++ p33_q8Keys60 ++ p33_q8Keys62 ++ p33_q8Keys64 ++ p33_q8Keys66 ++ p33_q8Keys68 ++ p33_q8Keys70 ++ p33_q8Keys72 ++ p33_q8Keys74 ++ p33_q8Keys76 ++ p33_q8Keys78 ++ p33_q8Keys80 ++ p33_q8Keys82 ++ p33_q8Keys84 ++ p33_q8Keys86 ++ p33_q8Keys88 ++ p33_q8Keys90 ++ p33_q8Keys92 ++ p33_q8Keys94 ++ p33_q8Keys96 ++ p33_q8Keys98 ++ p33_q8Keys100 ++ p33_q8Keys102 ++ p33_q8Keys104 ++ p33_q8Keys106 ++ p33_q8Keys108 ++ p33_q8Keys110 ++ p33_q8Keys112 ++ p33_q8Keys114 ++ p33_q8Keys116 ++ p33_q8Keys118 ++ p33_q8Keys120 ++ p33_q8Keys122 ++ p33_q8Keys124 ++ p33_q8Keys126 ++ p33_q8Keys128 ++ p33_q8Keys130 ++ p33_q8Keys132 ++ p33_q8Keys134 ++ p33_q8Keys136 ++ p33_q8Keys138 ++ p33_q8Keys140 ++ p33_q8Keys142 ++ p33_q8Keys144 ++ p33_q8Keys146 ++ p33_q8Keys148 ++ p33_q8Keys150 ++ p33_q8Keys152 ++ p33_q8Keys154 ++ p33_q8Keys156 ++ p33_q8Keys158 ++ p33_q8Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_q8Test0, p33_q8Test2, p33_q8Test4, p33_q8Test6, p33_q8Test8, p33_q8Test10, p33_q8Test12, p33_q8Test14, p33_q8Test16, p33_q8Test18, p33_q8Test20, p33_q8Test22, p33_q8Test24, p33_q8Test26, p33_q8Test28, p33_q8Test30, p33_q8Test32, p33_q8Test34, p33_q8Test36, p33_q8Test38, p33_q8Test40, p33_q8Test42, p33_q8Test44, p33_q8Test46, p33_q8Test48, p33_q8Test50, p33_q8Test52, p33_q8Test54, p33_q8Test56, p33_q8Test58, p33_q8Test60, p33_q8Test62, p33_q8Test64, p33_q8Test66, p33_q8Test68, p33_q8Test70, p33_q8Test72, p33_q8Test74, p33_q8Test76, p33_q8Test78, p33_q8Test80, p33_q8Test82, p33_q8Test84, p33_q8Test86, p33_q8Test88, p33_q8Test90, p33_q8Test92, p33_q8Test94, p33_q8Test96, p33_q8Test98, p33_q8Test100, p33_q8Test102, p33_q8Test104, p33_q8Test106, p33_q8Test108, p33_q8Test110, p33_q8Test112, p33_q8Test114, p33_q8Test116, p33_q8Test118, p33_q8Test120, p33_q8Test122, p33_q8Test124, p33_q8Test126, p33_q8Test128, p33_q8Test130, p33_q8Test132, p33_q8Test134, p33_q8Test136, p33_q8Test138, p33_q8Test140, p33_q8Test142, p33_q8Test144, p33_q8Test146, p33_q8Test148, p33_q8Test150, p33_q8Test152, p33_q8Test154, p33_q8Test156, p33_q8Test158, p33_q8Test160]

end Erdos151.Order67.Master
