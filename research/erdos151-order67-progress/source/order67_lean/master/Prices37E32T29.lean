import order67_lean.master.SevenFront37

/-! Integer prices for H = 37 at 32 ≤ E ≤ 48. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e32T29Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,109629724900,0,279773364393,0,0,[],[]⟩
 else ⟨0,0,0,0,109629724900,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,109629724900,0,109629724900,496501785917,0,[(10,170143639492)],[]⟩
 else (if j < 57 then ⟨0,0,-219259449800,0,109629724900,0,233370553622,0,0,[(11,46402810771)],[]⟩
 else ⟨0,0,0,0,109629724900,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-219259449800,0,109629724900,0,195737844161,0,0,[(9,96071925558)],[]⟩
 else ⟨0,-16232543230473,0,0,109629724900,0,279773364393,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-15857975816170,0,0,109629724900,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-16232543230473,0,0,109629724900,0,109629724900,326358146424,0,[(9,170143639492)],[]⟩
 else ⟨-219259449800,0,-438518899601,0,109629724900,0,255467130179,0,0,[(7,24306234213)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-219259449800,0,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨-219259449800,0,-438518899601,0,109629724900,0,281564230221,0,0,[(11,47669095549)],[]⟩)
 else (if j < 117 then ⟨0,-17388092284065,-219259449800,0,109629724900,0,228730272545,0,0,[(10,51043091848)],[]⟩
 else (if j < 118 then ⟨0,-17388092284065,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,183012824950,0,0,[(8,108080916253)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-16013283780673,0,0,109629724900,0,279773364393,0,0,[],[]⟩
 else ⟨0,-15857975816170,0,0,109629724900,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-16013283780673,0,0,109629724900,0,109629724900,156214506932,0,[(8,170143639492)],[]⟩
 else (if j < 169 then ⟨-438518899601,0,-827921988893,0,109629724900,0,886800637274,0,0,[],[]⟩
 else ⟨-438518899601,0,0,0,109629724900,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-438518899601,0,-657778349401,0,109629724900,0,395060406832,0,0,[(9,20452530228)],[]⟩
 else ⟨-219259449800,-18918208751960,-438518899601,0,109629724900,0,730542648171,0,0,[(6,28357273249)],[]⟩)
 else (if j < 174 then ⟨-219259449800,-18918208751960,0,0,109629724900,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-219259449800,-18918208751960,-438518899601,0,109629724900,0,255666056696,0,0,[(11,47669095549)],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,597851225954,0,0,[(10,51043091848)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-17388092284065,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,160633607163,0,0,[(7,108916747423),(10,10223009806)],[]⟩)
 else (if j < 181 then ⟨0,-15857975816170,0,0,109629724900,0,505740734575,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-15857975816170,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-15857975816170,0,0,109629724900,0,109629724900,0,0,[(7,170143639492)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-657778349401,0,-1387468717679,0,109629724900,0,279773364393,0,0,[],[]⟩
 else ⟨-657778349401,0,0,0,109629724900,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-657778349401,0,-877037799201,0,109629724900,0,601256392650,156214506932,0,[],[]⟩
 else (if j < 229 then ⟨-438518899601,-19833348252646,-827921988893,0,109629724900,0,774610240759,0,0,[],[]⟩
 else ⟨-438518899601,-19833348252646,0,0,109629724900,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-438518899601,-19833348252646,-657778349401,0,109629724900,0,404362607374,0,0,[(9,20452530228)],[]⟩
 else ⟨-219259449800,-18918208751960,-438518899601,0,109629724900,0,593243181002,0,0,[(6,28357273249)],[]⟩)
 else (if j < 234 then ⟨-219259449800,-18918208751960,0,0,109629724900,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-219259449800,-18918208751960,-438518899601,0,109629724900,0,236458494709,0,0,[(7,74908578720)],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,449819561418,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-17388092284065,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,143024632121,0,0,[(6,127917744994),(11,8830987278)],[]⟩)
 else (if j < 241 then ⟨0,-15857975816170,0,0,109629724900,0,364259290447,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-15857975816170,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-15857975816170,0,0,109629724900,0,109629724900,0,0,[(6,170143639492)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-877037799201,0,-1947015446464,0,109629724900,0,1037158313581,0,0,[],[]⟩
 else ⟨-877037799201,0,0,0,109629724900,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-657778349401,-21250156538397,-1387468717679,0,109629724900,0,756535130930,0,0,[],[]⟩
 else (if j < 288 then ⟨-657778349401,-21250156538397,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨-438518899601,-19833348252646,-827921988893,0,109629724900,0,547532468042,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-438518899601,-19833348252646,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨-219259449800,-18918208751960,-438518899601,0,109629724900,0,305834735824,0,0,[(3,56714546497)],[]⟩)
 else (if j < 294 then ⟨-219259449800,-18918208751960,0,0,109629724900,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-219259449800,-18918208751960,-438518899601,0,109629724900,0,188387004144,389503551452,0,[(10,91386360249)],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,156078815161,0,0,[(4,127607729619)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-17388092284065,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-17388092284065,-219259449800,0,109629724900,0,109629724900,836789064901,0,[(10,170143639492)],[]⟩)
 else (if j < 301 then ⟨0,-15857975816170,0,0,109629724900,0,109629724900,0,0,[(5,170143639492)],[]⟩
 else (if j < 302 then ⟨0,-15857975816170,0,0,109629724900,0,0,0,0,[],[]⟩
 else ⟨0,-15857975816170,0,0,109629724900,0,113426009288,458538942042,0,[(10,166347355105)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨8153358207877,0,-4771190360477,196040044911,0,0,1015669441249,0,0,[],[]⟩
 else ⟨1865335920840,0,0,31975742649,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨6611780179385,-16238895208920,-3687616329945,196885279898,24758040482,109629724900,706531731410,0,0,[],[]⟩
 else (if j < 344 then ⟨2077337058602,-5001066314954,0,31975742649,0,0,0,0,0,[],[]⟩
 else ⟨6824277749294,-14917351043334,-3266542245902,197730514884,24758040482,109629724900,374149855792,0,0,[(3,41649628320)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨14944391525577,-30119171835619,0,31975742649,0,0,0,0,0,[],[]⟩
 else ⟨7854826168765,-11625185081771,-2033171584014,96319393675,183453970717,109629724900,303292206696,0,0,[(10,75631103073)],[]⟩)
 else (if j < 352 then ⟨14652039092991,-17918890533665,0,31975742649,0,31975742649,0,0,0,[],[]⟩
 else (if j < 353 then ⟨8844640767967,-8989697202115,-850718197462,0,279773364393,109629724900,227816878004,0,0,[(4,322309274266)],[]⟩
 else ⟨13318218897770,-12513733548563,0,31975742649,0,109629724900,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨9063900217767,-8087958408612,-631458747661,0,279773364393,109629724900,146668565504,0,0,[(4,301091353161)],[]⟩
 else ⟨13537478347570,-7556178038573,0,31975742649,0,109629724900,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7182838675164,-412199297861,0,278082894420,109629724900,109629724900,0,0,[(4,261191215911)],[]⟩
 else (if j < 392 then ⟨0,-4673655124150,0,31975742649,0,109629724900,0,0,0,[],[]⟩
 else ⟨7264232202228,0,-6670470200960,279773364393,0,0,1808749697189,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨4455484892636,0,0,31975742649,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨7483491652028,-19737049000156,-6110923472175,279773364393,0,0,922371723196,0,0,[],[]⟩
 else ⟨5225317296629,-6509906078314,0,31975742649,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨7664049791860,-15249934763642,-3259876967907,153604202702,68884352664,65503412718,478882161817,0,0,[],[]⟩
 else (if j < 404 then ⟨5711460919843,-5050851722370,0,31975742649,0,0,0,0,0,[],[]⟩
 else ⟨7878465216500,-11931078217921,-1948807911895,65957081483,213816282909,109629724900,452924248438,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨14432779643191,-16342463733593,0,31975742649,0,31975742649,0,0,0,[],[]⟩
 else ⟨8625381318167,-9697307240068,-1069977647262,0,279773364393,109629724900,312733280823,0,0,[(3,316316606026)],[]⟩)
 else (if j < 412 then ⟨13098959447970,-11393520143156,0,31975742649,0,109629724900,0,0,0,[],[]⟩
 else (if j < 413 then ⟨8837878888077,-8810782676318,-859170547325,845234986,278928129406,109629724900,173270158474,0,0,[(3,327906387210)],[]⟩
 else ⟨13318218897770,-7748990403566,0,31975742649,0,109629724900,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨9063900217767,-7893829653062,-631458747661,0,279773364393,109629724900,126054437766,0,0,[(3,270198284283)],[]⟩
 else ⟨13537478347570,-4788484669408,0,31975742649,0,109629724900,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-7037673530497,-412199297861,0,279773364393,109629724900,109629724900,0,0,[(3,213053671346)],[]⟩
 else (if j < 452 then ⟨0,-2793135509782,0,31975742649,0,109629724900,0,0,0,[],[]⟩
 else ⟨7264232202228,-21245888763516,-6670470200960,279773364393,0,0,1647551679510,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨7473874609506,-8018745841674,0,31975742649,0,0,0,0,0,[],[]⟩
 else ⟨8492844945552,-16758774527002,-4081437347566,153604202702,67193882691,0,557509163641,0,0,[],[]⟩)
 else (if j < 460 then ⟨14505872625976,-24831627938985,0,31975742649,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨9940938016969,-11903990504230,-1678640186355,0,279773364393,0,578635778236,0,0,[],[]⟩
 else ⟨14725132075776,-14406692349327,0,31975742649,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8406121868366,-10529807832705,-1289237097063,0,279773364393,109629724900,408029769548,0,0,[(2,304331269547)],[]⟩
 else ⟨14432779643191,-9414352256089,0,31975742649,0,31975742649,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨8625381318167,-9503178484518,-1069977647262,0,279773364393,109629724900,213559923791,0,0,[(2,378155515364)],[]⟩
 else (if j < 472 then ⟨13098959447970,-6956819679240,0,31975742649,0,109629724900,0,0,0,[],[]⟩
 else ⟨8844640767967,-8601439691015,-850718197462,0,279773364393,109629724900,109629724900,0,0,[(2,293283830945)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨13318218897770,-4941428882403,0,31975742649,0,109629724900,0,0,0,[],[]⟩
 else ⟨9152544265888,-7688620391497,-631458747661,0,279773364393,104089471893,109629724900,0,0,[(2,163346639238),(10,6797000255)],[]⟩)
 else (if j < 480 then ⟨14304896171149,-1861424481288,0,0,31975742649,77653982251,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6987377755017,-412199297861,0,279773364393,109629724900,171724412534,0,0,[(2,102885115109),(8,5163836750)],[]⟩
 else ⟨0,-935085401919,0,0,31975742649,109629724900,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-14581113425512,-2974875610380,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨10298343184391,-7301113425512,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-13122059069568,-2418709821540,0,0,0,279773364393,0,0,[],[]⟩
 else (if j < 520 then ⟨14761678567169,-12863430836762,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-11663004713625,-1862544032700,0,0,0,279773364393,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨14980938016969,-8117826934776,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10305507844094,-1306378243860,0,0,0,279773364393,0,0,[],[]⟩)
 else (if j < 528 then ⟨15200197466769,-5190760813665,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-9244386549126,-1069977647262,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨13866377271548,-3794195440999,0,0,0,77653982251,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8298397046844,-850718197462,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨13382170383068,-2710724828166,0,0,0,109629724900,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7459744202476,-631458747661,0,0,0,279773364393,0,0,[],[]⟩
 else (if j < 540 then ⟨9923573219018,-727402712079,0,0,0,109629724900,0,0,0,[],[]⟩
 else ⟨0,-6621091358108,-412199297861,0,0,0,279773364393,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-152685264135,0,0,0,109629724900,0,0,0,[],[]⟩
 else ⟨12944924562642,-7350898832928,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-13171844476985,-2418709821540,0,0,0,279773364393,0,0,[],[]⟩
 else (if j < 580 then ⟨12950752726229,-11324621999802,0,226365730117,0,0,0,0,0,[],[]⟩
 else ⟨0,-11712790121041,-1862544032700,0,0,0,279773364393,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨14458595171768,-4955132966242,0,21764285217,0,21764285217,0,0,0,[],[]⟩
 else ⟨0,-10253735765098,-1306378243860,0,0,0,279773364393,0,0,[],[]⟩)
 else (if j < 588 then ⟨12943651483468,-3236478681706,0,0,106340141374,109629724900,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-9157129258529,-1069977647262,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨13152870989090,-2328452910247,0,5019972089,45537471522,109629724900,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8111147941159,-850718197462,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨13377150410979,-1527927811163,0,2509986044,51180573824,109629724900,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7272495096791,-631458747661,0,0,0,279773364393,0,0,[],[]⟩
 else (if j < 600 then ⟨13601429832869,-727402712079,0,0,254071631139,109629724900,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-412199297861,0,0,0,279773364393,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-27942638206,0,0,268042950242,109629724900,0,0,0,[],[]⟩
 else ⟨14996474779733,-10403350063293,0,219111250709,0,0,0,0,0,[],[⟨1,2,122,331281036373⟩]⟩)
 else (if j < 641 then ⟨0,-11762575528457,-1862544032700,0,0,0,279773364393,0,0,[],[]⟩
 else (if j < 644 then ⟨16475686959750,-3715550350100,0,0,0,0,0,0,0,[],[⟨1,2,122,249124823797⟩]⟩
 else ⟨0,-10303521172514,-1306378243860,0,0,0,279773364393,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨16479111248531,-2194053282448,0,0,0,0,0,0,0,[],[⟨1,2,122,213152296960⟩]⟩
 else ⟨0,-9069871967932,-1069977647262,0,0,0,279773364393,0,0,[],[]⟩)
 else (if j < 652 then ⟨14828711720931,-1428258342889,0,0,0,77653982251,0,0,0,[],[⟨1,2,122,160389074897⟩]⟩
 else (if j < 653 then ⟨0,-8008750672963,-850718197462,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨15861521412233,-525278829907,0,0,0,42282232621,0,0,0,[],[⟨1,2,122,178074949712⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7085245991106,-720442985943,0,0,0,279773364393,0,0,[],[]⟩
 else ⟨14302433492392,-686921829556,0,0,0,97064377775,0,0,0,[],[⟨2,1,286,141522007591⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-670926904980,0,0,0,279773364393,0,0,[],[]⟩
 else (if j < 701 then ⟨0,102937178578,0,0,0,93624552843,0,0,0,[],[⟨2,1,286,130280747737⟩]⟩
 else ⟨16312361162351,-4467442903372,0,0,0,0,0,0,0,[],[⟨1,2,156,412405955351⟩,⟨1,1,162,19796492251⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨16430151401188,-3660558002743,0,0,0,0,0,0,0,[],[⟨1,2,156,157407216866⟩,⟨1,1,162,300162533477⟩]⟩
 else ⟨16334596417255,-2745418502057,0,0,0,0,0,0,0,[],[⟨1,1,162,457569750343⟩]⟩)
 else (if j < 717 then ⟨16299817244155,-2115789009219,0,0,0,0,0,0,0,[],[⟨1,1,162,485442212218⟩]⟩
 else (if j < 721 then ⟨14360366912057,-1486159516380,0,0,472250296319,41064377775,0,0,0,[],[]⟩
 else ⟨0,-1008006498168,0,0,486932002186,43628645299,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-4582146343290,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨15507685950374,-5103316598896,0,0,0,0,0,0,0,[],[⟨1,2,186,611313992145⟩]⟩
 else ⟨15546532522218,-4539599833620,0,0,0,0,0,0,0,[],[⟨1,2,186,641382805138⟩]⟩))
 else (if j < 777 then ⟨15363663945594,-4345408315790,0,0,0,0,0,0,0,[],[⟨1,2,186,708404142875⟩]⟩
 else (if j < 781 then ⟨12128681236353,-4251264683096,0,24892703708,0,0,0,0,0,[],[⟨1,2,186,796721060663⟩]⟩
 else ⟨0,-3310550325424,0,24892703708,0,0,0,0,0,[],[⟨1,2,186,729527177972⟩]⟩))))))))

def p37_e32T29 : Book := ⟨37,true,false,96064799610808,-144855365683248,12829761084332,354216411545,8933828157005,785958809379454,109629724900,31975742649,⟨92,14,15,1,0,0,0,26⟩,p37_e32T29Rates⟩
def p37_e32T29Root : AcrossRates := ⟨0,0,-80000000000,2626396546986,-1419640202630,1419640202630,1,48⟩
def p37_e32T29Exterior : FrontRates := ⟨20000000000,1419640202630,0,0⟩

theorem p37_e32T29_upper : weightedUpper p37_e32T29 = -6318624452653 := by decide +kernel

theorem p37_e32T29_private : PrivOK p37_e32T29 := by
  have a : groups.all (fun p => (p37_e32T29.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e32T29Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e32T29Test0 : p37_e32T29Keys0.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e32T29Test2 : p37_e32T29Keys2.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e32T29Test4 : p37_e32T29Keys4.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e32T29Test6 : p37_e32T29Keys6.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e32T29Test8 : p37_e32T29Keys8.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e32T29Test10 : p37_e32T29Keys10.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e32T29Test12 : p37_e32T29Keys12.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e32T29Test14 : p37_e32T29Keys14.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e32T29Test16 : p37_e32T29Keys16.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e32T29Test18 : p37_e32T29Keys18.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e32T29Test20 : p37_e32T29Keys20.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e32T29Test22 : p37_e32T29Keys22.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e32T29Test24 : p37_e32T29Keys24.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e32T29Test26 : p37_e32T29Keys26.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e32T29Test28 : p37_e32T29Keys28.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e32T29Test30 : p37_e32T29Keys30.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e32T29Test32 : p37_e32T29Keys32.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e32T29Test34 : p37_e32T29Keys34.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e32T29Test36 : p37_e32T29Keys36.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e32T29Test38 : p37_e32T29Keys38.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e32T29Test40 : p37_e32T29Keys40.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e32T29Test42 : p37_e32T29Keys42.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e32T29Test44 : p37_e32T29Keys44.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e32T29Test46 : p37_e32T29Keys46.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e32T29Test48 : p37_e32T29Keys48.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e32T29Test50 : p37_e32T29Keys50.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e32T29Test52 : p37_e32T29Keys52.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e32T29Test54 : p37_e32T29Keys54.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e32T29Test56 : p37_e32T29Keys56.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e32T29Test58 : p37_e32T29Keys58.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e32T29Test60 : p37_e32T29Keys60.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e32T29Test62 : p37_e32T29Keys62.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e32T29Test64 : p37_e32T29Keys64.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e32T29Test66 : p37_e32T29Keys66.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e32T29Test68 : p37_e32T29Keys68.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e32T29Test70 : p37_e32T29Keys70.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e32T29Test72 : p37_e32T29Keys72.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e32T29Test74 : p37_e32T29Keys74.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e32T29Test76 : p37_e32T29Keys76.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e32T29Test78 : p37_e32T29Keys78.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e32T29Test80 : p37_e32T29Keys80.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e32T29Test82 : p37_e32T29Keys82.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e32T29Test84 : p37_e32T29Keys84.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e32T29Test86 : p37_e32T29Keys86.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e32T29Test88 : p37_e32T29Keys88.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e32T29Test90 : p37_e32T29Keys90.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e32T29Test92 : p37_e32T29Keys92.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e32T29Test94 : p37_e32T29Keys94.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e32T29Test96 : p37_e32T29Keys96.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e32T29Test98 : p37_e32T29Keys98.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e32T29Test100 : p37_e32T29Keys100.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e32T29Test102 : p37_e32T29Keys102.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e32T29Test104 : p37_e32T29Keys104.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e32T29Test106 : p37_e32T29Keys106.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e32T29Test108 : p37_e32T29Keys108.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e32T29Test110 : p37_e32T29Keys110.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e32T29Test112 : p37_e32T29Keys112.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e32T29Test114 : p37_e32T29Keys114.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e32T29Test116 : p37_e32T29Keys116.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e32T29Test118 : p37_e32T29Keys118.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e32T29Test120 : p37_e32T29Keys120.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e32T29Test122 : p37_e32T29Keys122.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e32T29Test124 : p37_e32T29Keys124.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e32T29Test126 : p37_e32T29Keys126.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e32T29Test128 : p37_e32T29Keys128.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e32T29Test130 : p37_e32T29Keys130.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e32T29Test132 : p37_e32T29Keys132.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e32T29Test134 : p37_e32T29Keys134.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e32T29Test136 : p37_e32T29Keys136.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e32T29Test138 : p37_e32T29Keys138.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e32T29Test140 : p37_e32T29Keys140.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e32T29Test142 : p37_e32T29Keys142.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e32T29Test144 : p37_e32T29Keys144.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e32T29Test146 : p37_e32T29Keys146.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e32T29Test148 : p37_e32T29Keys148.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e32T29Test150 : p37_e32T29Keys150.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e32T29Test152 : p37_e32T29Keys152.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e32T29Test154 : p37_e32T29Keys154.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e32T29Test156 : p37_e32T29Keys156.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e32T29Test158 : p37_e32T29Keys158.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel
private def p37_e32T29Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e32T29Test160 : p37_e32T29Keys160.all (sevenFront37Test p37_e32T29 p37_e32T29Root p37_e32T29Exterior) = true := by decide +kernel

theorem p37_e32T29_checked : SevenFront37Checked p37_e32T29 p37_e32T29Root p37_e32T29Exterior := by
  apply sevenFront37_of_test
  rw [show groups = p37_e32T29Keys0 ++ p37_e32T29Keys2 ++ p37_e32T29Keys4 ++ p37_e32T29Keys6 ++ p37_e32T29Keys8 ++ p37_e32T29Keys10 ++ p37_e32T29Keys12 ++ p37_e32T29Keys14 ++ p37_e32T29Keys16 ++ p37_e32T29Keys18 ++ p37_e32T29Keys20 ++ p37_e32T29Keys22 ++ p37_e32T29Keys24 ++ p37_e32T29Keys26 ++ p37_e32T29Keys28 ++ p37_e32T29Keys30 ++ p37_e32T29Keys32 ++ p37_e32T29Keys34 ++ p37_e32T29Keys36 ++ p37_e32T29Keys38 ++ p37_e32T29Keys40 ++ p37_e32T29Keys42 ++ p37_e32T29Keys44 ++ p37_e32T29Keys46 ++ p37_e32T29Keys48 ++ p37_e32T29Keys50 ++ p37_e32T29Keys52 ++ p37_e32T29Keys54 ++ p37_e32T29Keys56 ++ p37_e32T29Keys58 ++ p37_e32T29Keys60 ++ p37_e32T29Keys62 ++ p37_e32T29Keys64 ++ p37_e32T29Keys66 ++ p37_e32T29Keys68 ++ p37_e32T29Keys70 ++ p37_e32T29Keys72 ++ p37_e32T29Keys74 ++ p37_e32T29Keys76 ++ p37_e32T29Keys78 ++ p37_e32T29Keys80 ++ p37_e32T29Keys82 ++ p37_e32T29Keys84 ++ p37_e32T29Keys86 ++ p37_e32T29Keys88 ++ p37_e32T29Keys90 ++ p37_e32T29Keys92 ++ p37_e32T29Keys94 ++ p37_e32T29Keys96 ++ p37_e32T29Keys98 ++ p37_e32T29Keys100 ++ p37_e32T29Keys102 ++ p37_e32T29Keys104 ++ p37_e32T29Keys106 ++ p37_e32T29Keys108 ++ p37_e32T29Keys110 ++ p37_e32T29Keys112 ++ p37_e32T29Keys114 ++ p37_e32T29Keys116 ++ p37_e32T29Keys118 ++ p37_e32T29Keys120 ++ p37_e32T29Keys122 ++ p37_e32T29Keys124 ++ p37_e32T29Keys126 ++ p37_e32T29Keys128 ++ p37_e32T29Keys130 ++ p37_e32T29Keys132 ++ p37_e32T29Keys134 ++ p37_e32T29Keys136 ++ p37_e32T29Keys138 ++ p37_e32T29Keys140 ++ p37_e32T29Keys142 ++ p37_e32T29Keys144 ++ p37_e32T29Keys146 ++ p37_e32T29Keys148 ++ p37_e32T29Keys150 ++ p37_e32T29Keys152 ++ p37_e32T29Keys154 ++ p37_e32T29Keys156 ++ p37_e32T29Keys158 ++ p37_e32T29Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e32T29Test0, p37_e32T29Test2, p37_e32T29Test4, p37_e32T29Test6, p37_e32T29Test8, p37_e32T29Test10, p37_e32T29Test12, p37_e32T29Test14, p37_e32T29Test16, p37_e32T29Test18, p37_e32T29Test20, p37_e32T29Test22, p37_e32T29Test24, p37_e32T29Test26, p37_e32T29Test28, p37_e32T29Test30, p37_e32T29Test32, p37_e32T29Test34, p37_e32T29Test36, p37_e32T29Test38, p37_e32T29Test40, p37_e32T29Test42, p37_e32T29Test44, p37_e32T29Test46, p37_e32T29Test48, p37_e32T29Test50, p37_e32T29Test52, p37_e32T29Test54, p37_e32T29Test56, p37_e32T29Test58, p37_e32T29Test60, p37_e32T29Test62, p37_e32T29Test64, p37_e32T29Test66, p37_e32T29Test68, p37_e32T29Test70, p37_e32T29Test72, p37_e32T29Test74, p37_e32T29Test76, p37_e32T29Test78, p37_e32T29Test80, p37_e32T29Test82, p37_e32T29Test84, p37_e32T29Test86, p37_e32T29Test88, p37_e32T29Test90, p37_e32T29Test92, p37_e32T29Test94, p37_e32T29Test96, p37_e32T29Test98, p37_e32T29Test100, p37_e32T29Test102, p37_e32T29Test104, p37_e32T29Test106, p37_e32T29Test108, p37_e32T29Test110, p37_e32T29Test112, p37_e32T29Test114, p37_e32T29Test116, p37_e32T29Test118, p37_e32T29Test120, p37_e32T29Test122, p37_e32T29Test124, p37_e32T29Test126, p37_e32T29Test128, p37_e32T29Test130, p37_e32T29Test132, p37_e32T29Test134, p37_e32T29Test136, p37_e32T29Test138, p37_e32T29Test140, p37_e32T29Test142, p37_e32T29Test144, p37_e32T29Test146, p37_e32T29Test148, p37_e32T29Test150, p37_e32T29Test152, p37_e32T29Test154, p37_e32T29Test156, p37_e32T29Test158, p37_e32T29Test160]

end Erdos151.Order67.Master
