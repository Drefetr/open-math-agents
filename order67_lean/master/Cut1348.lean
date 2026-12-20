import order67_lean.master.CutPrice

/-! Width price for H = 34 at 26 ≤ E ≤ 30 and D ≥ E + 8. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

def b1348Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,203097673,0,660927835,0,0,[],[]⟩
 else ⟨0,0,0,0,2709131624,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,33849612,203097673,0,236947285,1475039323,203097673,[(10,423980550)],[]⟩
 else (if j < 57 then ⟨0,0,-473894571,0,203097673,0,467276039,0,0,[(10,193651796)],[]⟩
 else ⟨-305447063517,0,0,0,203097673,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-203097673,0,-473894571,33849612,203097673,0,236947285,1899019873,0,[(9,423980550)],[]⟩
 else ⟨0,-30174108532,0,0,203097673,0,660927835,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-312949535194,0,0,203097673,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-30818751806,-67699224,32232164,203097673,0,236947285,957480373,193392982,[(9,423980550)],[]⟩
 else ⟨-406195346,0,-947789141,0,203097673,0,236947285,0,0,[(2,375861398),(7,48119152)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-135036754826,0,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨-449053573,0,-947789141,5357278,203097673,0,236947285,1867123081,32143670,[(8,423980550)],[]⟩)
 else (if j < 117 then ⟨0,-32137183544,-473894571,0,203097673,0,660927835,0,0,[],[]⟩
 else (if j < 118 then ⟨-203097673,-278052914388,0,33849612,203097673,0,0,0,0,[],[]⟩
 else ⟨-203097673,-32881875012,-541593795,33849612,203097673,0,325934921,695439016,0,[(8,334992915)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-29521540488,0,0,203097673,0,660927835,0,0,[],[]⟩
 else ⟨0,-143244443558,0,0,203097673,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-30134561713,-135398449,30651061,203097673,0,236947285,440502960,183906368,[(8,423980550)],[]⟩
 else (if j < 169 then ⟨-880089917,0,-1421683712,0,203097673,0,600778895,0,0,[(4,60148940)],[]⟩
 else ⟨-78233318596,0,0,0,203097673,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-922948143,0,-1421683712,5357278,203097673,0,643731033,0,0,[(8,84595027)],[]⟩
 else ⟨-406195346,-34192477812,-947789141,0,203097673,0,660927835,0,0,[],[]⟩)
 else (if j < 174 then ⟨-406195346,-242750098234,0,0,203097673,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-449053573,-34310337934,-1015488366,5357278,203097673,0,392081508,289503749,32143670,[(7,268846327)],[]⟩
 else ⟨0,-31496875515,-473894571,0,203097673,0,660927835,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-203097673,-126136148520,0,33849612,203097673,0,0,0,0,[],[]⟩
 else ⟨-203097673,-32241566983,-609293019,33849612,203097673,0,280128750,613390074,203097673,[(7,380799086)],[]⟩)
 else (if j < 181 then ⟨0,-28868972443,0,0,203097673,0,660927835,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-87146224383,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨0,-29545964687,-203097673,33849612,203097673,0,236947285,0,203097673,[(7,423980550)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-1353984487,0,-2502943623,0,203097673,0,660927835,0,0,[],[]⟩
 else ⟨-49831600480,0,0,0,203097673,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-1396842714,0,-1895578282,5357278,203097673,0,953409013,171200881,0,[],[]⟩
 else (if j < 229 then ⟨-880089917,-35392969063,-1421683712,0,203097673,0,660927835,0,0,[],[]⟩
 else ⟨-880089917,-206228696043,0,0,203097673,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-922948143,-35521543742,-1489382936,5357278,203097673,0,619523719,0,32143670,[(8,93057430)],[]⟩
 else ⟨-406195346,-33552169783,-947789141,0,203097673,0,539977073,0,0,[(9,120950762)],[]⟩)
 else (if j < 234 then ⟨-406195346,-108824755810,0,0,203097673,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-676992244,-34296861251,-1083187590,33849612,203097673,0,236947285,8505664836,203097673,[(6,1618317877)],[]⟩
 else ⟨0,-30856567487,-473894571,0,203097673,0,660927835,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-149329489,-75985293996,0,24888248,203097673,0,0,0,0,[],[]⟩
 else ⟨-149329489,-31404108947,-676992244,24888248,203097673,0,236947285,280598726,149329489,[(6,423980550)],[]⟩)
 else (if j < 241 then ⟨0,-28431762088,0,0,203097673,0,758893410,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-59449723322,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨0,-28905656659,-270796897,33849612,203097673,0,236947285,0,203097673,[(6,505927179)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1827879058,0,-3824799293,0,203097673,0,660927835,0,0,[],[]⟩
 else ⟨-32790569611,0,0,0,203097673,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-1353984487,-37060352595,-2502943623,0,203097673,0,660927835,0,0,[],[]⟩
 else (if j < 288 then ⟨-1353984487,-168759504710,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨-880089917,-34756421808,-1421683712,0,203097673,0,540629956,0,0,[(2,120297880)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-34896879280,-39878886035,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨-473894571,-33182658652,-947789141,0,236947285,0,236947285,0,0,[(2,47986342),(3,375994208)],[]⟩)
 else (if j < 294 then ⟨-509740027,-64584089918,0,8961364,203097673,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-605301332,-33459403215,-1150886814,24888248,203097673,0,328326716,1910687718,149329489,[(10,332601119)],[]⟩
 else ⟨-67699224,-30382288814,-473894571,0,223851343,0,257021308,0,0,[(5,403906527)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-63790567610,-35338723685,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨-270796897,-30960950927,-744691468,33849612,203097673,0,236947285,2052203526,203097673,[(10,423980550)],[]⟩)
 else (if j < 301 then ⟨0,-28093265966,0,0,236947285,0,236947285,0,0,[(5,447579924)],[]⟩
 else (if j < 302 then ⟨0,-43113909508,0,0,203097673,0,0,0,0,[],[]⟩
 else ⟨0,-28499130935,-338496122,33826014,203097673,0,236947285,1507723967,202956083,[(10,423980550)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨19354957406,0,-8790572066,389909117,216810191,203097673,660927835,0,0,[],[]⟩
 else ⟨-3615715985,0,0,33849612,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨19718695271,-18421434482,-7696370384,403678705,214975047,203097673,660927835,0,0,[],[]⟩
 else (if j < 344 then ⟨22677328017,-168509226883,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨19839716024,-17061186133,-7663568085,447787933,213139903,203097673,1198764592,0,0,[(3,191988386)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨23151222587,-79635795995,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨21850868174,-11606350767,-5268101541,255630735,359226718,203097673,873438925,0,0,[],[]⟩)
 else (if j < 352 then ⟨23625117158,-49712180201,0,33849612,0,203097673,0,0,0,[],[]⟩
 else (if j < 353 then ⟨22966180485,-8755818704,-4194552406,175453518,447189582,203097673,649937279,0,0,[(4,725375222)],[]⟩
 else ⟨24099011728,-34526018181,0,33849612,0,203097673,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨24572906299,-5045313011,-2611241097,33849612,587404797,203097673,559525973,0,0,[(4,873865025)],[]⟩
 else ⟨24572906299,-24217780281,0,33849612,0,203097673,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-2924505063,-1917010014,0,633388659,203097673,407651451,0,0,[(4,863396388)],[]⟩
 else (if j < 392 then ⟨0,-16926614688,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨19962475860,0,-16128358684,660927835,0,0,2283394418,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨3333003271,0,0,33849612,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨23243426099,-18695144249,-8325150912,310045877,320180434,0,1955689033,0,0,[],[]⟩
 else ⟨25452996216,-140748336634,0,33849612,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨20048632750,-17533649897,-7283948535,362436520,298491315,203097673,1416273324,0,0,[(2,123726555)],[]⟩
 else (if j < 404 then ⟨25926890786,-64538284076,0,33849612,0,0,0,0,0,[],[]⟩
 else ⟨21758163434,-12261124233,-5265508822,207982006,372322661,203097673,762108140,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨23151222587,-42356154059,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨21868124268,-11169957256,-5296915829,253473723,384418921,203097673,502782051,0,0,[(3,597278850)],[]⟩)
 else (if j < 412 then ⟨23625117158,-29415953542,0,33849612,0,203097673,0,0,0,[],[]⟩
 else (if j < 413 then ⟨24080014871,-6400413183,-3117614066,36224219,604866903,203097673,525813020,0,0,[(3,856146367)],[]⟩
 else ⟨24099011728,-21472349933,0,33849612,0,203097673,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨24776003972,-4165223094,-2445982938,0,660927835,203097673,534353023,0,0,[(3,849602149)],[]⟩
 else ⟨24573047890,-15237472139,0,33826014,23598,203097673,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-2437172077,-1972088367,0,660927835,203097673,236947285,0,0,[(2,625435522),(3,419220405)],[]⟩
 else (if j < 452 then ⟨0,-10627688999,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨22898862923,-21356996082,-9381003216,293879452,316510145,0,2333173238,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-34481197302,-192864156467,0,7466386981,0,0,0,0,0,[],[]⟩
 else ⟨24674215384,-14944719002,-6337000411,131197216,529730619,0,1598013022,0,0,[],[]⟩)
 else (if j < 460 then ⟨25452996216,-54247417087,0,33849612,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨24384911965,-12105774394,-5260179522,131197216,529730619,47699874,935406044,0,0,[(2,86719923)],[]⟩
 else ⟨25926890786,-32517823024,0,33849612,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨26530672944,-7440326505,-3855609182,17613664,613879309,0,370696800,0,0,[(2,390839283)],[]⟩
 else ⟨23151222587,-24068941619,0,33849612,0,203097673,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨23895914055,-7215129782,-3393772079,0,660927835,203097673,236947285,0,0,[(2,821398053)],[]⟩
 else (if j < 472 then ⟨23625117158,-17520304369,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨24369808626,-5487078765,-2905196353,0,657257547,203097673,236947285,0,0,[(2,911971778)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨24099011728,-13004976787,0,33849612,0,203097673,0,0,0,[],[]⟩
 else ⟨24776003972,-3759027748,-2445982938,0,660927835,203097673,266683503,0,0,[(2,884494107)],[]⟩)
 else (if j < 480 then ⟨24505207075,-9267672321,0,33849612,0,203097673,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-2030976731,-1982802924,0,660927835,203097673,236947285,0,0,[(2,869714291)],[]⟩
 else ⟨0,-5903494733,0,33849612,0,203097673,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-13876968712,-7058071435,0,0,0,660927835,0,0,[],[]⟩
 else ⟨-9231617494,-117238259283,0,4310189505,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11458098910,-5791294118,0,0,0,660927835,0,0,[],[]⟩
 else (if j < 520 then ⟨25723793113,-26115244426,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9140922781,-4524516800,0,0,0,660927835,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨26197687684,-16965993664,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-6974313044,-3675283533,0,0,0,660927835,0,0,[],[]⟩)
 else (if j < 528 then ⟨26671582255,-11296959908,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-5313976236,-3269088187,0,0,0,660927835,0,0,[],[]⟩
 else ⟨23895914055,-9805206732,0,0,0,203097673,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-4066988525,-2862892840,0,0,0,660927835,0,0,[],[]⟩
 else ⟨24301967811,-7083661140,0,23598,0,203097673,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-2820000814,-2456697494,0,0,0,660927835,0,0,[],[]⟩
 else (if j < 540 then ⟨2988208462,-1728051017,0,0,0,203097673,0,0,0,[],[]⟩
 else ⟨0,-1624781385,-2050502148,0,0,0,660927835,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-2125697644,0,0,0,203097673,0,0,0,[],[]⟩
 else ⟨-10170509313,-120177776975,0,4427550982,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11560126762,-5791294118,0,0,0,660927835,0,0,[],[]⟩
 else (if j < 580 then ⟨23877716723,-17035912779,0,230759549,0,0,0,0,0,[],[]⟩
 else ⟨0,-9141256961,-4524516800,0,0,0,660927835,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨23927938252,-9078813805,0,0,0,141859340,0,0,0,[],[]⟩
 else ⟨0,-6895800186,-3742982757,0,0,0,660927835,0,0,[],[]⟩)
 else (if j < 588 then ⟨23422019485,-6912204067,0,0,44146686,203097673,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-4920722960,-3336787411,0,0,0,660927835,0,0,[],[]⟩
 else ⟨23828214831,-5184153050,0,0,160476319,203097673,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-519064757,-2930592065,0,0,0,660927835,0,0,[],[]⟩
 else ⟨26672110103,-588219768,0,0,161624436,203097673,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2426747538,-2524396719,0,0,0,660927835,0,0,[],[]⟩
 else (if j < 600 then ⟨24640322342,-1728711773,0,47197,123524995,203097673,0,0,0,[],[]⟩
 else ⟨0,-1218586039,-2118201372,0,0,0,660927835,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,110027867,203097673,0,0,0,[],[]⟩
 else ⟨30136362772,-8240857263,0,0,0,0,0,0,0,[],[⟨1,2,122,356629384⟩,⟨1,1,136,216268313⟩]⟩)
 else (if j < 641 then ⟨0,0,-4524516800,0,0,0,660927835,0,0,[],[]⟩
 else (if j < 644 then ⟨36593785103,1591749182,0,0,127465061,0,0,0,0,[],[⟨1,2,122,514096864⟩]⟩
 else ⟨0,0,-3810681982,0,0,0,660927835,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨37595666591,7050269240,0,0,0,0,0,0,0,[],[⟨2,1,286,333448629⟩]⟩
 else ⟨0,0,-3404486635,0,0,0,660927835,0,0,[],[]⟩)
 else (if j < 652 then ⟨31619248300,3425957753,0,0,0,148688975,0,0,0,[],[⟨2,1,286,284468185⟩]⟩
 else (if j < 653 then ⟨0,-91180287,-2998291289,0,0,0,660927835,0,0,[],[]⟩
 else ⟨28322062088,80938931,0,0,0,155801512,0,0,0,[],[⟨2,1,286,279853281⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2033494262,-2592095943,0,0,0,660927835,0,0,[],[]⟩
 else ⟨23314676562,-803669805,0,0,0,117302986,0,0,0,[],[⟨2,1,286,284531916⟩]⟩)
 else (if j < 661 then ⟨0,-812390692,-2185900597,0,0,0,660927835,0,0,[],[]⟩
 else (if j < 701 then ⟨0,512240661,0,0,0,196626638,0,0,0,[],[⟨2,1,286,170746887⟩]⟩
 else ⟨39454359868,6971730151,0,0,0,0,0,0,0,[],[⟨1,2,156,176903538⟩,⟨1,1,162,662662715⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨39412407397,7812860822,0,0,0,0,0,0,0,[],[⟨1,1,162,894528883⟩]⟩
 else ⟨35444644064,4637744265,0,0,0,23737607,0,0,0,[],[⟨1,1,162,820063190⟩]⟩)
 else (if j < 717 then ⟨31347222223,1290779349,0,0,0,65791311,0,0,0,[],[⟨1,2,156,8393379⟩,⟨1,1,162,765381563⟩]⟩
 else (if j < 721 then ⟨23426739007,-1715520110,0,0,969156719,0,0,0,0,[],[]⟩
 else ⟨0,-914426705,0,0,1065043644,18261224,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨37730349476,5083225513,0,1880387,0,0,0,0,0,[],[⟨1,2,186,1151965393⟩]⟩
 else (if j < 769 then ⟨32923081773,-163854220,0,0,0,0,0,0,0,[],[⟨1,2,186,1151965393⟩]⟩
 else ⟨28890021293,-4403729483,0,0,0,0,0,0,0,[],[⟨1,2,186,1151965393⟩]⟩))
 else (if j < 777 then ⟨28886190832,-3334886119,0,0,0,0,0,0,0,[],[⟨1,2,186,1379366799⟩]⟩
 else (if j < 781 then ⟨24831606218,-7729437226,0,61421119,0,0,0,0,0,[],[⟨1,2,186,1467172179⟩]⟩
 else ⟨0,-4020535978,0,111710799,0,35552033,0,0,0,[],[⟨1,2,186,1173882868⟩]⟩))))))))

def b1348 : Book := ⟨34,true,false,-33065298329,-368441900927,36483857909,511166356,16122620283,1682208422036,203097673,33849612,⟨2349,45,12,1,0,2,0,194⟩,b1348Rates⟩
def b1348Root : AcrossRates := ⟨25186323,205154476,5984863929,591116860,-1648563589,7219787652,5,30⟩
def b1348Bid (p : Key) : Nat :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then 0
 else 0)
 else (if j < 56 then 0
 else (if j < 57 then 0
 else 0)))
 else (if j < 61 then (if j < 60 then 0
 else 0)
 else (if j < 62 then 0
 else (if j < 112 then 0
 else 0))))
 else (if j < 120 then (if j < 116 then (if j < 114 then 0
 else 0)
 else (if j < 117 then 0
 else (if j < 118 then 0
 else 0)))
 else (if j < 122 then (if j < 121 then 0
 else 0)
 else (if j < 168 then 0
 else (if j < 169 then 0
 else 0)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then 0
 else 0)
 else (if j < 174 then 0
 else (if j < 176 then 0
 else 0)))
 else (if j < 180 then (if j < 178 then 0
 else 0)
 else (if j < 181 then 0
 else (if j < 182 then 0
 else 0))))
 else (if j < 230 then (if j < 226 then (if j < 225 then 0
 else 0)
 else (if j < 228 then 0
 else (if j < 229 then 0
 else 0)))
 else (if j < 233 then (if j < 232 then 0
 else 0)
 else (if j < 234 then 0
 else (if j < 236 then 0
 else 0))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then 0
 else 0)
 else (if j < 241 then 0
 else (if j < 242 then 0
 else 0)))
 else (if j < 284 then (if j < 281 then 0
 else 0)
 else (if j < 285 then 0
 else (if j < 288 then 0
 else 0))))
 else (if j < 297 then (if j < 293 then (if j < 292 then 0
 else 0)
 else (if j < 294 then 0
 else (if j < 296 then 0
 else 0)))
 else (if j < 300 then (if j < 298 then 0
 else 0)
 else (if j < 301 then 0
 else (if j < 302 then 0
 else 0)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then 0
 else 0)
 else (if j < 341 then 0
 else (if j < 344 then 0
 else 0)))
 else (if j < 349 then (if j < 348 then 0
 else 0)
 else (if j < 352 then 0
 else (if j < 353 then 0
 else 0))))
 else (if j < 393 then (if j < 360 then (if j < 357 then 0
 else 0)
 else (if j < 361 then 0
 else (if j < 392 then 0
 else 0)))
 else (if j < 400 then (if j < 396 then 0
 else (if j < 397 then 0
 else 0))
 else (if j < 401 then 0
 else (if j < 404 then 0
 else 0)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then 0
 else 0)
 else (if j < 412 then 0
 else (if j < 413 then 0
 else 0)))
 else (if j < 420 then (if j < 417 then 0
 else 0)
 else (if j < 421 then 0
 else (if j < 452 then 0
 else 0))))
 else (if j < 464 then (if j < 457 then (if j < 456 then 0
 else 0)
 else (if j < 460 then 0
 else (if j < 461 then 0
 else 0)))
 else (if j < 468 then (if j < 465 then 0
 else 0)
 else (if j < 469 then 0
 else (if j < 472 then 0
 else 0)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then 0
 else 0)
 else (if j < 480 then 0
 else (if j < 481 then 0
 else 0)))
 else (if j < 516 then (if j < 513 then 0
 else 0)
 else (if j < 517 then 0
 else (if j < 520 then 0
 else 0))))
 else (if j < 532 then (if j < 525 then (if j < 524 then 0
 else 0)
 else (if j < 528 then 0
 else (if j < 529 then 0
 else 0)))
 else (if j < 536 then (if j < 533 then 0
 else 0)
 else (if j < 537 then 0
 else (if j < 540 then 0
 else 0))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then 0
 else 0)
 else (if j < 577 then 0
 else (if j < 580 then 0
 else 0)))
 else (if j < 585 then (if j < 584 then 0
 else 0)
 else (if j < 588 then 0
 else (if j < 589 then 0
 else 0))))
 else (if j < 601 then (if j < 596 then (if j < 593 then 71697057
 else 71697057)
 else (if j < 597 then 0
 else (if j < 600 then 0
 else 0)))
 else (if j < 640 then (if j < 637 then 0
 else 45110789)
 else (if j < 641 then 203097673
 else (if j < 644 then 203097673
 else 281918892)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then 281918892
 else 177595047)
 else (if j < 652 then 177595047
 else (if j < 653 then 72484129
 else 72484129)))
 else (if j < 660 then (if j < 657 then 0
 else 0)
 else (if j < 661 then 0
 else (if j < 701 then 0
 else 320154014))))
 else (if j < 761 then (if j < 713 then (if j < 709 then 314146191
 else 202447650)
 else (if j < 717 then 96855091
 else (if j < 721 then 5063485
 else 20995204)))
 else (if j < 773 then (if j < 765 then 320154014
 else (if j < 769 then 174917732
 else 51605071))
 else (if j < 777 then 90749110
 else (if j < 781 then 0
 else 25144840))))))))
def b1348Plan : CutPrice.Plan := ⟨false,1348,320154014,b1348Bid⟩

theorem b1348_upper : weightedUpper b1348 = -22605355301 := by decide +kernel

theorem b1348_private : PrivOK b1348 := by
  have a : groups.all (fun p => (b1348.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def b1348Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem b1348Test0 : b1348Keys0.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem b1348Test2 : b1348Keys2.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem b1348Test4 : b1348Keys4.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem b1348Test6 : b1348Keys6.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem b1348Test8 : b1348Keys8.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem b1348Test10 : b1348Keys10.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem b1348Test12 : b1348Keys12.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem b1348Test14 : b1348Keys14.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem b1348Test16 : b1348Keys16.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem b1348Test18 : b1348Keys18.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem b1348Test20 : b1348Keys20.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem b1348Test22 : b1348Keys22.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem b1348Test24 : b1348Keys24.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem b1348Test26 : b1348Keys26.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem b1348Test28 : b1348Keys28.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem b1348Test30 : b1348Keys30.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem b1348Test32 : b1348Keys32.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem b1348Test34 : b1348Keys34.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem b1348Test36 : b1348Keys36.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem b1348Test38 : b1348Keys38.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem b1348Test40 : b1348Keys40.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem b1348Test42 : b1348Keys42.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem b1348Test44 : b1348Keys44.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem b1348Test46 : b1348Keys46.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem b1348Test48 : b1348Keys48.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem b1348Test50 : b1348Keys50.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem b1348Test52 : b1348Keys52.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem b1348Test54 : b1348Keys54.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem b1348Test56 : b1348Keys56.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem b1348Test58 : b1348Keys58.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem b1348Test60 : b1348Keys60.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem b1348Test62 : b1348Keys62.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem b1348Test64 : b1348Keys64.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem b1348Test66 : b1348Keys66.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem b1348Test68 : b1348Keys68.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem b1348Test70 : b1348Keys70.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem b1348Test72 : b1348Keys72.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem b1348Test74 : b1348Keys74.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem b1348Test76 : b1348Keys76.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem b1348Test78 : b1348Keys78.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem b1348Test80 : b1348Keys80.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem b1348Test82 : b1348Keys82.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem b1348Test84 : b1348Keys84.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem b1348Test86 : b1348Keys86.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem b1348Test88 : b1348Keys88.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem b1348Test90 : b1348Keys90.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem b1348Test92 : b1348Keys92.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem b1348Test94 : b1348Keys94.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem b1348Test96 : b1348Keys96.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem b1348Test98 : b1348Keys98.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem b1348Test100 : b1348Keys100.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem b1348Test102 : b1348Keys102.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem b1348Test104 : b1348Keys104.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem b1348Test106 : b1348Keys106.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem b1348Test108 : b1348Keys108.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem b1348Test110 : b1348Keys110.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem b1348Test112 : b1348Keys112.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem b1348Test114 : b1348Keys114.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem b1348Test116 : b1348Keys116.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem b1348Test118 : b1348Keys118.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem b1348Test120 : b1348Keys120.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem b1348Test122 : b1348Keys122.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem b1348Test124 : b1348Keys124.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem b1348Test126 : b1348Keys126.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem b1348Test128 : b1348Keys128.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem b1348Test130 : b1348Keys130.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem b1348Test132 : b1348Keys132.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem b1348Test134 : b1348Keys134.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem b1348Test136 : b1348Keys136.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem b1348Test138 : b1348Keys138.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem b1348Test140 : b1348Keys140.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem b1348Test142 : b1348Keys142.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem b1348Test144 : b1348Keys144.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem b1348Test146 : b1348Keys146.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem b1348Test148 : b1348Keys148.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem b1348Test150 : b1348Keys150.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem b1348Test152 : b1348Keys152.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem b1348Test154 : b1348Keys154.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem b1348Test156 : b1348Keys156.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem b1348Test158 : b1348Keys158.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel
private def b1348Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem b1348Test160 : b1348Keys160.all (CutPrice.testP b1348 b1348Root b1348Plan) = true := by decide +kernel

theorem b1348_checked : CutPrice.Passed b1348 b1348Root b1348Plan := by
  apply CutPrice.read
  rw [show groups = b1348Keys0 ++ b1348Keys2 ++ b1348Keys4 ++ b1348Keys6 ++ b1348Keys8 ++ b1348Keys10 ++ b1348Keys12 ++ b1348Keys14 ++ b1348Keys16 ++ b1348Keys18 ++ b1348Keys20 ++ b1348Keys22 ++ b1348Keys24 ++ b1348Keys26 ++ b1348Keys28 ++ b1348Keys30 ++ b1348Keys32 ++ b1348Keys34 ++ b1348Keys36 ++ b1348Keys38 ++ b1348Keys40 ++ b1348Keys42 ++ b1348Keys44 ++ b1348Keys46 ++ b1348Keys48 ++ b1348Keys50 ++ b1348Keys52 ++ b1348Keys54 ++ b1348Keys56 ++ b1348Keys58 ++ b1348Keys60 ++ b1348Keys62 ++ b1348Keys64 ++ b1348Keys66 ++ b1348Keys68 ++ b1348Keys70 ++ b1348Keys72 ++ b1348Keys74 ++ b1348Keys76 ++ b1348Keys78 ++ b1348Keys80 ++ b1348Keys82 ++ b1348Keys84 ++ b1348Keys86 ++ b1348Keys88 ++ b1348Keys90 ++ b1348Keys92 ++ b1348Keys94 ++ b1348Keys96 ++ b1348Keys98 ++ b1348Keys100 ++ b1348Keys102 ++ b1348Keys104 ++ b1348Keys106 ++ b1348Keys108 ++ b1348Keys110 ++ b1348Keys112 ++ b1348Keys114 ++ b1348Keys116 ++ b1348Keys118 ++ b1348Keys120 ++ b1348Keys122 ++ b1348Keys124 ++ b1348Keys126 ++ b1348Keys128 ++ b1348Keys130 ++ b1348Keys132 ++ b1348Keys134 ++ b1348Keys136 ++ b1348Keys138 ++ b1348Keys140 ++ b1348Keys142 ++ b1348Keys144 ++ b1348Keys146 ++ b1348Keys148 ++ b1348Keys150 ++ b1348Keys152 ++ b1348Keys154 ++ b1348Keys156 ++ b1348Keys158 ++ b1348Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, b1348Test0, b1348Test2, b1348Test4, b1348Test6, b1348Test8, b1348Test10, b1348Test12, b1348Test14, b1348Test16, b1348Test18, b1348Test20, b1348Test22, b1348Test24, b1348Test26, b1348Test28, b1348Test30, b1348Test32, b1348Test34, b1348Test36, b1348Test38, b1348Test40, b1348Test42, b1348Test44, b1348Test46, b1348Test48, b1348Test50, b1348Test52, b1348Test54, b1348Test56, b1348Test58, b1348Test60, b1348Test62, b1348Test64, b1348Test66, b1348Test68, b1348Test70, b1348Test72, b1348Test74, b1348Test76, b1348Test78, b1348Test80, b1348Test82, b1348Test84, b1348Test86, b1348Test88, b1348Test90, b1348Test92, b1348Test94, b1348Test96, b1348Test98, b1348Test100, b1348Test102, b1348Test104, b1348Test106, b1348Test108, b1348Test110, b1348Test112, b1348Test114, b1348Test116, b1348Test118, b1348Test120, b1348Test122, b1348Test124, b1348Test126, b1348Test128, b1348Test130, b1348Test132, b1348Test134, b1348Test136, b1348Test138, b1348Test140, b1348Test142, b1348Test144, b1348Test146, b1348Test148, b1348Test150, b1348Test152, b1348Test154, b1348Test156, b1348Test158, b1348Test160]

end Erdos151.Order67.Master
