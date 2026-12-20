import order67_lean.master.AcrossCheck

/-! Integer prices for H = 35 at 18 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_e18Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,213635682,630737026,0,1587960655,0,0,[],[]⟩
 else ⟨0,0,0,0,2083337985,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1341660139,246300516,0,1587960655,4874039524,1361109133,[],[]⟩
 else (if j < 57 then ⟨0,0,-2744534200,309513846,765110944,0,1587960655,0,0,[],[]⟩
 else ⟨-239785245681,0,0,0,246300516,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-6443439757,0,-3175921310,1341660139,246300516,0,1587960655,4874039524,0,[],[]⟩
 else ⟨0,-35121188954,-2184032364,423899272,880796766,0,1587960655,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-240770447745,0,0,246300516,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-49802301048,-2683320278,1341660139,246300516,0,1587960655,3171397239,1361109133,[],[]⟩
 else ⟨-2297096558,0,-5573144899,346689362,727087109,0,1587960655,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-111192622840,0,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-8743916059,0,-6351842621,1341660139,246300516,0,1587960655,4874039524,0,[],[]⟩)
 else (if j < 117 then ⟨-732696189,-36666755426,-4164605246,366348095,745872988,0,1587960655,0,0,[],[]⟩
 else (if j < 118 then ⟨-619027693,-222751420052,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-6948798954,-54016151480,-5859241589,1341660139,246300516,0,1587960655,3171397239,1361109133,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-34194948092,-3754806563,439766810,700982890,0,1587960655,0,0,[],[]⟩
 else ⟨0,-112177824905,0,0,246300516,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-49309700015,-5366640556,1341660139,246300516,0,1587960655,1468754953,1361109133,[],[]⟩
 else (if j < 169 then ⟨-5717056922,0,-10121766233,497167765,910586514,0,1587960655,0,0,[],[]⟩
 else ⟨-68328415227,0,0,0,246300516,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-8526823739,0,-9527763931,1014460117,246300516,0,1587960655,1916041333,0,[(7,231828874)],[]⟩
 else ⟨-2768277274,-38351796176,-5184181313,271917554,840303528,0,1587960655,0,0,[(7,18575630)],[]⟩)
 else (if j < 174 then ⟨-2768277274,-200433893197,0,0,246300516,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-7761722119,-54231343841,-9035162899,1155715997,246300516,0,1639090837,568179250,0,[],[]⟩
 else ⟨-1238055386,-34582795444,-3159112888,252679598,821517649,0,1587960655,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-1238055386,-102858797212,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-6696525841,-51743254551,-8542561867,1246956100,246300516,0,1587960655,142898412,1266405094,[],[]⟩)
 else (if j < 181 then ⟨0,-30536511270,-1281814092,213635682,806114685,0,1587960655,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-69313617291,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨0,-48817098983,-8049960835,1341660139,246300516,0,1587960655,0,1361109133,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-8719771338,0,-11850519995,426889778,1026405445,0,1587960655,0,0,[],[]⟩
 else ⟨-46896311420,0,0,0,246300516,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-13544931769,0,-12703685242,1341660139,246300516,0,3047626236,4874039524,0,[],[]⟩
 else (if j < 229 then ⟨-6830508964,-46233552282,-10036889882,454147864,1026405445,0,1587960655,0,0,[],[]⟩
 else ⟨-4917526855,-173817867179,0,0,246300516,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-11649783111,-61078192761,-12211084210,1341660139,246300516,0,2539331604,3171397239,0,[],[]⟩
 else ⟨-3387304967,-37219395109,-5160515492,215083306,859962261,0,1587960655,0,0,[],[]⟩)
 else (if j < 234 then ⟨-3387304967,-91390519938,0,0,246300516,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-8966370999,-56154390469,-11718483177,1243127207,246300516,0,1587960655,10270821767,0,[],[]⟩
 else ⟨-2145573996,-35313951356,-4929952454,340090809,806318449,0,1587960655,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-1857083079,-62894589599,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-7616068755,-52280583162,-11225882145,1269344793,246300516,0,1587960655,0,1288793787,[],[]⟩)
 else (if j < 241 then ⟨0,-29578198471,-2341743343,176576637,595232297,0,1611445453,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-47881513485,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨0,-48725024024,-10733281113,1337056391,246300516,0,1587960655,0,1356505385,[(6,333497015)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-12541510419,0,-21860639220,811631297,664451283,0,1587960655,0,0,[],[]⟩
 else ⟨-34037049136,0,0,0,246300516,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-10641932893,-51281060022,-14636040908,557084481,1030876175,0,1587960655,0,1361109133,[],[]⟩
 else (if j < 288 then ⟨-7066776437,-142903341999,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-7737807993,-44310738443,-9816478345,367532791,1023525072,0,1587960655,0,1164206341,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-5536554548,-77772993083,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-4882473941,-38572185946,-6317093299,252679598,947574329,0,1587960655,0,973402405,[],[]⟩)
 else (if j < 294 then ⟨-4782442388,-54525322366,0,0,246300516,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-11225882145,-58322114966,-14401803455,1341660139,246300516,0,1965840966,0,1361109133,[],[]⟩
 else ⟨-4289841355,-34120825556,-4321913088,252679598,897558553,0,1861449760,0,923386629,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-4289841355,-42459053146,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨-10733281113,-54016151480,-13909202423,1341660139,246300516,0,1587960655,0,1361109133,[],[]⟩)
 else (if j < 301 then ⟨0,-30183419530,-2561677383,203047383,784938088,0,1587960655,0,761133949,[],[]⟩
 else (if j < 302 then ⟨0,-35022251201,0,0,246300516,0,0,0,0,[],[]⟩
 else ⟨0,-48817098983,-13416601391,1341660139,246300516,0,1587960655,0,1361109133,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨10948184101,0,-15801582150,676821557,911139098,246300516,1587960655,0,0,[],[]⟩
 else ⟨-8395352502,0,0,226851522,0,246300516,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨12627092621,-29652219393,-13361016058,663192514,924768141,246300516,1587960655,0,0,[],[]⟩
 else (if j < 344 then ⟨16117820558,-131946419865,0,226851522,0,246300516,0,0,0,[],[]⟩
 else ⟨15113340656,-24757977658,-9626507032,548646032,908671879,246300516,1587960655,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨17687696733,-61546653037,0,226851522,0,246300516,0,0,0,[],[]⟩
 else ⟨16095342107,-24008824280,-8516019281,622130372,894678180,246300516,1587960655,0,0,[],[]⟩)
 else (if j < 352 then ⟨19257572909,-37033479978,0,226851522,0,246300516,0,0,0,[],[]⟩
 else (if j < 353 then ⟨19654667523,-16639652496,-4439914476,373449217,997590106,246300516,1587960655,0,0,[(2,471862966)],[]⟩
 else ⟨20827449085,-23991955360,0,226851522,0,246300516,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨21564918198,-11270844571,-1745866908,302350769,850877650,246300516,1587960655,0,0,[(6,134102508)],[]⟩
 else ⟨22017913680,-15463207803,0,226851522,0,246300516,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-8737073169,-40680080,330554121,735191828,246300516,1587960655,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-9380554567,0,226851522,0,246300516,0,0,0,[],[]⟩
 else ⟨5623908633,0,-36363209288,1587960655,0,0,4226395032,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5347335640,0,0,226851522,0,246300516,0,0,0,[],[]⟩
 else (if j < 397 then ⟨15863504606,-28021880000,-15017117394,504245681,994709733,0,1587960655,0,0,[],[]⟩
 else ⟨18082657874,-121297245107,0,226851522,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨12615871510,-28271152635,-13453228325,613833307,974127348,246300516,1587960655,0,0,[],[]⟩
 else (if j < 404 then ⟨15669372596,-58985485431,0,232145671,0,246300516,0,0,0,[],[]⟩
 else ⟨15081530248,-23259482733,-9928799306,501860487,914518903,246300516,3360567429,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨17281601967,-36504454513,0,226851522,0,246300516,0,0,0,[],[]⟩
 else ⟨16674449405,-20862892368,-7817863296,498980114,908671879,246300516,2886276607,0,0,[],[]⟩)
 else (if j < 412 then ⟨18851478142,-24481648041,0,226851522,0,246300516,0,0,0,[],[]⟩
 else (if j < 413 then ⟨20633120291,-12972953393,-4976519245,200380776,1155942018,246300516,1587960655,0,0,[],[]⟩
 else ⟨20421354318,-16640013688,0,226851522,0,246300516,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨20685350143,-13059374260,-3216601391,390086566,938613447,246300516,2175958130,0,0,[],[]⟩
 else ⟨21664760406,-10834553712,0,226851522,0,246300516,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-13614748620,-2724000359,490338996,1097621659,246300516,1587960655,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-6332537704,0,226851522,0,246300516,0,0,0,[],[]⟩
 else ⟨7087677554,-49387657967,-33136693986,1354227694,233732961,0,4142407995,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨16106686931,-113592542916,0,226851522,0,0,0,0,0,[],[]⟩
 else ⟨14580708826,-30570781976,-17614351700,613833307,974127348,0,5131684577,0,0,[],[]⟩)
 else (if j < 460 then ⟨17676563107,-53452556519,0,226851522,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨12262926316,-28259241453,-15064665265,644706885,943253770,227541879,4200801454,0,0,[],[]⟩
 else ⟨15220924635,-34749880342,0,237439821,0,246300516,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨17356454724,-19746088028,-10822467195,342261375,1124879745,158536369,3119068971,0,0,[(7,90894718)],[]⟩
 else ⟨16875507200,-23983355251,0,226851522,0,246300516,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨18530089765,-15015351198,-7761671089,216263224,1124879745,246300516,2669008306,0,0,[(3,429345872)],[]⟩
 else (if j < 472 then ⟨18445383376,-16950548879,0,226851522,0,246300516,0,0,0,[],[]⟩
 else ⟨19945913574,-13393966198,-6392522701,235519769,1191081012,246300516,2651567397,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨20184672330,-11399893683,0,205674925,21176597,246300516,0,0,0,[],[]⟩
 else ⟨22619601399,-8154566165,-5899921669,0,1503534157,246300516,2130248174,0,0,[(2,1318383986)],[]⟩)
 else (if j < 480 then ⟨7122284135,-5501326076,0,226851522,0,246300516,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-9232315009,-5407320637,212493812,1375466843,246300516,2039099662,0,0,[(2,309389852)],[]⟩
 else ⟨0,-1097455270,0,0,226851522,246300516,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-19102047658,-16093116101,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨-16299786776,-117397963288,0,4226898890,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-15943272961,-13897872783,0,0,0,1587960655,0,0,[],[]⟩
 else (if j < 520 then ⟨19029106496,-27760043550,0,7021753,0,0,0,0,0,[],[]⟩
 else ⟨0,-12784498264,-11702629465,0,0,0,1587960655,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨20655156693,-17937329350,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9625723567,-10061045044,0,0,0,1587960655,0,0,[],[]⟩)
 else (if j < 528 then ⟨17142807612,-12926084438,0,0,0,246300516,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7546616647,-9568444012,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨18904401145,-9197612603,0,15867538,0,246300516,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-5467509726,-9075842980,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨14726094885,-3925969377,0,0,0,246300516,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-3388402806,-8583241947,0,0,0,1587960655,0,0,[],[]⟩
 else (if j < 540 then ⟨16689079573,-1962984689,0,0,0,246300516,0,0,0,[],[]⟩
 else ⟨0,-1970404129,-8090640915,0,0,0,1587960655,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,246300516,0,0,0,[],[]⟩
 else ⟨-32446981865,-164622392735,0,6194536430,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-15531585018,-14878550776,0,0,0,1587960655,0,0,[],[]⟩
 else (if j < 580 then ⟨13447532825,-28662337808,0,653956616,0,0,0,0,0,[],[]⟩
 else ⟨0,-12291897231,-13236966355,0,0,0,1587960655,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨20023227998,-11046446751,0,10561483,0,8833879,0,0,0,[],[]⟩
 else ⟨0,-9133122534,-12744365322,0,0,0,1587960655,0,0,[],[]⟩)
 else (if j < 588 then ⟨21677166977,-7655319437,0,0,446443076,8860695,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7054015614,-12251764290,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨18056602600,-6786182927,0,0,743067430,246300516,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-4974908694,-11759163258,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨19819703472,-4187308777,0,0,829081595,217745599,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2895801774,-11266562225,0,0,0,1587960655,0,0,[],[]⟩
 else (if j < 600 then ⟨18867644003,-3287141110,0,66304818,800526678,246300516,0,0,0,[],[]⟩
 else ⟨0,-1477803097,-10773961193,0,0,0,1587960655,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-661108243,0,0,793252944,246300516,0,0,0,[],[]⟩
 else ⟨18694731044,-16500121117,0,83686774,0,0,0,0,0,[],[⟨2,1,286,363711416⟩]⟩)
 else (if j < 641 then ⟨0,-12220436892,-15920286633,0,0,0,1587960655,0,0,[],[]⟩
 else (if j < 644 then ⟨23537901603,-11008257308,0,8767848,0,0,0,0,0,[],[⟨1,2,122,860639609⟩]⟩
 else ⟨0,-8976902173,-15427685600,0,0,0,1587960655,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨21582435895,-7131134661,0,0,0,0,0,0,0,[],[⟨2,1,286,358780930⟩]⟩
 else ⟨0,-6561414582,-14935084568,0,0,0,1587960655,0,0,[],[]⟩)
 else (if j < 652 then ⟨17219357305,-6064497061,0,0,0,246300516,0,0,0,[],[⟨2,1,286,382224497⟩]⟩
 else (if j < 653 then ⟨0,-4482307662,-14442483536,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨18007796870,-5044133441,0,0,0,246300516,0,0,0,[],[⟨2,1,286,480837341⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2403200742,-13949882504,0,0,0,1587960655,0,0,[],[]⟩
 else ⟨13399431655,-2064932251,0,0,0,246300516,0,0,0,[],[⟨2,1,286,406756308⟩]⟩)
 else (if j < 661 then ⟨0,-985202065,-13457281471,0,0,0,1587960655,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1349477857,0,0,0,246300516,0,0,0,[],[⟨2,1,286,439649573⟩]⟩
 else ⟨20860096405,-12510342616,0,0,0,0,0,0,0,[],[⟨1,2,156,621826369⟩,⟨1,1,162,521309567⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨21815633220,-11093996883,0,0,0,0,0,0,0,[],[⟨1,2,156,618391300⟩,⟨1,1,162,759647598⟩]⟩
 else ⟨21141137357,-8477290496,0,0,0,0,0,0,0,[],[⟨1,1,162,1412881749⟩]⟩)
 else (if j < 717 then ⟨15697880897,-4619668150,0,0,658357,246300516,0,0,0,[],[⟨1,1,162,907958164⟩]⟩
 else (if j < 721 then ⟨15212859538,-5732133053,0,0,1313827412,204385819,0,0,0,[],[]⟩
 else ⟨0,-4979779351,0,0,1230744761,246300516,0,0,0,[],[⟨1,2,156,102342072⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨17020140514,-14128817493,0,0,226237250,0,0,0,0,[],[⟨1,2,186,1186644499⟩]⟩
 else (if j < 769 then ⟨17195267445,-12890424501,0,0,0,0,0,0,0,[],[⟨1,2,186,1571618800⟩]⟩
 else ⟨16728506600,-13017582535,0,4383924,0,0,0,0,0,[],[⟨1,2,186,1856389536⟩]⟩))
 else (if j < 777 then ⟨16355398211,-12119555627,0,564239,0,0,0,0,0,[],[⟨1,2,186,2004494124⟩]⟩
 else (if j < 781 then ⟨7810317886,-6319144094,0,564239,0,0,0,0,0,[],[⟨1,2,186,1590179015⟩]⟩
 else ⟨0,-4959613558,0,564239,0,0,0,0,0,[],[⟨1,2,186,1493069691⟩]⟩))))))))

def p35_e18 : Book := ⟨35,true,false,-125073533934,-291667317941,0,10200000000,37517049136,2143888849888,246300516,226851522,⟨121,14,8,1,0,1,0,0⟩,p35_e18Rates⟩
def p35_e18Root : AcrossRates := ⟨0,0,-12361597562,12361597562,0,0,4,52⟩

theorem p35_e18_upper : weightedUpper p35_e18 = -56160959890 := by decide +kernel

theorem p35_e18_private : PrivOK p35_e18 := by
  have a : groups.all (fun p => (p35_e18.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_e18Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_e18Test0 : p35_e18Keys0.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_e18Test2 : p35_e18Keys2.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_e18Test4 : p35_e18Keys4.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_e18Test6 : p35_e18Keys6.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_e18Test8 : p35_e18Keys8.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_e18Test10 : p35_e18Keys10.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_e18Test12 : p35_e18Keys12.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_e18Test14 : p35_e18Keys14.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_e18Test16 : p35_e18Keys16.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_e18Test18 : p35_e18Keys18.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_e18Test20 : p35_e18Keys20.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_e18Test22 : p35_e18Keys22.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_e18Test24 : p35_e18Keys24.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_e18Test26 : p35_e18Keys26.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_e18Test28 : p35_e18Keys28.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_e18Test30 : p35_e18Keys30.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_e18Test32 : p35_e18Keys32.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_e18Test34 : p35_e18Keys34.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_e18Test36 : p35_e18Keys36.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_e18Test38 : p35_e18Keys38.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_e18Test40 : p35_e18Keys40.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_e18Test42 : p35_e18Keys42.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_e18Test44 : p35_e18Keys44.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_e18Test46 : p35_e18Keys46.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_e18Test48 : p35_e18Keys48.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_e18Test50 : p35_e18Keys50.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_e18Test52 : p35_e18Keys52.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_e18Test54 : p35_e18Keys54.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_e18Test56 : p35_e18Keys56.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_e18Test58 : p35_e18Keys58.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_e18Test60 : p35_e18Keys60.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_e18Test62 : p35_e18Keys62.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_e18Test64 : p35_e18Keys64.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_e18Test66 : p35_e18Keys66.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_e18Test68 : p35_e18Keys68.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_e18Test70 : p35_e18Keys70.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_e18Test72 : p35_e18Keys72.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_e18Test74 : p35_e18Keys74.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_e18Test76 : p35_e18Keys76.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_e18Test78 : p35_e18Keys78.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_e18Test80 : p35_e18Keys80.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_e18Test82 : p35_e18Keys82.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_e18Test84 : p35_e18Keys84.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_e18Test86 : p35_e18Keys86.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_e18Test88 : p35_e18Keys88.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_e18Test90 : p35_e18Keys90.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_e18Test92 : p35_e18Keys92.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_e18Test94 : p35_e18Keys94.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_e18Test96 : p35_e18Keys96.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_e18Test98 : p35_e18Keys98.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_e18Test100 : p35_e18Keys100.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_e18Test102 : p35_e18Keys102.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_e18Test104 : p35_e18Keys104.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_e18Test106 : p35_e18Keys106.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_e18Test108 : p35_e18Keys108.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_e18Test110 : p35_e18Keys110.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_e18Test112 : p35_e18Keys112.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_e18Test114 : p35_e18Keys114.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_e18Test116 : p35_e18Keys116.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_e18Test118 : p35_e18Keys118.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_e18Test120 : p35_e18Keys120.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_e18Test122 : p35_e18Keys122.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_e18Test124 : p35_e18Keys124.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_e18Test126 : p35_e18Keys126.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_e18Test128 : p35_e18Keys128.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_e18Test130 : p35_e18Keys130.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_e18Test132 : p35_e18Keys132.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_e18Test134 : p35_e18Keys134.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_e18Test136 : p35_e18Keys136.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_e18Test138 : p35_e18Keys138.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_e18Test140 : p35_e18Keys140.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_e18Test142 : p35_e18Keys142.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_e18Test144 : p35_e18Keys144.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_e18Test146 : p35_e18Keys146.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_e18Test148 : p35_e18Keys148.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_e18Test150 : p35_e18Keys150.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_e18Test152 : p35_e18Keys152.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_e18Test154 : p35_e18Keys154.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_e18Test156 : p35_e18Keys156.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_e18Test158 : p35_e18Keys158.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel
private def p35_e18Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_e18Test160 : p35_e18Keys160.all (acrossTest p35_e18 p35_e18Root) = true := by decide +kernel

theorem p35_e18_checked : AcrossChecked p35_e18 p35_e18Root := by
  apply across_of_test
  rw [show groups = p35_e18Keys0 ++ p35_e18Keys2 ++ p35_e18Keys4 ++ p35_e18Keys6 ++ p35_e18Keys8 ++ p35_e18Keys10 ++ p35_e18Keys12 ++ p35_e18Keys14 ++ p35_e18Keys16 ++ p35_e18Keys18 ++ p35_e18Keys20 ++ p35_e18Keys22 ++ p35_e18Keys24 ++ p35_e18Keys26 ++ p35_e18Keys28 ++ p35_e18Keys30 ++ p35_e18Keys32 ++ p35_e18Keys34 ++ p35_e18Keys36 ++ p35_e18Keys38 ++ p35_e18Keys40 ++ p35_e18Keys42 ++ p35_e18Keys44 ++ p35_e18Keys46 ++ p35_e18Keys48 ++ p35_e18Keys50 ++ p35_e18Keys52 ++ p35_e18Keys54 ++ p35_e18Keys56 ++ p35_e18Keys58 ++ p35_e18Keys60 ++ p35_e18Keys62 ++ p35_e18Keys64 ++ p35_e18Keys66 ++ p35_e18Keys68 ++ p35_e18Keys70 ++ p35_e18Keys72 ++ p35_e18Keys74 ++ p35_e18Keys76 ++ p35_e18Keys78 ++ p35_e18Keys80 ++ p35_e18Keys82 ++ p35_e18Keys84 ++ p35_e18Keys86 ++ p35_e18Keys88 ++ p35_e18Keys90 ++ p35_e18Keys92 ++ p35_e18Keys94 ++ p35_e18Keys96 ++ p35_e18Keys98 ++ p35_e18Keys100 ++ p35_e18Keys102 ++ p35_e18Keys104 ++ p35_e18Keys106 ++ p35_e18Keys108 ++ p35_e18Keys110 ++ p35_e18Keys112 ++ p35_e18Keys114 ++ p35_e18Keys116 ++ p35_e18Keys118 ++ p35_e18Keys120 ++ p35_e18Keys122 ++ p35_e18Keys124 ++ p35_e18Keys126 ++ p35_e18Keys128 ++ p35_e18Keys130 ++ p35_e18Keys132 ++ p35_e18Keys134 ++ p35_e18Keys136 ++ p35_e18Keys138 ++ p35_e18Keys140 ++ p35_e18Keys142 ++ p35_e18Keys144 ++ p35_e18Keys146 ++ p35_e18Keys148 ++ p35_e18Keys150 ++ p35_e18Keys152 ++ p35_e18Keys154 ++ p35_e18Keys156 ++ p35_e18Keys158 ++ p35_e18Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_e18Test0, p35_e18Test2, p35_e18Test4, p35_e18Test6, p35_e18Test8, p35_e18Test10, p35_e18Test12, p35_e18Test14, p35_e18Test16, p35_e18Test18, p35_e18Test20, p35_e18Test22, p35_e18Test24, p35_e18Test26, p35_e18Test28, p35_e18Test30, p35_e18Test32, p35_e18Test34, p35_e18Test36, p35_e18Test38, p35_e18Test40, p35_e18Test42, p35_e18Test44, p35_e18Test46, p35_e18Test48, p35_e18Test50, p35_e18Test52, p35_e18Test54, p35_e18Test56, p35_e18Test58, p35_e18Test60, p35_e18Test62, p35_e18Test64, p35_e18Test66, p35_e18Test68, p35_e18Test70, p35_e18Test72, p35_e18Test74, p35_e18Test76, p35_e18Test78, p35_e18Test80, p35_e18Test82, p35_e18Test84, p35_e18Test86, p35_e18Test88, p35_e18Test90, p35_e18Test92, p35_e18Test94, p35_e18Test96, p35_e18Test98, p35_e18Test100, p35_e18Test102, p35_e18Test104, p35_e18Test106, p35_e18Test108, p35_e18Test110, p35_e18Test112, p35_e18Test114, p35_e18Test116, p35_e18Test118, p35_e18Test120, p35_e18Test122, p35_e18Test124, p35_e18Test126, p35_e18Test128, p35_e18Test130, p35_e18Test132, p35_e18Test134, p35_e18Test136, p35_e18Test138, p35_e18Test140, p35_e18Test142, p35_e18Test144, p35_e18Test146, p35_e18Test148, p35_e18Test150, p35_e18Test152, p35_e18Test154, p35_e18Test156, p35_e18Test158, p35_e18Test160]

end Erdos151.Order67.Master
