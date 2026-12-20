import order67_lean.master.MiddleRows

/-! Integer prices for H = 30, with 18 ≤ E ≤ 24. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p30_e18Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,553459756,0,1630200053,0,0,[],[]⟩
 else ⟨0,0,0,0,2568144476,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-1410935191,176790829,553459756,0,731946307,0,625686827,[(10,2588748026)],[]⟩
 else (if j < 57 then ⟨0,0,-1408532047,0,553459756,0,1667236173,0,0,[(9,517587942)],[]⟩
 else ⟨-217321724059,0,0,0,553459756,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-1427892410,0,-2891785025,178486551,553459756,0,731946307,0,0,[(4,153995583),(9,589156126)],[]⟩
 else ⟨0,-95429924337,0,0,553459756,0,890340844,0,0,[(9,584757172)],[]⟩)
 else (if j < 62 then ⟨0,-220004925904,0,0,553459756,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-33143887569,-1427892410,178486551,553459756,0,731946307,0,627382549,[(9,2846007869)],[]⟩
 else ⟨-1463892615,0,-2817064093,0,553459756,0,1677458861,0,0,[(8,457603651)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-96440640878,0,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨-2891785025,0,-4355677640,178486551,553459756,0,910789921,0,0,[(8,564308095)],[]⟩)
 else (if j < 117 then ⟨0,-81255938983,-1408532047,0,553459756,0,926139900,0,0,[(8,548958116)],[]⟩
 else (if j < 118 then ⟨0,-196033846420,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨-1427892410,-40993092201,-2891785025,178486551,553459756,0,731946307,0,627382549,[(8,3079369464)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-30362001547,0,0,553459756,0,1475611592,0,0,[(8,608734420)],[]⟩
 else ⟨0,-99593205542,0,0,553459756,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-31924793541,-1006922723,126312644,603844450,0,731946307,0,625593335,[(8,3232306009)],[]⟩
 else (if j < 169 then ⟨-2927785230,0,-4225596140,0,553459756,0,1493667521,0,0,[(5,532673388)],[]⟩
 else ⟨-56146946484,0,0,0,553459756,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-3641731435,0,-4927137498,89243276,553459756,0,914016136,0,0,[(7,3344480768)],[]⟩
 else ⟨-1463892615,-36208666449,-2817064093,0,553459756,0,1464063192,0,0,[(7,484886095)],[]⟩)
 else (if j < 174 then ⟨-68754523684,-34553719569,0,0,553459756,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-2891785025,-45914511603,-4355677640,178486551,553459756,0,731946307,0,627382549,[(7,3369855167)],[]⟩
 else ⟨0,-46401608183,-1408532047,0,553459756,0,903851482,0,0,[(7,571246534)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-87842347211,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨-1065683459,-34563835483,-2509500345,133210432,588698010,0,749449678,0,617344685,[(7,725648338)],[]⟩)
 else (if j < 181 then ⟨0,-29721954139,0,0,553459756,0,1298708415,0,0,[(7,639562311)],[]⟩
 else (if j < 182 then ⟨0,-59768873969,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨0,-29721954139,0,0,731946307,0,731946307,0,0,[(7,3783820760)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-5109911441,0,-6531920183,89779200,553459756,0,1629839137,0,538675197,[(6,217797979)],[]⟩
 else ⟨-36000099287,0,0,0,553459756,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-5105624050,0,-6391030113,89243276,553459756,0,1082683606,0,0,[(7,392414410)],[]⟩
 else (if j < 229 then ⟨-2927785230,-46872124413,-4225596140,0,553459756,0,1075641284,0,0,[(6,399456732)],[]⟩
 else ⟨-2927785230,-139308331763,0,0,553459756,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-4355677640,-41216373523,-5819570255,178486551,553459756,0,969584206,0,0,[(6,3757169437)],[]⟩
 else ⟨-1463892615,-35608229634,-2817064093,0,553459756,0,1084151001,0,0,[(8,390947015)],[]⟩)
 else (if j < 234 then ⟨-1463892615,-74627596264,0,0,553459756,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2684946060,-38015036026,-4148838675,152631681,579314627,0,805807210,0,627382549,[(6,669290806)],[]⟩
 else ⟨-5709468145,-32325262887,-1408532047,0,553459756,0,874133591,0,0,[(6,600964425)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-52091422688,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨-459570071,-33033815088,-1863461019,57446259,644499215,0,731946307,0,344677554,[(6,743151709)],[]⟩)
 else (if j < 241 then ⟨0,-31307937056,0,0,553459756,0,794431852,0,0,[(6,680666164)],[]⟩
 else (if j < 242 then ⟨0,-40091389592,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨0,-29926049021,-356973103,44621638,663289584,0,731946307,0,267729827,[(6,743151709)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-5855570459,0,-7201943809,0,673186675,0,1191874692,0,0,[(3,435544552)],[]⟩
 else ⟨-23911990968,0,0,0,553459756,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-4391677844,-41598607183,-5777224283,0,692773219,0,803486436,0,0,[(3,685841287)],[]⟩
 else (if j < 288 then ⟨-4391677844,-106553896590,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨-2927785230,-38171927789,-4391677844,0,731946307,0,731946307,0,0,[(2,315505855),(5,427645853)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-2927785230,-59948952702,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨-1463892615,-35267665774,-2927785230,0,731946307,0,731946307,0,0,[(2,52151424),(5,691000284)],[]⟩)
 else (if j < 294 then ⟨-1463892615,-43438042997,0,0,553459756,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1463892615,-35267665774,-2927785230,0,731946307,0,731946307,0,0,[(10,743151709)],[]⟩
 else ⟨0,-32133174931,-1463892615,0,731946307,0,731946307,0,0,[(5,743151709)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-12179209116,-31405839557,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨0,-32133174931,-1463892615,0,731946307,0,731946307,0,0,[(10,743151709)],[]⟩)
 else (if j < 301 then ⟨0,-29003077365,0,0,704266023,0,731946307,0,0,[(5,785514677)],[]⟩
 else (if j < 302 then ⟨0,-28472644094,0,0,553459756,0,0,0,0,[],[]⟩
 else ⟨0,-29737561697,-446216378,44621638,677941286,0,731946307,0,267729827,[(10,743151709)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5594836676,0,-18949482019,938778045,536319971,553459756,2070181654,0,0,[],[]⟩
 else ⟨-12298442370,0,0,104563758,0,553459756,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨8078405954,-32573490338,-16197153434,804398391,670699625,553459756,1579435386,0,0,[(4,501824465)],[]⟩
 else (if j < 344 then ⟨12378933526,-141654063432,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨10381286280,-27742733382,-13670686038,692604856,782493160,553459756,1334727840,0,0,[(4,789067376)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨13842826140,-70080358156,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨12163641961,-23913236332,-11794874448,645876902,810173444,553459756,1155258037,0,0,[(4,959664246)],[]⟩)
 else (if j < 352 then ⟨15306718755,-45246527987,0,104563758,0,553459756,0,0,0,[],[]⟩
 else (if j < 353 then ⟨13375710720,-20586726157,-9971006717,573182602,901915414,553459756,1017863175,0,0,[(4,1285207803)],[]⟩
 else ⟨16770611370,-32097666596,0,104563758,0,553459756,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨16480863098,-15878642799,-7102614051,458357271,837853728,553459756,847832557,0,0,[(4,1320209563)],[]⟩
 else ⟨17976759396,-23571243797,0,104563758,0,553459756,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-9880070796,-3441914717,196469594,943371241,553459756,868189243,0,0,[(4,1767900893)],[]⟩
 else (if j < 392 then ⟨0,-17484912589,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨14657983085,0,-20516971207,736737750,738360266,0,2364622895,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-6019442566,0,0,104563758,0,553459756,0,0,0,[],[]⟩
 else (if j < 397 then ⟨7785664458,-33040377252,-16377028996,664924572,810173444,553459756,1851877629,0,0,[(3,396536952)],[]⟩
 else ⟨10915040911,-114064447833,0,104563758,0,553459756,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨9194196505,-29865071563,-14913136381,664924572,810173444,553459756,1379219644,0,0,[(3,612015931)],[]⟩
 else (if j < 404 then ⟨12378933526,-58453487201,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨10891063316,-26185180037,-13232992693,628882726,846215290,553459756,1140924056,0,0,[(3,923606498)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨13842826140,-38627663368,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨12011260599,-24297535640,-11985351151,664924572,810173444,553459756,871339749,0,0,[(3,1035550493)],[]⟩)
 else (if j < 412 then ⟨15306718755,-27982805143,0,104563758,0,553459756,0,0,0,[],[]⟩
 else (if j < 413 then ⟨14662046852,-19496804660,-9589767882,509642796,965455220,553459756,869417413,0,0,[(2,660449675),(3,1066797553)],[]⟩
 else ⟨16612095295,-20946926733,0,104563758,0,553459756,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨17719014808,-13218454167,-5774860235,233436052,1068218321,553459756,731946307,0,0,[(2,838391743)],[]⟩
 else ⟨17719014808,-15788139441,0,104563758,0,553459756,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-9299234714,-3441914717,133313272,1069683884,553459756,1031547827,0,0,[(3,1820935597)],[]⟩
 else (if j < 452 then ⟨0,-10472512841,0,0,104563758,553459756,0,0,0,[],[]⟩
 else ⟨17380389314,-29751867037,-17129601989,396436971,1078661045,0,2167123968,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨19715375019,-88981463336,0,104563758,0,0,0,0,0,[],[]⟩
 else ⟨14299016878,-25778800646,-14548470233,384337037,1054502590,286668997,1276284823,0,0,[(2,554866452)],[]⟩)
 else (if j < 460 then ⟨9561530853,-51999288615,0,442941273,0,553459756,0,0,0,[],[]⟩
 else (if j < 461 then ⟨16521886748,-21986314855,-13012309324,348120063,1126977954,253881371,975492239,0,0,[(2,751389225)],[]⟩
 else ⟨12378933526,-31032870338,0,104563758,0,553459756,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨16581945670,-20065500081,-11548416709,348120063,1126977954,338160941,731946307,0,0,[(2,1266663103)],[]⟩
 else ⟨13842826140,-23370678794,0,104563758,0,553459756,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨15554172323,-19482429045,-10515403162,419933240,1055164776,454523439,731946307,0,0,[(2,1577615236)],[]⟩
 else (if j < 472 then ⟨15148202681,-17998824612,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨14746783286,-18645134182,-9352728371,470136211,1004961805,553199608,893210277,0,0,[(2,1713720891)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨16255122193,-13838083499,0,104563758,0,553459756,0,0,0,[],[]⟩
 else ⟨16419295770,-15688298563,-7399509033,395900932,1068218321,553459756,1126123420,0,0,[(2,1663973268)],[]⟩)
 else (if j < 480 then ⟨17362041705,-10549862843,0,104563758,0,553459756,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-10101605098,-4036944491,218914394,1036016685,551636160,1563754889,0,0,[(2,1808267568)],[]⟩
 else ⟨0,-6709048011,0,0,104563758,553459756,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-20400149791,-14386014936,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨7307572814,-59657173891,0,1655539034,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-16865948621,-12499272454,0,0,0,1475098016,0,0,[],[]⟩
 else (if j < 520 then ⟨20192121396,-19727612128,0,0,0,110518483,0,0,0,[],[]⟩
 else ⟨0,-13690642932,-10612529973,0,0,0,1475098016,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨12928464770,-15775395973,0,0,0,538831664,0,0,0,[],[]⟩
 else ⟨0,-10515337243,-8725787491,0,0,0,1475098016,0,0,[],[]⟩)
 else (if j < 528 then ⟨13684310066,-14990742653,0,144192777,0,553459756,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7674939763,-7469836570,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨14791229578,-10628290426,0,63542515,0,553459756,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-5270994146,-6362917058,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨14439545546,-6999203285,0,0,0,553459756,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-4146926854,-5255997546,0,0,0,1475098016,0,0,[],[]⟩
 else (if j < 540 then ⟨5490894021,-4005541291,0,0,0,553459756,0,0,0,[],[]⟩
 else ⟨0,-3022859562,-4149078034,0,0,0,1475098016,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-3665726746,0,0,0,553459756,0,0,0,[],[]⟩
 else ⟨7710209460,-58449263951,0,1605209453,1313866677,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-16200505090,-12892211643,0,0,0,1475098016,0,0,[],[]⟩
 else (if j < 580 then ⟨21960417132,-15976323930,0,0,1269059132,0,0,0,0,[],[]⟩
 else ⟨0,-13025199401,-11005469161,0,0,0,1475098016,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨21464254370,-11688244511,0,0,1020166594,119043426,0,0,0,[],[]⟩
 else ⟨0,-9849893712,-9118726680,0,0,0,1475098016,0,0,[],[]⟩)
 else (if j < 588 then ⟨20785041905,-8812693949,0,0,837105239,227261720,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-6674588023,-7823418229,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨21939260999,-6007885162,0,0,718098212,240751234,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-4164074634,-6716498717,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨18780534181,-6180833655,0,0,774003833,418486498,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-3040007342,-5609579205,0,0,0,1475098016,0,0,[],[]⟩
 else (if j < 600 then ⟨16648095500,-4987515298,0,0,488872074,553459756,0,0,0,[],[]⟩
 else ⟨0,-1915940050,-4502659693,0,0,0,1475098016,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-1404818486,0,0,8573890,553459756,0,0,0,[],[]⟩
 else ⟨23161251052,-16179554133,0,352849,0,0,0,0,0,[],[⟨2,1,286,640699239⟩]⟩)
 else (if j < 641 then ⟨0,-12359755870,-11398408350,0,0,0,1475098016,0,0,[],[]⟩
 else (if j < 644 then ⟨24552246512,-13183158004,0,0,0,0,0,0,0,[],[⟨3,1,435,431339490⟩]⟩
 else ⟨0,-9184450181,-9511665869,0,0,0,1475098016,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨24178871941,-9705968784,0,0,0,138198767,0,0,0,[],[⟨2,1,286,537523665⟩]⟩
 else ⟨0,-6009144492,-8176999888,0,0,0,1475098016,0,0,[],[]⟩)
 else (if j < 652 then ⟨24371464833,-7279476588,0,0,0,188577327,0,0,0,[],[⟨2,1,286,512334386⟩]⟩
 else (if j < 653 then ⟨0,-3057155122,-7070080375,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨23461970937,-5340458700,0,0,0,247132899,0,0,0,[],[⟨2,1,286,494913851⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1933087830,-5963160863,0,0,0,1475098016,0,0,[],[]⟩
 else ⟨17694151871,-3691135016,0,0,0,298446116,0,0,0,[],[⟨2,1,286,499220382⟩]⟩)
 else (if j < 661 then ⟨0,-809020538,-4856241351,0,0,0,1475098016,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-4987474618,0,0,602599642,553459756,0,0,0,[],[⟨1,1,136,216396658⟩]⟩
 else ⟨24559110923,-12132460980,0,0,505247451,0,0,0,0,[],[⟨1,1,162,707998647⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨26023003538,-9705968784,0,0,505247451,0,0,0,0,[],[⟨1,1,162,707998647⟩]⟩
 else ⟨27020437728,-8445622649,0,0,841702101,0,0,0,0,[],[⟨1,1,162,488158603⟩]⟩)
 else (if j < 717 then ⟨22646073207,-5749487159,0,0,1125920309,162168850,0,0,0,[],[]⟩
 else (if j < 721 then ⟨13719582329,-4219497730,0,0,1147319184,215613036,0,0,0,[],[]⟩
 else ⟨0,-8068340592,0,0,1538381982,315051938,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨21531370768,-18355608882,0,35684182,0,0,0,0,0,[],[⟨1,2,186,1749918850⟩]⟩
 else (if j < 769 then ⟨22121847418,-17733531504,0,84156095,0,0,0,0,0,[],[⟨1,2,186,1830858961⟩]⟩
 else ⟨23215932868,-14799119916,0,0,0,0,0,0,0,[],[⟨1,2,186,1917154067⟩]⟩))
 else (if j < 777 then ⟨20229507707,-11712010412,0,0,0,0,0,0,0,[],[⟨1,2,186,1884341484⟩]⟩
 else (if j < 781 then ⟨11365559405,-10306873658,0,0,0,0,0,0,0,[],[⟨1,2,186,1971669813⟩]⟩
 else ⟨0,-14046962683,0,0,0,31314265,0,0,0,[],[⟨1,2,186,2395200004⟩]⟩))))))))

def p30_e18 : Book := ⟨30,true,false,-19908649420,-308177337095,5218795177,21295862937,1466666667,386833002641,553459756,104563758,⟨157,27,12,2,0,1,1,0⟩,p30_e18Rates⟩
def p30_e18Root : RootRates := ⟨117340705,938725641,24⟩

theorem p30_e18_upper : weightedUpper p30_e18 = -10211824000 := by decide +kernel

theorem p30_e18_private : PrivOK p30_e18 := by
  have a : groups.all (fun p => (p30_e18.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p30_e18Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p30_e18Test0 : p30_e18Keys0.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p30_e18Test2 : p30_e18Keys2.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p30_e18Test4 : p30_e18Keys4.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p30_e18Test6 : p30_e18Keys6.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p30_e18Test8 : p30_e18Keys8.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p30_e18Test10 : p30_e18Keys10.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p30_e18Test12 : p30_e18Keys12.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p30_e18Test14 : p30_e18Keys14.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p30_e18Test16 : p30_e18Keys16.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p30_e18Test18 : p30_e18Keys18.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p30_e18Test20 : p30_e18Keys20.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p30_e18Test22 : p30_e18Keys22.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p30_e18Test24 : p30_e18Keys24.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p30_e18Test26 : p30_e18Keys26.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p30_e18Test28 : p30_e18Keys28.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p30_e18Test30 : p30_e18Keys30.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p30_e18Test32 : p30_e18Keys32.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p30_e18Test34 : p30_e18Keys34.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p30_e18Test36 : p30_e18Keys36.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p30_e18Test38 : p30_e18Keys38.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p30_e18Test40 : p30_e18Keys40.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p30_e18Test42 : p30_e18Keys42.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p30_e18Test44 : p30_e18Keys44.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p30_e18Test46 : p30_e18Keys46.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p30_e18Test48 : p30_e18Keys48.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p30_e18Test50 : p30_e18Keys50.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p30_e18Test52 : p30_e18Keys52.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p30_e18Test54 : p30_e18Keys54.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p30_e18Test56 : p30_e18Keys56.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p30_e18Test58 : p30_e18Keys58.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p30_e18Test60 : p30_e18Keys60.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p30_e18Test62 : p30_e18Keys62.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p30_e18Test64 : p30_e18Keys64.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p30_e18Test66 : p30_e18Keys66.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p30_e18Test68 : p30_e18Keys68.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p30_e18Test70 : p30_e18Keys70.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p30_e18Test72 : p30_e18Keys72.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p30_e18Test74 : p30_e18Keys74.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p30_e18Test76 : p30_e18Keys76.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p30_e18Test78 : p30_e18Keys78.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p30_e18Test80 : p30_e18Keys80.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p30_e18Test82 : p30_e18Keys82.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p30_e18Test84 : p30_e18Keys84.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p30_e18Test86 : p30_e18Keys86.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p30_e18Test88 : p30_e18Keys88.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p30_e18Test90 : p30_e18Keys90.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p30_e18Test92 : p30_e18Keys92.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p30_e18Test94 : p30_e18Keys94.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p30_e18Test96 : p30_e18Keys96.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p30_e18Test98 : p30_e18Keys98.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p30_e18Test100 : p30_e18Keys100.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p30_e18Test102 : p30_e18Keys102.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p30_e18Test104 : p30_e18Keys104.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p30_e18Test106 : p30_e18Keys106.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p30_e18Test108 : p30_e18Keys108.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p30_e18Test110 : p30_e18Keys110.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p30_e18Test112 : p30_e18Keys112.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p30_e18Test114 : p30_e18Keys114.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p30_e18Test116 : p30_e18Keys116.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p30_e18Test118 : p30_e18Keys118.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p30_e18Test120 : p30_e18Keys120.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p30_e18Test122 : p30_e18Keys122.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p30_e18Test124 : p30_e18Keys124.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p30_e18Test126 : p30_e18Keys126.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p30_e18Test128 : p30_e18Keys128.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p30_e18Test130 : p30_e18Keys130.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p30_e18Test132 : p30_e18Keys132.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p30_e18Test134 : p30_e18Keys134.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p30_e18Test136 : p30_e18Keys136.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p30_e18Test138 : p30_e18Keys138.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p30_e18Test140 : p30_e18Keys140.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p30_e18Test142 : p30_e18Keys142.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p30_e18Test144 : p30_e18Keys144.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p30_e18Test146 : p30_e18Keys146.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p30_e18Test148 : p30_e18Keys148.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p30_e18Test150 : p30_e18Keys150.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p30_e18Test152 : p30_e18Keys152.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p30_e18Test154 : p30_e18Keys154.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p30_e18Test156 : p30_e18Keys156.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p30_e18Test158 : p30_e18Keys158.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel
private def p30_e18Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p30_e18Test160 : p30_e18Keys160.all (middleTest p30_e18 p30_e18Root) = true := by decide +kernel

theorem p30_e18_checked : MiddleChecked p30_e18 p30_e18Root := by
  apply middle_of_test
  rw [show groups = p30_e18Keys0 ++ p30_e18Keys2 ++ p30_e18Keys4 ++ p30_e18Keys6 ++ p30_e18Keys8 ++ p30_e18Keys10 ++ p30_e18Keys12 ++ p30_e18Keys14 ++ p30_e18Keys16 ++ p30_e18Keys18 ++ p30_e18Keys20 ++ p30_e18Keys22 ++ p30_e18Keys24 ++ p30_e18Keys26 ++ p30_e18Keys28 ++ p30_e18Keys30 ++ p30_e18Keys32 ++ p30_e18Keys34 ++ p30_e18Keys36 ++ p30_e18Keys38 ++ p30_e18Keys40 ++ p30_e18Keys42 ++ p30_e18Keys44 ++ p30_e18Keys46 ++ p30_e18Keys48 ++ p30_e18Keys50 ++ p30_e18Keys52 ++ p30_e18Keys54 ++ p30_e18Keys56 ++ p30_e18Keys58 ++ p30_e18Keys60 ++ p30_e18Keys62 ++ p30_e18Keys64 ++ p30_e18Keys66 ++ p30_e18Keys68 ++ p30_e18Keys70 ++ p30_e18Keys72 ++ p30_e18Keys74 ++ p30_e18Keys76 ++ p30_e18Keys78 ++ p30_e18Keys80 ++ p30_e18Keys82 ++ p30_e18Keys84 ++ p30_e18Keys86 ++ p30_e18Keys88 ++ p30_e18Keys90 ++ p30_e18Keys92 ++ p30_e18Keys94 ++ p30_e18Keys96 ++ p30_e18Keys98 ++ p30_e18Keys100 ++ p30_e18Keys102 ++ p30_e18Keys104 ++ p30_e18Keys106 ++ p30_e18Keys108 ++ p30_e18Keys110 ++ p30_e18Keys112 ++ p30_e18Keys114 ++ p30_e18Keys116 ++ p30_e18Keys118 ++ p30_e18Keys120 ++ p30_e18Keys122 ++ p30_e18Keys124 ++ p30_e18Keys126 ++ p30_e18Keys128 ++ p30_e18Keys130 ++ p30_e18Keys132 ++ p30_e18Keys134 ++ p30_e18Keys136 ++ p30_e18Keys138 ++ p30_e18Keys140 ++ p30_e18Keys142 ++ p30_e18Keys144 ++ p30_e18Keys146 ++ p30_e18Keys148 ++ p30_e18Keys150 ++ p30_e18Keys152 ++ p30_e18Keys154 ++ p30_e18Keys156 ++ p30_e18Keys158 ++ p30_e18Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p30_e18Test0, p30_e18Test2, p30_e18Test4, p30_e18Test6, p30_e18Test8, p30_e18Test10, p30_e18Test12, p30_e18Test14, p30_e18Test16, p30_e18Test18, p30_e18Test20, p30_e18Test22, p30_e18Test24, p30_e18Test26, p30_e18Test28, p30_e18Test30, p30_e18Test32, p30_e18Test34, p30_e18Test36, p30_e18Test38, p30_e18Test40, p30_e18Test42, p30_e18Test44, p30_e18Test46, p30_e18Test48, p30_e18Test50, p30_e18Test52, p30_e18Test54, p30_e18Test56, p30_e18Test58, p30_e18Test60, p30_e18Test62, p30_e18Test64, p30_e18Test66, p30_e18Test68, p30_e18Test70, p30_e18Test72, p30_e18Test74, p30_e18Test76, p30_e18Test78, p30_e18Test80, p30_e18Test82, p30_e18Test84, p30_e18Test86, p30_e18Test88, p30_e18Test90, p30_e18Test92, p30_e18Test94, p30_e18Test96, p30_e18Test98, p30_e18Test100, p30_e18Test102, p30_e18Test104, p30_e18Test106, p30_e18Test108, p30_e18Test110, p30_e18Test112, p30_e18Test114, p30_e18Test116, p30_e18Test118, p30_e18Test120, p30_e18Test122, p30_e18Test124, p30_e18Test126, p30_e18Test128, p30_e18Test130, p30_e18Test132, p30_e18Test134, p30_e18Test136, p30_e18Test138, p30_e18Test140, p30_e18Test142, p30_e18Test144, p30_e18Test146, p30_e18Test148, p30_e18Test150, p30_e18Test152, p30_e18Test154, p30_e18Test156, p30_e18Test158, p30_e18Test160]

end Erdos151.Order67.Master
