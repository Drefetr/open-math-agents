import order67_lean.master.Frontier35

/-! Integer prices for the exposed vertices at 35 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p35_front1Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,36610871996,0,188489529733,0,0,[],[]⟩
 else ⟨0,0,0,0,36610871996,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,36610871996,0,36610871996,455635973209,0,[(10,151878657736)],[]⟩
 else (if j < 57 then ⟨0,0,-73221743992,0,36610871996,0,102539142968,0,0,[(7,85950386764)],[]⟩
 else ⟨0,0,0,0,36610871996,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-73221743992,0,36610871996,0,36610871996,607514630946,0,[(9,151878657736)],[]⟩
 else ⟨0,-10326380245918,0,0,36610871996,0,188489529733,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-10207946081040,0,0,36610871996,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10326380245918,0,0,36610871996,0,38513310804,286635366204,0,[(9,149976218929)],[]⟩
 else ⟨-73221743992,0,-146443487985,0,36610871996,0,128910451357,0,0,[(5,59579078376)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-73221743992,0,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨-73221743992,0,-146443487985,0,36610871996,0,36610871996,759393288682,0,[(8,151878657736)],[]⟩)
 else (if j < 117 then ⟨0,-11260267369323,-73221743992,0,36610871996,0,188489529733,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-11260267369323,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,86811990901,54027021974,0,[(8,101677538832)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10256738966431,0,0,36610871996,0,188489529733,0,0,[],[]⟩
 else ⟨0,-10207946081040,0,0,36610871996,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10256738966431,0,0,36610871996,0,36610871996,151878657736,0,[(8,151878657736)],[]⟩
 else (if j < 169 then ⟨-146443487985,0,-225527155571,0,36610871996,0,188489529733,0,0,[],[]⟩
 else ⟨-146443487985,0,0,0,36610871996,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-146443487985,0,-219665231977,0,36610871996,0,239752955254,0,0,[(8,18984832217)],[]⟩
 else ⟨-73221743992,-12312588657606,-146443487985,0,36610871996,0,188489529733,0,0,[],[]⟩)
 else (if j < 174 then ⟨-73221743992,-12312588657606,0,0,36610871996,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-73221743992,-12312588657606,-146443487985,0,36610871996,0,139402276025,0,0,[(7,65090853316)],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,188489529733,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-11260267369323,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,69157131684,75933497661,0,[(7,119332398049)],[]⟩)
 else (if j < 181 then ⟨0,-10207946081040,0,0,36610871996,0,252862511467,0,0,[(7,129344288975)],[]⟩
 else (if j < 182 then ⟨0,-10207946081040,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-10207946081040,0,0,36610871996,0,36610871996,0,0,[(7,151878657736)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-219665231977,0,-602506215036,0,36610871996,0,188489529733,0,0,[],[]⟩
 else ⟨-219665231977,0,0,0,36610871996,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-219665231977,0,-292886975969,0,36610871996,0,380690144788,151878657736,0,[],[]⟩
 else (if j < 229 then ⟨-146443487985,-12958110907892,-225527155571,0,36610871996,0,188489529733,0,0,[],[]⟩
 else ⟨-146443487985,-12958110907892,0,0,36610871996,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-146443487985,-12958110907892,-219665231977,0,36610871996,0,239747812918,0,0,[(8,18984832217)],[]⟩
 else ⟨-73221743992,-12312588657606,-146443487985,0,36610871996,0,188489529733,0,0,[],[]⟩)
 else (if j < 234 then ⟨-73221743992,-12312588657606,0,0,36610871996,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-73221743992,-12312588657606,-146443487985,0,36610871996,0,121367352749,0,0,[(6,75939328868)],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,88214078507,0,0,[(6,100275451225)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-11260267369323,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,55917829221,36036914388,0,[(6,132571700512)],[]⟩)
 else (if j < 241 then ⟨0,-10207946081040,0,0,36610871996,0,173223047129,0,0,[(6,150901670471)],[]⟩
 else (if j < 242 then ⟨0,-10207946081040,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-10207946081040,0,0,36610871996,0,36610871996,0,0,[(6,177191767359)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-292886975969,0,-979485274501,0,36610871996,0,188489529733,0,0,[],[]⟩
 else ⟨-292886975969,0,0,0,36610871996,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-219665231977,-13732281557347,-602506215036,0,36610871996,0,188489529733,0,0,[],[]⟩
 else (if j < 288 then ⟨-219665231977,-13732281557347,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨-146443487985,-12958110907892,-225527155571,0,36610871996,0,188489529733,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-146443487985,-12958110907892,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨-73221743992,-12312588657606,-146443487985,0,36610871996,0,89191065773,0,0,[(3,99298463960)],[]⟩)
 else (if j < 294 then ⟨-73221743992,-12312588657606,0,0,36610871996,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-73221743992,-12312588657606,-146443487985,0,36610871996,0,87380952514,555449798978,0,[(10,101108577219)],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,36610871996,0,0,[(2,2930961797),(4,148947695939)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-11260267369323,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-11260267369323,-73221743992,0,36610871996,0,36610871996,759393288682,0,[(10,151878657736)],[]⟩)
 else (if j < 301 then ⟨0,-10207946081040,0,0,36610871996,0,36610871996,0,0,[(5,167254693233)],[]⟩
 else (if j < 302 then ⟨0,-10207946081040,0,0,36610871996,0,0,0,0,[],[]⟩
 else ⟨0,-10207946081040,0,0,36610871996,0,47034512997,420536119865,0,[(10,141455016736)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4928746988937,0,-2275341750033,74136296518,103007618032,0,188489529733,0,0,[],[]⟩
 else ⟨9744121926675,0,0,12214429300,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4370812320258,-10129154439739,-1854029739234,79809104109,108680425623,36610871996,188489529733,0,0,[],[]⟩
 else (if j < 344 then ⟨-570456376627,-2882071593943,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨4489416524984,-9287081434052,-1724079919325,74136296518,103007618032,36610871996,72109604331,0,0,[(3,116379925402)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-1347170201647,-2326058079236,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨4879182414475,-7699313795259,-1255177993459,34568278330,145541845138,36610871996,121909930279,0,0,[(4,163807233724)],[]⟩)
 else (if j < 352 then ⟨-2645424810496,-1816988673853,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5228950385110,-6437917666924,-905410022824,0,188489529733,36610871996,63095693683,0,0,[(4,232410866192)],[]⟩
 else ⟨9256063409141,-8841236681959,0,36610871996,0,36610871996,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5302172129102,-5696906312383,-832188278832,0,188489529733,36610871996,36610871996,0,0,[(4,265609239210)],[]⟩
 else ⟨9329285153133,-5841709710134,0,36610871996,0,36610871996,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5072552207946,-758966534840,0,188489529733,36610871996,36610871996,0,0,[(4,298807612228)],[]⟩
 else (if j < 392 then ⟨0,-3744428486167,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨4855525244945,0,-3064351281625,74136296518,0,0,634209985610,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨9670900182683,0,0,12214429300,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4928746988937,-10736047849847,-2298032980400,74136296518,114353233215,0,740506346242,0,0,[],[]⟩
 else ⟨2278351746461,-3613766771068,0,12214429300,0,36610871996,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4370812320258,-10143578378193,-1854029739234,79809104109,108680425623,36610871996,473839831267,0,0,[],[]⟩
 else (if j < 404 then ⟨2212578256902,-2896495532397,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨4805960670483,-8491494642077,-1328399737451,34568278330,153921251402,36610871996,248060875977,0,0,[(3,112732917506)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨9109619921156,-12326557848705,0,36610871996,0,36610871996,0,0,0,[],[]⟩
 else ⟨5155728641117,-7110602410372,-978631766817,0,188489529733,36610871996,127308403723,0,0,[(3,216192459888)],[]⟩)
 else (if j < 412 then ⟨9182841665148,-7979040586230,0,36610871996,0,36610871996,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5228950385110,-6437917666924,-905410022824,0,188489529733,36610871996,43762667761,0,0,[(3,260456957245)],[]⟩
 else ⟨9353649179923,-5111345720817,0,12214429300,0,36610871996,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5302172129102,-5689531267411,-832188278832,0,188489529733,36610871996,63537927755,0,0,[(3,304721454602)],[]⟩
 else ⟨9426870923916,-3297124109357,0,12214429300,0,36610871996,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5239330463954,-758966534840,0,188489529733,36610871996,37252571415,0,0,[(3,348985951959)],[]⟩
 else (if j < 452 then ⟨0,-1980331031458,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨4855525244945,-11571573097899,-2652320809499,74136296518,103007618032,0,1236071376079,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4836227148611,-4345461948192,0,12214429300,0,0,0,0,0,[],[]⟩
 else ⟨5285151427614,-9770359581941,-1740735092019,29585741683,123427869037,0,630172996451,0,0,[],[]⟩)
 else (if j < 460 then ⟨5274084918522,-3628190709522,0,12214429300,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5290536040512,-8609784851031,-1169872590749,5599666994,164388077397,16232858038,313510029496,0,0,[(1,158880886623)],[]⟩
 else ⟨9817343670668,-9939530087084,0,12214429300,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5082506897125,-7816938274041,-1051853510809,0,182816722141,36610871996,205056248882,0,0,[(2,195101262462)],[]⟩
 else ⟨9109619921156,-7000233618506,0,36610871996,0,36610871996,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5155728641117,-7110602410372,-978631766817,0,188489529733,36610871996,86337749590,0,0,[(2,250152393314)],[]⟩
 else (if j < 472 then ⟨9280427435931,-4612003073452,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨5228950385110,-6437917666924,-905410022824,0,188489529733,36610871996,36610871996,0,0,[(2,316549139350)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9353649179923,-3065412484549,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else ⟨5302172129102,-5856309523419,-832188278832,0,188489529733,36610871996,43022974333,0,0,[(2,382945885385)],[]⟩)
 else (if j < 480 then ⟨9426870923916,-1871212994193,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5406108719961,-758966534840,0,188489529733,36610871996,45986484535,0,0,[(5,179737052568)],[]⟩
 else ⟨0,-798470359522,0,0,12214429300,36610871996,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10073934514253,-2174715723413,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨-2517532877305,-40692379997428,0,1535768561799,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9341934314324,-1797736663948,0,0,0,188489529733,0,0,[],[]⟩
 else (if j < 520 then ⟨9841837361079,-8479781246853,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8609934114395,-1420757604483,0,0,0,188489529733,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9915059105071,-5390903774860,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7877933914466,-1051853510809,0,0,0,188489529733,0,0,[],[]⟩)
 else (if j < 528 then ⟨9207205691939,-3923371728489,0,12214429300,0,36610871996,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7145933714537,-978631766817,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨9301275830026,-2476501369286,0,0,0,36610871996,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6413933514608,-905410022824,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨9374497574019,-1452945623094,0,0,0,36610871996,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5681933314679,-832188278832,0,0,0,188489529733,0,0,[],[]⟩
 else (if j < 540 then ⟨6835471284849,-340442373307,0,0,0,36610871996,0,0,0,[],[]⟩
 else ⟨0,-5280000000000,-758966534840,0,0,0,188489529733,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-39390132177,0,0,0,36610871996,0,0,0,[],[]⟩
 else ⟨-6084039888115,-51673533562634,0,1981581938150,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9623566847101,-1797736663948,0,0,0,188489529733,0,0,[],[]⟩
 else (if j < 580 then ⟨8446046820217,-7570938469685,0,174473817608,0,0,0,0,0,[],[]⟩
 else ⟨0,-8891566647173,-1420757604483,0,0,0,188489529733,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9837126081160,-2885365718907,0,9741627989,0,0,0,0,0,[],[]⟩
 else ⟨0,-8159566447244,-1051853510809,0,0,0,188489529733,0,0,[],[]⟩)
 else (if j < 588 then ⟨9271019660100,-2081769493228,0,0,114492257802,34820639743,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7427566247315,-978631766817,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨9301275830026,-1608504732900,0,1790232253,167357286234,36610871996,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6695566047386,-905410022824,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨9369320008520,-1184191756937,0,4379015002,239731499728,36610871996,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5963565847457,-832188278832,0,0,0,188489529733,0,0,[],[]⟩
 else (if j < 600 then ⟨9555563042067,-623851456471,0,0,262262417054,31871632926,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-758966534840,0,0,0,188489529733,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-240000000000,0,0,253610314657,36610871996,0,0,0,[],[]⟩
 else ⟨10461763892324,-5785116038251,0,94394485273,0,0,0,0,0,[],[⟨1,2,122,229180402238⟩]⟩)
 else (if j < 641 then ⟨0,-9173199179950,-1420757604483,0,0,0,188489529733,0,0,[],[]⟩
 else (if j < 644 then ⟨11233279950623,-2685215438228,0,0,0,0,0,0,0,[],[⟨1,2,122,238657330217⟩]⟩
 else ⟨0,-8441198980021,-1051853510809,0,0,0,188489529733,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10342682479941,-1965488697287,0,0,0,0,0,0,0,[],[⟨2,1,286,118133876959⟩]⟩
 else ⟨0,-7709198780092,-978631766817,0,0,0,188489529733,0,0,[],[]⟩)
 else (if j < 652 then ⟨9959096716377,-1525450888726,0,0,0,22500865063,0,0,0,[],[⟨2,1,286,115870474862⟩]⟩
 else (if j < 653 then ⟨0,-6977198580163,-905410022824,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨10169743953147,-1002857818682,0,0,0,16909640230,0,0,0,[],[⟨2,1,286,124404140234⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6245198380234,-832188278832,0,0,0,188489529733,0,0,[],[]⟩
 else ⟨9689179703458,-528607744567,0,0,0,14205644500,0,0,0,[],[⟨2,1,286,134011470746⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-758966534840,0,0,0,188489529733,0,0,[],[]⟩
 else (if j < 701 then ⟨0,45491871693,0,0,0,0,0,0,0,[],[⟨2,1,286,127267351346⟩]⟩
 else ⟨10728657181065,-3227611251430,0,0,0,0,0,0,0,[],[⟨1,2,156,84037912854⟩,⟨1,1,162,238723212289⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨10970037878723,-2245771093812,0,0,0,0,0,0,0,[],[⟨1,2,156,210157128104⟩,⟨1,1,162,70564258623⟩]⟩
 else ⟨10671786051667,-1893251660672,0,0,0,0,0,0,0,[],[⟨1,1,162,305141729306⟩]⟩)
 else (if j < 717 then ⟨10807409080496,-1567853426889,0,0,0,0,0,0,0,[],[⟨1,1,162,336342371724⟩]⟩
 else (if j < 721 then ⟨9666062957455,-1568069492648,0,14077406877,373633610268,0,0,0,0,[],[]⟩
 else ⟨0,-1045121736290,0,7211969227,358635619335,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3496464245505,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10216597408005,-3474501396420,0,0,0,0,0,0,0,[],[⟨1,2,186,412002364671⟩]⟩
 else ⟨9850823962028,-3580931586300,0,18886521822,0,1171490458,0,0,0,[],[⟨1,2,186,444475770220⟩]⟩))
 else (if j < 777 then ⟨9321578053461,-3296897804788,0,52957206177,0,0,0,0,0,[],[⟨1,2,186,406840601976⟩]⟩
 else (if j < 781 then ⟨7808850487450,-3111964497378,0,98522976267,0,0,0,0,0,[],[⟨1,2,186,358840739426⟩]⟩
 else ⟨0,-3543127147468,0,140816266389,0,0,0,0,0,[],[⟨1,2,186,366000099964⟩]⟩))))))))

def p35_front1 : Book := ⟨35,true,false,83135080425913,-112920398701718,15035281432371,157740581331,5179975986814,696195213078234,36610871996,12214429300,⟨91,17,16,1,0,0,0,6⟩,p35_front1Rates⟩
def p35_front1Root : AcrossRates := ⟨0,0,0,1280000000000,-2266712072972,2266712072972,4,24⟩
def p35_front1Ext : FrontRates := ⟨120000000000,2266712072972,0,8895616200394⟩

theorem p35_front1_upper : weightedUpper p35_front1 = -4093469499303 := by decide +kernel

theorem p35_front1_private : PrivOK p35_front1 := by
  have a : groups.all (fun p => (p35_front1.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_front1Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_front1Test0 : p35_front1Keys0.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_front1Test2 : p35_front1Keys2.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_front1Test4 : p35_front1Keys4.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_front1Test6 : p35_front1Keys6.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_front1Test8 : p35_front1Keys8.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_front1Test10 : p35_front1Keys10.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_front1Test12 : p35_front1Keys12.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_front1Test14 : p35_front1Keys14.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_front1Test16 : p35_front1Keys16.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_front1Test18 : p35_front1Keys18.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_front1Test20 : p35_front1Keys20.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_front1Test22 : p35_front1Keys22.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_front1Test24 : p35_front1Keys24.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_front1Test26 : p35_front1Keys26.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_front1Test28 : p35_front1Keys28.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_front1Test30 : p35_front1Keys30.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_front1Test32 : p35_front1Keys32.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_front1Test34 : p35_front1Keys34.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_front1Test36 : p35_front1Keys36.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_front1Test38 : p35_front1Keys38.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_front1Test40 : p35_front1Keys40.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_front1Test42 : p35_front1Keys42.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_front1Test44 : p35_front1Keys44.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_front1Test46 : p35_front1Keys46.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_front1Test48 : p35_front1Keys48.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_front1Test50 : p35_front1Keys50.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_front1Test52 : p35_front1Keys52.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_front1Test54 : p35_front1Keys54.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_front1Test56 : p35_front1Keys56.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_front1Test58 : p35_front1Keys58.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_front1Test60 : p35_front1Keys60.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_front1Test62 : p35_front1Keys62.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_front1Test64 : p35_front1Keys64.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_front1Test66 : p35_front1Keys66.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_front1Test68 : p35_front1Keys68.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_front1Test70 : p35_front1Keys70.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_front1Test72 : p35_front1Keys72.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_front1Test74 : p35_front1Keys74.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_front1Test76 : p35_front1Keys76.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_front1Test78 : p35_front1Keys78.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_front1Test80 : p35_front1Keys80.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_front1Test82 : p35_front1Keys82.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_front1Test84 : p35_front1Keys84.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_front1Test86 : p35_front1Keys86.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_front1Test88 : p35_front1Keys88.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_front1Test90 : p35_front1Keys90.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_front1Test92 : p35_front1Keys92.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_front1Test94 : p35_front1Keys94.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_front1Test96 : p35_front1Keys96.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_front1Test98 : p35_front1Keys98.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_front1Test100 : p35_front1Keys100.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_front1Test102 : p35_front1Keys102.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_front1Test104 : p35_front1Keys104.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_front1Test106 : p35_front1Keys106.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_front1Test108 : p35_front1Keys108.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_front1Test110 : p35_front1Keys110.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_front1Test112 : p35_front1Keys112.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_front1Test114 : p35_front1Keys114.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_front1Test116 : p35_front1Keys116.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_front1Test118 : p35_front1Keys118.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_front1Test120 : p35_front1Keys120.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_front1Test122 : p35_front1Keys122.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_front1Test124 : p35_front1Keys124.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_front1Test126 : p35_front1Keys126.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_front1Test128 : p35_front1Keys128.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_front1Test130 : p35_front1Keys130.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_front1Test132 : p35_front1Keys132.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_front1Test134 : p35_front1Keys134.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_front1Test136 : p35_front1Keys136.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_front1Test138 : p35_front1Keys138.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_front1Test140 : p35_front1Keys140.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_front1Test142 : p35_front1Keys142.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_front1Test144 : p35_front1Keys144.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_front1Test146 : p35_front1Keys146.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_front1Test148 : p35_front1Keys148.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_front1Test150 : p35_front1Keys150.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_front1Test152 : p35_front1Keys152.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_front1Test154 : p35_front1Keys154.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_front1Test156 : p35_front1Keys156.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_front1Test158 : p35_front1Keys158.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel
private def p35_front1Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_front1Test160 : p35_front1Keys160.all (frontier35Test p35_front1 p35_front1Root p35_front1Ext) = true := by decide +kernel

theorem p35_front1_checked : Frontier35Checked p35_front1 p35_front1Root p35_front1Ext := by
  apply frontier35_of_test
  rw [show groups = p35_front1Keys0 ++ p35_front1Keys2 ++ p35_front1Keys4 ++ p35_front1Keys6 ++ p35_front1Keys8 ++ p35_front1Keys10 ++ p35_front1Keys12 ++ p35_front1Keys14 ++ p35_front1Keys16 ++ p35_front1Keys18 ++ p35_front1Keys20 ++ p35_front1Keys22 ++ p35_front1Keys24 ++ p35_front1Keys26 ++ p35_front1Keys28 ++ p35_front1Keys30 ++ p35_front1Keys32 ++ p35_front1Keys34 ++ p35_front1Keys36 ++ p35_front1Keys38 ++ p35_front1Keys40 ++ p35_front1Keys42 ++ p35_front1Keys44 ++ p35_front1Keys46 ++ p35_front1Keys48 ++ p35_front1Keys50 ++ p35_front1Keys52 ++ p35_front1Keys54 ++ p35_front1Keys56 ++ p35_front1Keys58 ++ p35_front1Keys60 ++ p35_front1Keys62 ++ p35_front1Keys64 ++ p35_front1Keys66 ++ p35_front1Keys68 ++ p35_front1Keys70 ++ p35_front1Keys72 ++ p35_front1Keys74 ++ p35_front1Keys76 ++ p35_front1Keys78 ++ p35_front1Keys80 ++ p35_front1Keys82 ++ p35_front1Keys84 ++ p35_front1Keys86 ++ p35_front1Keys88 ++ p35_front1Keys90 ++ p35_front1Keys92 ++ p35_front1Keys94 ++ p35_front1Keys96 ++ p35_front1Keys98 ++ p35_front1Keys100 ++ p35_front1Keys102 ++ p35_front1Keys104 ++ p35_front1Keys106 ++ p35_front1Keys108 ++ p35_front1Keys110 ++ p35_front1Keys112 ++ p35_front1Keys114 ++ p35_front1Keys116 ++ p35_front1Keys118 ++ p35_front1Keys120 ++ p35_front1Keys122 ++ p35_front1Keys124 ++ p35_front1Keys126 ++ p35_front1Keys128 ++ p35_front1Keys130 ++ p35_front1Keys132 ++ p35_front1Keys134 ++ p35_front1Keys136 ++ p35_front1Keys138 ++ p35_front1Keys140 ++ p35_front1Keys142 ++ p35_front1Keys144 ++ p35_front1Keys146 ++ p35_front1Keys148 ++ p35_front1Keys150 ++ p35_front1Keys152 ++ p35_front1Keys154 ++ p35_front1Keys156 ++ p35_front1Keys158 ++ p35_front1Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_front1Test0, p35_front1Test2, p35_front1Test4, p35_front1Test6, p35_front1Test8, p35_front1Test10, p35_front1Test12, p35_front1Test14, p35_front1Test16, p35_front1Test18, p35_front1Test20, p35_front1Test22, p35_front1Test24, p35_front1Test26, p35_front1Test28, p35_front1Test30, p35_front1Test32, p35_front1Test34, p35_front1Test36, p35_front1Test38, p35_front1Test40, p35_front1Test42, p35_front1Test44, p35_front1Test46, p35_front1Test48, p35_front1Test50, p35_front1Test52, p35_front1Test54, p35_front1Test56, p35_front1Test58, p35_front1Test60, p35_front1Test62, p35_front1Test64, p35_front1Test66, p35_front1Test68, p35_front1Test70, p35_front1Test72, p35_front1Test74, p35_front1Test76, p35_front1Test78, p35_front1Test80, p35_front1Test82, p35_front1Test84, p35_front1Test86, p35_front1Test88, p35_front1Test90, p35_front1Test92, p35_front1Test94, p35_front1Test96, p35_front1Test98, p35_front1Test100, p35_front1Test102, p35_front1Test104, p35_front1Test106, p35_front1Test108, p35_front1Test110, p35_front1Test112, p35_front1Test114, p35_front1Test116, p35_front1Test118, p35_front1Test120, p35_front1Test122, p35_front1Test124, p35_front1Test126, p35_front1Test128, p35_front1Test130, p35_front1Test132, p35_front1Test134, p35_front1Test136, p35_front1Test138, p35_front1Test140, p35_front1Test142, p35_front1Test144, p35_front1Test146, p35_front1Test148, p35_front1Test150, p35_front1Test152, p35_front1Test154, p35_front1Test156, p35_front1Test158, p35_front1Test160]

end Erdos151.Order67.Master
