import order67_lean.master.SevenFront37

/-! Integer prices for H = 37 at 30 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e30T30Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,73179396985,0,77901356118,507684597833,0,[(10,203789934443)],[]⟩
 else (if j < 57 then ⟨0,0,-146358793970,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-146358793970,0,73179396985,0,158780220956,0,0,[(9,115919736600),(10,6991333005)],[]⟩
 else ⟨0,-239261105528,0,0,73179396985,0,281691290561,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-239261105528,0,0,73179396985,0,73209990373,346116955097,0,[(9,208481300189)],[]⟩
 else ⟨-146358793970,0,-292717587940,0,73179396985,0,281691290561,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-146358793970,0,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨-146358793970,0,-292717587940,0,73179396985,0,243137645698,0,0,[(10,69616717230)],[]⟩)
 else (if j < 117 then ⟨0,-1428541865919,-146358793970,0,73179396985,0,281691290561,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-1428541865919,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,144611762458,0,0,[(8,128802160794),(10,8277367310)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-92902311558,0,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-92902311558,0,0,73179396985,0,73179396985,137880402010,0,[(8,208511893576)],[]⟩
 else (if j < 169 then ⟨-292717587940,0,-736771223092,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨-292717587940,0,0,0,73179396985,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-292717587940,0,-439076381910,0,73179396985,0,356943187254,0,0,[(8,34892923143)],[]⟩
 else ⟨-146358793970,-2910540214250,-292717587940,0,73179396985,0,281691290561,0,0,[],[]⟩)
 else (if j < 174 then ⟨-146358793970,-2910540214250,0,0,73179396985,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-146358793970,-2910540214250,-292717587940,0,73179396985,0,217167272019,0,0,[(10,69616717230)],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,281691290561,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-1428541865919,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,122553573191,773062143,0,[(7,159137717370)],[]⟩)
 else (if j < 181 then ⟨0,0,0,0,73179396985,0,281691290561,0,0,[],[]⟩
 else (if j < 182 then ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,53456482412,0,0,73179396985,0,73179396985,0,0,[(7,212305144883)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-439076381910,0,-1300153804215,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨-439076381910,0,0,0,73179396985,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-439076381910,0,-585435175879,0,73179396985,0,562343551974,137880402010,0,[],[]⟩
 else (if j < 229 then ⟨-292717587940,-3745000531339,-736771223092,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨-292717587940,-3745000531339,0,0,73179396985,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-292717587940,-3745000531339,-439076381910,0,73179396985,0,364689551174,0,0,[(8,34892923143)],[]⟩
 else ⟨-146358793970,-2910540214250,-292717587940,0,73179396985,0,281691290561,0,0,[],[]⟩)
 else (if j < 234 then ⟨-146358793970,-2910540214250,0,0,73179396985,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-146358793970,-2910540214250,-292717587940,0,73179396985,0,190215961936,0,0,[(5,51676907098),(11,39798421528)],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,281691290561,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1428541865919,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,103823877492,0,0,[(6,177231496867),(9,635916203)],[]⟩)
 else (if j < 241 then ⟨0,0,0,0,73179396985,0,281691290561,0,0,[],[]⟩
 else (if j < 242 then ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,53456482412,0,0,73179396985,0,73179396985,0,0,[(6,230997080767)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-585435175879,0,-1863536385337,0,73179396985,0,281691290561,0,0,[],[]⟩
 else ⟨-585435175879,0,0,0,73179396985,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-439076381910,-5247338735884,-1300153804215,0,73179396985,0,281691290561,0,0,[],[]⟩
 else (if j < 288 then ⟨-439076381910,-5247338735884,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨-292717587940,-3935504051913,-736771223092,0,73179396985,0,281691290561,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-292717587940,-3935504051913,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨-146358793970,-2910540214250,-292717587940,0,73179396985,0,281691290561,0,0,[],[]⟩)
 else (if j < 294 then ⟨-146358793970,-2910540214250,0,0,73179396985,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-146358793970,-2910540214250,-292717587940,0,73179396985,0,149554293756,669281528184,0,[(10,132136996806)],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,281691290561,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1428541865919,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,-1428541865919,-146358793970,0,73179396985,0,73179396985,1116160238317,0,[(10,208511893576)],[]⟩)
 else (if j < 301 then ⟨0,0,0,0,73179396985,0,281691290561,0,0,[],[]⟩
 else (if j < 302 then ⟨0,0,0,0,73179396985,0,0,0,0,[],[]⟩
 else ⟨0,0,0,0,73179396985,0,73179396985,862982962305,0,[(10,208511893576)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-6084852753654,0,-2513025274279,39132347976,133904713815,0,1031884530489,0,0,[],[]⟩
 else ⟨-945619899497,0,0,26728241206,596120606465,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-7223473398364,-11852960127567,-1896162962164,53395983841,161453921579,73179396985,844547257580,0,0,[],[]⟩
 else (if j < 344 then ⟨-799261105528,-5637139682620,0,26728241206,509128813098,0,0,0,0,[],[]⟩
 else ⟨-7191223691315,-11235525842738,-1643138803861,67659619706,166963763132,73179396985,650166257421,0,0,[(6,11853427646)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-652902311558,-4108125971940,0,26728241206,440013083176,0,0,0,0,[],[]⟩
 else ⟨-7158973984265,-10618091557909,-1610889096812,81923255571,177983446237,73179396985,206728085382,0,0,[(1,351995899894)],[]⟩)
 else (if j < 352 then ⟨-1005553336037,-3107811944813,0,27474136070,389756022474,27474136070,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-6680877928614,-8935238369649,-1152034375018,40456097861,235532525862,73179396985,335738581013,0,0,[(4,239819697157)],[]⟩
 else ⟨-1413989690663,-2144140345136,0,21600895953,360841617021,56388541524,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-6387185281446,-7812478674769,-895175191150,22039366211,231124652620,73179396985,171965123836,0,0,[(4,346417422450)],[]⟩
 else ⟨-1575157638593,-1052767999356,0,14528304121,317607097567,73179396985,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6624511557789,-660658932336,0,281691290561,73179396985,73179396985,0,0,[(3,115173826592),(10,93338066984)],[]⟩
 else (if j < 392 then ⟨0,0,0,0,255870614587,73179396985,0,0,0,[],[]⟩
 else ⟨-5918152763819,0,-3142438534956,0,0,0,808141394801,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-1640166846117,0,0,95251760287,655917341986,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-5771793969849,-11662088078131,-1965172402621,0,195076428002,0,1080239802815,0,0,[],[]⟩
 else ⟨-945619899497,-7146187470554,0,26728241206,552949864623,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-6354823018824,-11137508289096,-1604016630357,20875445728,199484301244,35149017320,779474618504,0,0,[],[]⟩
 else (if j < 404 then ⟨-799261105528,-5317974047100,0,26728241206,467223240163,0,0,0,0,[],[]⟩
 else ⟨-6570233627544,-10231880265851,-1334251573059,22039366211,243315224978,57177644747,434668323587,0,0,[(1,275447458344)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨-662307848608,-3493468337286,0,7073957679,410156200866,7073957679,0,0,0,[],[]⟩
 else ⟨-6904202058015,-9917468760719,-1356117170561,50076764790,231614525772,73179396985,409796694491,0,0,[],[]⟩)
 else (if j < 412 then ⟨-1286576815304,-2503380951268,0,0,370210021297,47020137248,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-6357229145729,-8062423430873,-953376520276,0,261917813144,73179396985,215940164907,0,0,[(3,371974668563)],[]⟩
 else ⟨-1465135115350,-1971333177515,0,21600895953,329483151183,58945812758,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-6300998508823,-7472199642398,-852081804838,11266019633,270425270928,73179396985,136770373573,0,0,[(2,144920916988)],[]⟩
 else ⟨-1517044422110,-4534899346864,0,0,0,73179396985,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6478152763819,-660658932336,0,274180610806,73179396985,97625883682,0,0,[(3,420240963903)],[]⟩
 else (if j < 452 then ⟨0,-2405914669694,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-7276760307475,-16907320247939,-5255662839948,169825942957,111865347604,0,1651373765308,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-1791781400646,-9645479988158,0,55886687338,603917722826,29158446132,0,0,0,[],[]⟩
 else ⟨-5925298232184,-12257210572046,-2407034586825,19188032792,262503257770,0,1197826098634,0,0,[],[]⟩)
 else (if j < 460 then ⟨-945619899497,-6757459779621,0,26728241206,502349034761,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-5848711908924,-10761897953114,-1519200363356,0,262503257770,13954795815,707405643057,0,0,[],[]⟩
 else ⟨-799261105528,-14159670152831,0,26728241206,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-6801115758760,-10233692407583,-1321678620761,18896128136,262795162425,73179396985,462623949474,0,0,[(11,23609990018)],[]⟩
 else ⟨-1956120804020,-9164917683378,0,0,0,73179396985,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-6503587939698,-8852240483366,-1099735314246,0,281691290561,73179396985,270624540211,0,0,[(2,356971062156)],[]⟩
 else (if j < 472 then ⟨-1809762010050,-6309966020802,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-6371238351746,-8033753464354,-960381123285,1751150752,276181449009,73179396985,125377694746,0,0,[(2,454770508399)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨-1663403216080,-4364545314427,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-6387185281446,-7586007739473,-895175191150,22039366211,259651924350,73179396985,73179396985,0,0,[(2,500461062028)],[]⟩)
 else (if j < 480 then ⟨-1517044422110,-2641713725883,0,0,0,73179396985,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6655872702271,-660658932336,0,281691290561,73179396985,73179396985,0,0,[(2,561186378858)],[]⟩
 else ⟨0,-948000335982,0,0,0,73179396985,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-5918152763819,-12966107323883,-3142438534956,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨-2546925729174,-7301423806826,0,67304853456,0,67304853456,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-5771793969849,-11931307491955,-2579055953833,0,0,0,281691290561,0,0,[],[]⟩
 else (if j < 520 then ⟨-5741396884943,-4889482756934,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-5625435175879,-10896507660026,-2015673372710,0,0,0,281691290561,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-5255759566547,-3958248483072,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-5479076381910,-9861707828098,-1518984112987,0,0,0,281691290561,0,0,[],[]⟩)
 else (if j < 528 then ⟨-4830395861478,-3786123612600,0,34504972881,0,73179396985,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-5332717587940,-8826907996169,-1099735314246,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨-4659687560282,-2373775575552,0,0,0,73179396985,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-5186358793970,-7935037467747,-953376520276,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨-1663403216080,-2572838840938,0,0,0,73179396985,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-5040000000000,-7081527433692,-807017726306,0,0,0,281691290561,0,0,[],[]⟩
 else (if j < 540 then ⟨-1517044422110,-1221824510148,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨0,-6228017399636,-660658932336,0,0,0,281691290561,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-733631984,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-3946302329073,-5820717030795,0,0,0,73179396985,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-5771793969849,-12065917198866,-2579055953833,0,0,0,281691290561,0,0,[],[]⟩
 else (if j < 580 then ⟨-5127294263746,-14459807025282,0,403078742767,0,73179396985,0,0,0,[],[]⟩
 else ⟨-5625435175879,-11031117366938,-2025312150649,0,0,0,281691290561,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-2480989869933,-3958248483072,0,0,0,73179396985,0,0,0,[],[]⟩
 else ⟨-5479076381910,-9996317535010,-1563062845409,0,0,0,281691290561,0,0,[],[]⟩)
 else (if j < 588 then ⟨-2028824725262,-3492201746323,0,18175980310,259971457881,73179396985,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-5332717587940,-8961517703081,-1100813540168,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨-1809762010050,-2373775575552,0,0,322449865607,73179396985,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-5186358793970,-7926717871153,-953376520276,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨-1663403216080,-1582517050368,0,0,235488709698,73179396985,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-5040000000000,-7017834452129,-807017726306,0,0,0,281691290561,0,0,[],[]⟩
 else (if j < 600 then ⟨-1517044422110,-791258525184,0,0,273895665342,73179396985,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-660658932336,0,0,0,281691290561,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,322449865607,73179396985,0,0,0,[],[]⟩
 else ⟨953608607378,-6354501232259,0,26728241206,0,0,0,0,0,[],[⟨1,2,122,316538084479⟩]⟩)
 else (if j < 641 then ⟨-5625435175879,-11165727073850,-2069390883071,0,0,0,281691290561,0,0,[],[]⟩
 else (if j < 644 then ⟨381721609971,-3148777423190,0,0,0,0,0,0,0,[],[⟨1,2,122,170102211377⟩]⟩
 else ⟨-5479076381910,-10130927241921,-1607141577830,0,0,0,281691290561,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨874838628803,-2201831810214,0,0,0,0,0,0,0,[],[⟨1,2,122,227895248854⟩]⟩
 else ⟨-5332717587940,-9096127409993,-1144892272590,0,0,0,281691290561,0,0,[],[]⟩)
 else (if j < 652 then ⟨-324175510109,-1338829860933,0,0,0,50647357719,0,0,0,[],[⟨1,2,122,172490952437⟩]⟩
 else (if j < 653 then ⟨-5186358793970,-8061327578065,-953376520276,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨135539294346,-795993986336,0,0,0,48149920800,0,0,0,[],[⟨1,2,122,216392164454⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-5040000000000,-7026527746136,-807017726306,0,0,0,281691290561,0,0,[],[]⟩
 else ⟨-309999068779,-831158302150,0,0,0,39998205791,0,0,0,[],[⟨2,1,286,181140509815⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-660658932336,0,0,0,281691290561,0,0,[],[]⟩
 else (if j < 701 then ⟨0,287135704881,0,0,0,31846490781,0,0,0,[],[⟨2,1,286,157963410499⟩]⟩
 else ⟨626083869808,-4216818656634,0,8347031547,0,8347031547,0,0,0,[],[⟨1,2,156,366326071309⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨802543198161,-3337841268357,0,0,0,0,0,0,0,[],[⟨1,2,156,230307872697⟩,⟨1,1,162,186922285848⟩]⟩
 else ⟨488286246738,-2503380951268,0,0,0,0,0,0,0,[],[⟨1,1,162,417230158545⟩]⟩)
 else (if j < 717 then ⟨749798977056,-2213579716022,0,0,0,0,0,0,0,[],[⟨1,1,162,474807126719⟩]⟩
 else (if j < 721 then ⟨-53456482412,-1825785034969,0,0,531476688091,0,0,0,0,[],[]⟩
 else ⟨0,-697922886235,0,0,465617136931,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-638891658291,-4275447314090,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-217250735607,-4869765489801,0,8039473980,0,0,0,0,0,[],[⟨1,2,186,571200213889⟩]⟩
 else ⟨-148289028530,-4400347302589,0,13987108200,0,0,0,0,0,[],[⟨1,2,186,586108220455⟩]⟩))
 else (if j < 777 then ⟨123953739239,-3535995876493,0,0,0,0,0,0,0,[],[⟨1,2,186,579114666355⟩]⟩
 else (if j < 781 then ⟨375323057244,-2102187948171,0,26728241206,125121946068,0,0,0,0,[],[⟨1,2,186,294574493446⟩]⟩
 else ⟨0,-2634369154911,0,67304853456,0,0,0,0,0,[],[⟨1,2,186,517399915964⟩]⟩))))))))

def p37_e30T30 : Book := ⟨37,true,false,93058324950333,-127782712695259,0,576838226325,9932572754937,390322111477385,73179396985,0,⟨98,15,14,1,0,0,0,29⟩,p37_e30T30Rates⟩
def p37_e30T30Root : AcrossRates := ⟨0,0,-12297755403373,0,140000000000,-140000000000,0,32⟩
def p37_e30T30Exterior : FrontRates := ⟨20000000000,0,0,0⟩

theorem p37_e30T30_upper : weightedUpper p37_e30T30 = -11621953752274 := by decide +kernel

theorem p37_e30T30_private : PrivOK p37_e30T30 := by
  have a : groups.all (fun p => (p37_e30T30.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e30T30Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e30T30Test0 : p37_e30T30Keys0.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e30T30Test2 : p37_e30T30Keys2.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e30T30Test4 : p37_e30T30Keys4.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e30T30Test6 : p37_e30T30Keys6.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e30T30Test8 : p37_e30T30Keys8.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e30T30Test10 : p37_e30T30Keys10.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e30T30Test12 : p37_e30T30Keys12.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e30T30Test14 : p37_e30T30Keys14.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e30T30Test16 : p37_e30T30Keys16.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e30T30Test18 : p37_e30T30Keys18.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e30T30Test20 : p37_e30T30Keys20.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e30T30Test22 : p37_e30T30Keys22.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e30T30Test24 : p37_e30T30Keys24.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e30T30Test26 : p37_e30T30Keys26.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e30T30Test28 : p37_e30T30Keys28.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e30T30Test30 : p37_e30T30Keys30.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e30T30Test32 : p37_e30T30Keys32.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e30T30Test34 : p37_e30T30Keys34.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e30T30Test36 : p37_e30T30Keys36.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e30T30Test38 : p37_e30T30Keys38.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e30T30Test40 : p37_e30T30Keys40.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e30T30Test42 : p37_e30T30Keys42.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e30T30Test44 : p37_e30T30Keys44.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e30T30Test46 : p37_e30T30Keys46.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e30T30Test48 : p37_e30T30Keys48.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e30T30Test50 : p37_e30T30Keys50.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e30T30Test52 : p37_e30T30Keys52.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e30T30Test54 : p37_e30T30Keys54.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e30T30Test56 : p37_e30T30Keys56.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e30T30Test58 : p37_e30T30Keys58.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e30T30Test60 : p37_e30T30Keys60.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e30T30Test62 : p37_e30T30Keys62.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e30T30Test64 : p37_e30T30Keys64.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e30T30Test66 : p37_e30T30Keys66.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e30T30Test68 : p37_e30T30Keys68.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e30T30Test70 : p37_e30T30Keys70.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e30T30Test72 : p37_e30T30Keys72.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e30T30Test74 : p37_e30T30Keys74.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e30T30Test76 : p37_e30T30Keys76.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e30T30Test78 : p37_e30T30Keys78.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e30T30Test80 : p37_e30T30Keys80.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e30T30Test82 : p37_e30T30Keys82.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e30T30Test84 : p37_e30T30Keys84.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e30T30Test86 : p37_e30T30Keys86.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e30T30Test88 : p37_e30T30Keys88.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e30T30Test90 : p37_e30T30Keys90.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e30T30Test92 : p37_e30T30Keys92.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e30T30Test94 : p37_e30T30Keys94.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e30T30Test96 : p37_e30T30Keys96.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e30T30Test98 : p37_e30T30Keys98.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e30T30Test100 : p37_e30T30Keys100.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e30T30Test102 : p37_e30T30Keys102.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e30T30Test104 : p37_e30T30Keys104.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e30T30Test106 : p37_e30T30Keys106.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e30T30Test108 : p37_e30T30Keys108.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e30T30Test110 : p37_e30T30Keys110.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e30T30Test112 : p37_e30T30Keys112.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e30T30Test114 : p37_e30T30Keys114.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e30T30Test116 : p37_e30T30Keys116.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e30T30Test118 : p37_e30T30Keys118.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e30T30Test120 : p37_e30T30Keys120.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e30T30Test122 : p37_e30T30Keys122.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e30T30Test124 : p37_e30T30Keys124.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e30T30Test126 : p37_e30T30Keys126.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e30T30Test128 : p37_e30T30Keys128.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e30T30Test130 : p37_e30T30Keys130.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e30T30Test132 : p37_e30T30Keys132.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e30T30Test134 : p37_e30T30Keys134.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e30T30Test136 : p37_e30T30Keys136.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e30T30Test138 : p37_e30T30Keys138.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e30T30Test140 : p37_e30T30Keys140.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e30T30Test142 : p37_e30T30Keys142.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e30T30Test144 : p37_e30T30Keys144.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e30T30Test146 : p37_e30T30Keys146.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e30T30Test148 : p37_e30T30Keys148.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e30T30Test150 : p37_e30T30Keys150.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e30T30Test152 : p37_e30T30Keys152.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e30T30Test154 : p37_e30T30Keys154.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e30T30Test156 : p37_e30T30Keys156.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e30T30Test158 : p37_e30T30Keys158.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel
private def p37_e30T30Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e30T30Test160 : p37_e30T30Keys160.all (sevenFront37Test p37_e30T30 p37_e30T30Root p37_e30T30Exterior) = true := by decide +kernel

theorem p37_e30T30_checked : SevenFront37Checked p37_e30T30 p37_e30T30Root p37_e30T30Exterior := by
  apply sevenFront37_of_test
  rw [show groups = p37_e30T30Keys0 ++ p37_e30T30Keys2 ++ p37_e30T30Keys4 ++ p37_e30T30Keys6 ++ p37_e30T30Keys8 ++ p37_e30T30Keys10 ++ p37_e30T30Keys12 ++ p37_e30T30Keys14 ++ p37_e30T30Keys16 ++ p37_e30T30Keys18 ++ p37_e30T30Keys20 ++ p37_e30T30Keys22 ++ p37_e30T30Keys24 ++ p37_e30T30Keys26 ++ p37_e30T30Keys28 ++ p37_e30T30Keys30 ++ p37_e30T30Keys32 ++ p37_e30T30Keys34 ++ p37_e30T30Keys36 ++ p37_e30T30Keys38 ++ p37_e30T30Keys40 ++ p37_e30T30Keys42 ++ p37_e30T30Keys44 ++ p37_e30T30Keys46 ++ p37_e30T30Keys48 ++ p37_e30T30Keys50 ++ p37_e30T30Keys52 ++ p37_e30T30Keys54 ++ p37_e30T30Keys56 ++ p37_e30T30Keys58 ++ p37_e30T30Keys60 ++ p37_e30T30Keys62 ++ p37_e30T30Keys64 ++ p37_e30T30Keys66 ++ p37_e30T30Keys68 ++ p37_e30T30Keys70 ++ p37_e30T30Keys72 ++ p37_e30T30Keys74 ++ p37_e30T30Keys76 ++ p37_e30T30Keys78 ++ p37_e30T30Keys80 ++ p37_e30T30Keys82 ++ p37_e30T30Keys84 ++ p37_e30T30Keys86 ++ p37_e30T30Keys88 ++ p37_e30T30Keys90 ++ p37_e30T30Keys92 ++ p37_e30T30Keys94 ++ p37_e30T30Keys96 ++ p37_e30T30Keys98 ++ p37_e30T30Keys100 ++ p37_e30T30Keys102 ++ p37_e30T30Keys104 ++ p37_e30T30Keys106 ++ p37_e30T30Keys108 ++ p37_e30T30Keys110 ++ p37_e30T30Keys112 ++ p37_e30T30Keys114 ++ p37_e30T30Keys116 ++ p37_e30T30Keys118 ++ p37_e30T30Keys120 ++ p37_e30T30Keys122 ++ p37_e30T30Keys124 ++ p37_e30T30Keys126 ++ p37_e30T30Keys128 ++ p37_e30T30Keys130 ++ p37_e30T30Keys132 ++ p37_e30T30Keys134 ++ p37_e30T30Keys136 ++ p37_e30T30Keys138 ++ p37_e30T30Keys140 ++ p37_e30T30Keys142 ++ p37_e30T30Keys144 ++ p37_e30T30Keys146 ++ p37_e30T30Keys148 ++ p37_e30T30Keys150 ++ p37_e30T30Keys152 ++ p37_e30T30Keys154 ++ p37_e30T30Keys156 ++ p37_e30T30Keys158 ++ p37_e30T30Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e30T30Test0, p37_e30T30Test2, p37_e30T30Test4, p37_e30T30Test6, p37_e30T30Test8, p37_e30T30Test10, p37_e30T30Test12, p37_e30T30Test14, p37_e30T30Test16, p37_e30T30Test18, p37_e30T30Test20, p37_e30T30Test22, p37_e30T30Test24, p37_e30T30Test26, p37_e30T30Test28, p37_e30T30Test30, p37_e30T30Test32, p37_e30T30Test34, p37_e30T30Test36, p37_e30T30Test38, p37_e30T30Test40, p37_e30T30Test42, p37_e30T30Test44, p37_e30T30Test46, p37_e30T30Test48, p37_e30T30Test50, p37_e30T30Test52, p37_e30T30Test54, p37_e30T30Test56, p37_e30T30Test58, p37_e30T30Test60, p37_e30T30Test62, p37_e30T30Test64, p37_e30T30Test66, p37_e30T30Test68, p37_e30T30Test70, p37_e30T30Test72, p37_e30T30Test74, p37_e30T30Test76, p37_e30T30Test78, p37_e30T30Test80, p37_e30T30Test82, p37_e30T30Test84, p37_e30T30Test86, p37_e30T30Test88, p37_e30T30Test90, p37_e30T30Test92, p37_e30T30Test94, p37_e30T30Test96, p37_e30T30Test98, p37_e30T30Test100, p37_e30T30Test102, p37_e30T30Test104, p37_e30T30Test106, p37_e30T30Test108, p37_e30T30Test110, p37_e30T30Test112, p37_e30T30Test114, p37_e30T30Test116, p37_e30T30Test118, p37_e30T30Test120, p37_e30T30Test122, p37_e30T30Test124, p37_e30T30Test126, p37_e30T30Test128, p37_e30T30Test130, p37_e30T30Test132, p37_e30T30Test134, p37_e30T30Test136, p37_e30T30Test138, p37_e30T30Test140, p37_e30T30Test142, p37_e30T30Test144, p37_e30T30Test146, p37_e30T30Test148, p37_e30T30Test150, p37_e30T30Test152, p37_e30T30Test154, p37_e30T30Test156, p37_e30T30Test158, p37_e30T30Test160]

end Erdos151.Order67.Master
