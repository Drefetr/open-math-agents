import order67_lean.master.Boost35

/-! Integer prices for 35 highs at active order at least 28 and excess 26 through 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p35_many26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-3944985237910,0,83609765971,0,83609765971,0,0,[(10,166886211500)],[]⟩
 else ⟨0,0,0,0,813648892367,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,83609765971,0,83851480653,392324140725,0,[(10,166644496818)],[]⟩
 else (if j < 57 then ⟨0,0,-1092042589761,0,83609765971,0,83609765971,0,0,[(11,166886211500)],[]⟩
 else ⟨0,0,0,0,83609765971,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-167219531942,0,83609765971,0,124230735435,196038773862,0,[(9,126265242036)],[]⟩
 else ⟨0,-12651085965766,0,0,83609765971,0,512849390423,0,0,[(11,113154335607)],[]⟩)
 else (if j < 62 then ⟨0,-12411254155085,0,0,85328731151,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-12651085965766,0,0,83609765971,0,83609765971,227855076042,0,[(9,166886211500)],[]⟩
 else ⟨-167219531942,0,-1426148333203,0,83609765971,0,83609765971,0,0,[(10,166886211500)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-4271036195447,0,0,0,596586848909,0,0,0,0,[],[]⟩
 else ⟨-167219531942,0,-334439063883,0,83609765971,0,184197934627,0,0,[(8,75821997682)],[]⟩)
 else (if j < 117 then ⟨0,-13413305295589,-167219531942,0,83609765971,0,484427329040,0,0,[(6,151820878114)],[]⟩
 else (if j < 118 then ⟨-227610063453,-14039232970086,0,28451257932,83609765971,0,0,0,0,[],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,118361138969,116730303555,0,[(8,132134838502)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-12526013164885,0,0,83609765971,0,476188059747,0,0,[(10,121971426184)],[]⟩
 else ⟨0,-12407816224725,0,0,84755742758,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-12526013164885,0,0,83609765971,0,83609765971,85952294382,0,[(8,166886211500)],[]⟩
 else (if j < 169 then ⟨-334439063883,0,-501658595825,0,83609765971,0,215727345659,0,0,[(7,34768631812)],[]⟩
 else ⟨-3672597110906,0,0,0,500879521849,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-334439063883,0,-501658595825,0,83609765971,0,250798526156,0,0,[(8,34100444807)],[]⟩
 else ⟨-167219531942,-14425670227174,-334439063883,0,83609765971,0,154303836524,0,0,[(6,96192140947)],[]⟩)
 else (if j < 174 then ⟨-3118803930370,-17301360432091,0,0,452557815774,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-167219531942,-14425670227174,-334439063883,0,83609765971,0,165350570028,0,0,[(7,79866342765),(9,5279064678)],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,448775954240,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2742501773727,-16417762796160,0,21462557999,404959929687,0,0,0,0,[],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,105613059948,73832018203,0,[(7,144882917523)],[]⟩)
 else (if j < 181 then ⟨0,-12400940364004,0,0,83609765971,0,415048133058,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-15621386426726,0,45832491549,360269419150,0,0,0,0,[],[]⟩
 else ⟨0,-12400940364004,0,0,83609765971,0,83609765971,0,0,[(7,166886211500)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-501658595825,0,-759270128086,0,83609765971,0,250495977471,0,0,[],[]⟩
 else ⟨-3129826778416,0,0,0,412130788795,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-501658595825,0,-668878127767,0,83609765971,0,372822888903,60968864542,0,[],[]⟩
 else (if j < 229 then ⟨-334439063883,-15085671356632,-501658595825,0,83609765971,0,201819892935,0,0,[(5,48676084536)],[]⟩
 else ⟨-2575753259249,-17442995120546,0,0,363774040391,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-334439063883,-15085671356632,-501658595825,0,83609765971,0,251943568434,0,0,[(8,34100444807)],[]⟩
 else ⟨-167219531942,-14425670227174,-334439063883,0,83609765971,0,192780692903,0,0,[(10,57715284568)],[]⟩)
 else (if j < 234 then ⟨-2069495582928,-16253198061435,0,0,321394272344,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-167219531942,-14425670227174,-334439063883,0,83609765971,0,152077755475,0,0,[(6,93062672167),(9,5355549828)],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,318361840189,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-1633274723941,-15009205911168,0,0,287769106464,0,0,0,0,[],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,98635910731,0,0,[(6,150458542013),(9,1401524727)],[]⟩)
 else (if j < 241 then ⟨0,-12400940364004,0,0,83609765971,0,297959147336,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-14326950140455,0,28173953507,246882615884,0,0,0,0,[],[]⟩
 else ⟨0,-12400940364004,0,0,83609765971,0,83609765971,0,0,[(6,195875935073)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-668878127767,0,-1260262083028,0,83609765971,0,250495977471,0,0,[],[]⟩
 else ⟨-2635302697702,0,0,0,329412837213,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-501658595825,-15997167754159,-759270128086,0,83609765971,0,250495977471,0,0,[],[]⟩
 else (if j < 288 then ⟨-2100322197554,-17250719353262,0,0,283442716187,0,0,0,0,[],[]⟩
 else ⟨-334439063883,-15054281164253,-501658595825,0,83609765971,0,128805766130,0,0,[(2,121690211341)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-7662016889687,-15818555576486,0,27618933074,109719413405,0,0,0,0,[],[]⟩
 else ⟨-167219531942,-14425670227174,-334439063883,0,83609765971,0,83609765971,0,0,[(3,90392000319),(4,76494211181)],[]⟩)
 else (if j < 294 then ⟨-167219531942,-20991847376667,0,0,83609765971,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-167219531942,-14425670227174,-334439063883,0,83609765971,0,123181508755,666568705699,0,[(10,127314468716)],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,83609765971,0,0,[(5,166886211500)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-17137581776097,0,0,83609765971,0,0,0,0,[],[]⟩
 else ⟨0,-13413305295589,-167219531942,0,83609765971,0,83609765971,805007921724,0,[(10,166886211500)],[]⟩)
 else (if j < 301 then ⟨0,-12430052551227,0,0,83609765971,0,83640959861,0,0,[(5,185564452776)],[]⟩
 else (if j < 302 then ⟨0,-14758134602978,0,0,83609765971,0,0,0,0,[],[]⟩
 else ⟨0,-12430052551227,0,0,83609765971,0,83609765971,711616715345,0,[(10,166886211500)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5584689252997,0,-4871923735803,211158204815,0,0,708377118563,0,0,[],[]⟩
 else ⟨9019937292931,0,0,203101067355,424894676012,46548618941,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5231377324800,-11353924365491,-2519531913613,109005105391,103825067469,83609765971,630096875992,0,0,[(11,10680798857)],[]⟩
 else (if j < 344 then ⟨10765825266131,-4682798251443,0,3555311033,414536204228,47600786299,0,0,0,[],[]⟩
 else ⟨5398596856742,-10623684682906,-2352312381672,109005105391,130305369160,83609765971,466140026510,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨10130351738077,-4332822304997,0,24183677671,363146611522,83609765971,0,0,0,[],[]⟩
 else ⟨5795172360223,-9441099957895,-1955736878190,80335608948,158974865603,83609765971,293503230936,0,0,[],[]⟩)
 else (if j < 352 then ⟨10310012518582,-3118923280391,0,21073365530,313598783986,83609765971,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6202513753259,-8228909036609,-1548395485154,50320376312,188990098240,83609765971,198166596294,0,0,[(5,52329381177)],[]⟩
 else ⟨10477232050523,-2044585242844,0,21073365530,271164368446,83609765971,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6555803474327,-7171837491023,-1195105764086,27061602671,212248871880,83609765971,162228291106,0,0,[(4,391845856239)],[]⟩
 else ⟨10644451582465,-5748306619626,0,21073365530,0,83609765971,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6248563271672,-935242057638,12491714920,225512547631,83609765971,83609765971,0,0,[(4,402606612988)],[]⟩
 else (if j < 392 then ⟨0,-3488700000000,0,0,0,83609765971,0,0,0,[],[]⟩
 else ⟨5102767539810,0,-6002320053235,250495977471,0,0,1127770652752,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨9824879152348,0,0,200232025904,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6484710199569,-11914175005221,-3071881842658,98655586494,122852137219,0,787388878965,0,0,[],[]⟩
 else ⟨10397917649753,-6027561812457,0,30853522752,424894676012,46548618941,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5417425710484,-10874178619117,-2333483527929,85749057180,141034347000,83609765971,408665162108,0,0,[(1,230808333986)],[]⟩
 else (if j < 404 then ⟨2985008311389,-2781707482854,0,0,0,83609765971,0,0,0,[],[]⟩
 else ⟨5589972398239,-10127957469091,-2160936840174,85083162704,154227311848,83609765971,273906873685,0,0,[(2,258568026704)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10142792986640,-12764637341950,0,21073365530,0,83609765971,0,0,0,[],[]⟩
 else ⟨5986686754791,-8889326272205,-1764222483622,56396309627,182914164924,83609765971,189848650716,0,0,[(3,60647326755)],[]⟩)
 else (if j < 412 then ⟨10310012518582,-8551650429094,0,21073365530,0,83609765971,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6522280612575,-7470990389277,-1265396729476,10349518897,229796939677,83609765971,125044096194,0,0,[(3,435756881044)],[]⟩
 else ⟨10477232050523,-5585093465112,0,21073365530,0,83609765971,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6765608423514,-6671896803448,-1079150127785,835984023,248824009426,83609765971,95492620918,0,0,[(3,442891392127)],[]⟩
 else ⟨10644451582465,-3551648978477,0,21073365530,0,83609765971,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5986965636114,-911930595843,835984023,248824009426,83609765971,154261816922,0,0,[(3,387151548146)],[]⟩
 else (if j < 452 then ⟨0,-1924971428571,0,0,0,83609765971,0,0,0,[],[]⟩
 else ⟨6400286818805,-12474425644951,-3407281495245,88306067597,122852137219,0,1092804476841,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨7241204971093,-5802771511912,0,70320478720,122852137219,0,0,0,0,[],[]⟩
 else ⟨6628737433027,-11560492715525,-2971794007505,80652182311,169843795159,0,676748758831,0,0,[],[]⟩)
 else (if j < 460 then ⟨7348939435934,-3384840340050,0,0,36294005888,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7254410454421,-8985267202337,-1746356287507,0,250495977471,11672748065,481004034438,0,0,[(2,145035707471)],[]⟩
 else ⟨11644725674567,-10151816411705,0,14556093612,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨6586026331061,-8545173150716,-1579136755565,0,250495977471,63897976521,189154223487,0,0,[(2,416372375883)],[]⟩
 else ⟨10648553759372,-6803564206270,0,0,0,62536400440,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6437857231810,-7909998465054,-1411917223623,0,250495977471,83609765971,102256040085,0,0,[(2,495038326030)],[]⟩
 else (if j < 472 then ⟨10310012518582,-5162992497821,0,21073365530,0,83609765971,0,0,0,[],[]⟩
 else ⟨6605076763752,-7225067297721,-1244697691682,0,250495977471,83609765971,83609765971,0,0,[(2,534280697278)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10477232050523,-3335638016382,0,21073365530,0,83609765971,0,0,0,[],[]⟩
 else ⟨6763950263283,-6556828195208,-1083737684048,1043254051,249452723420,83609765971,164124151920,0,0,[(2,451714185359)],[]⟩)
 else (if j < 480 then ⟨11150212355197,-1482867995076,0,0,0,62536400440,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5890703216427,-916518152106,1043254051,249452723420,83609765971,336265676259,0,0,[(2,368104419388)],[]⟩
 else ⟨0,-752175000000,0,0,0,83609765971,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10433479433312,-2820721675302,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨8386133241635,-4193479433312,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9703239750728,-2369696580039,0,0,0,250495977471,0,0,[],[]⟩
 else (if j < 520 then ⟨8980141137107,-3463239750728,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8973000068144,-1918671484777,0,0,0,250495977471,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9560872162625,-3557316965981,0,34346537410,0,0,0,0,0,[],[]⟩
 else ⟨0,-8242760385560,-1579136755565,0,0,0,250495977471,0,0,[],[]⟩)
 else (if j < 528 then ⟨10648553759372,-3951371365016,0,0,0,62536400440,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7598389259145,-1411917223623,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨10815773291313,-2673248713459,0,0,0,62536400440,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7046533455868,-1244697691682,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨10477232050523,-1663655139040,0,0,0,83609765971,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6428741540391,-1077478159740,0,0,0,250495977471,0,0,[],[]⟩
 else (if j < 540 then ⟨8881109605131,-528333817656,0,0,0,83609765971,0,0,0,[],[]⟩
 else ⟨0,-5810949624913,-910258627798,0,0,0,250495977471,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,83609765971,0,0,0,[],[]⟩
 else ⟨10289601479542,-4271878843991,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9781639161406,-2394680009879,0,0,0,250495977471,0,0,[],[]⟩
 else (if j < 580 then ⟨10197776838306,-7730173321045,0,174522256652,0,0,0,0,0,[],[]⟩
 else ⟨0,-9051399478822,-1943654914616,0,0,0,250495977471,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨11728624305877,-2814837409183,0,143247098,0,143247098,0,0,0,[],[]⟩
 else ⟨0,-8321159796238,-1579136755565,0,0,0,250495977471,0,0,[],[]⟩)
 else (if j < 588 then ⟨10446639445374,-2444918290907,0,8413096417,100603801239,70949496857,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7590920113654,-1411917223623,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨10435479790235,-1763268284496,0,0,131361309921,78381962985,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7021424355240,-1244697691682,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨10477232050523,-1205976084632,0,2266250975,187067004243,83609765971,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6403632439762,-1077478159740,0,0,0,250495977471,0,0,[],[]⟩
 else (if j < 600 then ⟨10501466604142,-565068947681,0,0,198924707869,83609765971,0,0,0,[],[]⟩
 else ⟨0,-5785840524284,-910258627798,0,0,0,250495977471,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,180557142857,83609765971,0,0,0,[],[]⟩
 else ⟨11972142292351,-5653402822883,0,96301253618,0,0,0,0,0,[],[⟨1,2,122,209217483762⟩]⟩)
 else (if j < 641 then ⟨0,-9129798889501,-1968638344456,0,0,0,250495977471,0,0,[],[]⟩
 else (if j < 644 then ⟨12619719672691,-2279523345629,0,0,0,0,0,0,0,[],[⟨1,2,122,167482302641⟩]⟩
 else ⟨0,-8399559206916,-1579136755565,0,0,0,250495977471,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨12309723687099,-2214919684973,0,0,0,0,0,0,0,[],[⟨2,1,286,136813972973⟩]⟩
 else ⟨0,-7669319524332,-1411917223623,0,0,0,250495977471,0,0,[],[]⟩)
 else (if j < 652 then ⟨11151688311185,-1718878482129,0,0,0,62536400440,0,0,0,[],[⟨2,1,286,111971673291⟩]⟩
 else (if j < 653 then ⟨0,-6996315254611,-1244697691682,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨11354353565681,-1031940953142,0,0,0,60864432395,0,0,0,[],[⟨2,1,286,112640460509⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6378523339134,-1077478159740,0,0,0,250495977471,0,0,[],[]⟩
 else ⟨11749620679469,-465676956018,0,0,0,51217427674,0,0,0,[],[⟨2,1,286,124342956313⟩]⟩)
 else (if j < 661 then ⟨0,-5760731423656,-910258627798,0,0,0,250495977471,0,0,[],[]⟩
 else (if j < 701 then ⟨0,122646682605,0,5580964869,0,59697658099,0,0,0,[],[⟨2,1,286,98498190470⟩]⟩
 else ⟨12378618188025,-3272487791222,0,572988393,0,0,0,0,0,[],[⟨1,1,162,324996941074⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12666789757190,-2514443748318,0,0,0,0,0,0,0,[],[⟨1,2,156,69448525966⟩,⟨1,1,162,244856942574⟩]⟩
 else ⟨12695542888433,-1943014343959,0,0,0,0,0,0,0,[],[⟨1,1,162,314520794156⟩]⟩)
 else (if j < 717 then ⟨12579314256444,-1257221874159,0,0,0,12864432395,0,0,0,[],[⟨1,1,162,301441036144⟩]⟩
 else (if j < 721 then ⟨12822681151600,-874333935900,0,0,42925814494,8644180035,0,0,0,[],[⟨1,1,162,297312194152⟩]⟩
 else ⟨0,-37528513861,0,4996415028,192440824096,17550965342,0,0,0,[],[⟨1,1,162,65936112201⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3704959774709,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨12042907677354,-3514227023269,0,9483752644,0,0,0,0,0,[],[⟨1,2,186,396434500629⟩]⟩
 else ⟨11623473398516,-2833846517548,0,17062446777,0,0,0,0,0,[],[⟨1,2,186,376722711180⟩]⟩))
 else (if j < 777 then ⟨12349727808164,-2538619908481,0,9483752644,0,0,0,0,0,[],[⟨1,2,186,410243967166⟩]⟩
 else (if j < 781 then ⟨12205545247182,-2558302353993,0,47008365209,0,0,0,0,0,[],[⟨1,2,186,412111499233⟩]⟩
 else ⟨0,-1545393630203,0,39199705339,0,0,0,0,0,[],[⟨1,2,186,365119841292⟩]⟩))))))))

def p35_many26 : Book := ⟨35,true,false,85665450044270,-113910844931394,12970945490087,29423135777,5375702901895,635620884019115,83609765971,0,⟨129,22,15,1,0,0,0,105⟩,p35_many26Rates⟩
def p35_many26Root : AcrossRates := ⟨0,69608523517,2505906846620,-1060592256,-696085235172,2227472752551,4,30⟩

theorem p35_many26_upper : weightedUpper p35_many26 = -387797728662 := by decide +kernel

theorem p35_many26_private : PrivOK p35_many26 := by
  have a : groups.all (fun p => (p35_many26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_many26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_many26Test0 : p35_many26Keys0.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_many26Test2 : p35_many26Keys2.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_many26Test4 : p35_many26Keys4.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_many26Test6 : p35_many26Keys6.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_many26Test8 : p35_many26Keys8.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_many26Test10 : p35_many26Keys10.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_many26Test12 : p35_many26Keys12.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_many26Test14 : p35_many26Keys14.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_many26Test16 : p35_many26Keys16.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_many26Test18 : p35_many26Keys18.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_many26Test20 : p35_many26Keys20.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_many26Test22 : p35_many26Keys22.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_many26Test24 : p35_many26Keys24.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_many26Test26 : p35_many26Keys26.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_many26Test28 : p35_many26Keys28.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_many26Test30 : p35_many26Keys30.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_many26Test32 : p35_many26Keys32.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_many26Test34 : p35_many26Keys34.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_many26Test36 : p35_many26Keys36.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_many26Test38 : p35_many26Keys38.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_many26Test40 : p35_many26Keys40.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_many26Test42 : p35_many26Keys42.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_many26Test44 : p35_many26Keys44.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_many26Test46 : p35_many26Keys46.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_many26Test48 : p35_many26Keys48.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_many26Test50 : p35_many26Keys50.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_many26Test52 : p35_many26Keys52.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_many26Test54 : p35_many26Keys54.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_many26Test56 : p35_many26Keys56.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_many26Test58 : p35_many26Keys58.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_many26Test60 : p35_many26Keys60.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_many26Test62 : p35_many26Keys62.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_many26Test64 : p35_many26Keys64.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_many26Test66 : p35_many26Keys66.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_many26Test68 : p35_many26Keys68.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_many26Test70 : p35_many26Keys70.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_many26Test72 : p35_many26Keys72.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_many26Test74 : p35_many26Keys74.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_many26Test76 : p35_many26Keys76.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_many26Test78 : p35_many26Keys78.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_many26Test80 : p35_many26Keys80.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_many26Test82 : p35_many26Keys82.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_many26Test84 : p35_many26Keys84.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_many26Test86 : p35_many26Keys86.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_many26Test88 : p35_many26Keys88.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_many26Test90 : p35_many26Keys90.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_many26Test92 : p35_many26Keys92.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_many26Test94 : p35_many26Keys94.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_many26Test96 : p35_many26Keys96.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_many26Test98 : p35_many26Keys98.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_many26Test100 : p35_many26Keys100.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_many26Test102 : p35_many26Keys102.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_many26Test104 : p35_many26Keys104.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_many26Test106 : p35_many26Keys106.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_many26Test108 : p35_many26Keys108.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_many26Test110 : p35_many26Keys110.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_many26Test112 : p35_many26Keys112.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_many26Test114 : p35_many26Keys114.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_many26Test116 : p35_many26Keys116.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_many26Test118 : p35_many26Keys118.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_many26Test120 : p35_many26Keys120.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_many26Test122 : p35_many26Keys122.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_many26Test124 : p35_many26Keys124.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_many26Test126 : p35_many26Keys126.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_many26Test128 : p35_many26Keys128.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_many26Test130 : p35_many26Keys130.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_many26Test132 : p35_many26Keys132.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_many26Test134 : p35_many26Keys134.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_many26Test136 : p35_many26Keys136.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_many26Test138 : p35_many26Keys138.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_many26Test140 : p35_many26Keys140.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_many26Test142 : p35_many26Keys142.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_many26Test144 : p35_many26Keys144.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_many26Test146 : p35_many26Keys146.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_many26Test148 : p35_many26Keys148.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_many26Test150 : p35_many26Keys150.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_many26Test152 : p35_many26Keys152.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_many26Test154 : p35_many26Keys154.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_many26Test156 : p35_many26Keys156.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_many26Test158 : p35_many26Keys158.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel
private def p35_many26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_many26Test160 : p35_many26Keys160.all (boost35Test p35_many26 p35_many26Root 120000000000) = true := by decide +kernel

theorem p35_many26_checked : Boost35Checked p35_many26 p35_many26Root 120000000000 := by
  apply boost35_of_test
  rw [show groups = p35_many26Keys0 ++ p35_many26Keys2 ++ p35_many26Keys4 ++ p35_many26Keys6 ++ p35_many26Keys8 ++ p35_many26Keys10 ++ p35_many26Keys12 ++ p35_many26Keys14 ++ p35_many26Keys16 ++ p35_many26Keys18 ++ p35_many26Keys20 ++ p35_many26Keys22 ++ p35_many26Keys24 ++ p35_many26Keys26 ++ p35_many26Keys28 ++ p35_many26Keys30 ++ p35_many26Keys32 ++ p35_many26Keys34 ++ p35_many26Keys36 ++ p35_many26Keys38 ++ p35_many26Keys40 ++ p35_many26Keys42 ++ p35_many26Keys44 ++ p35_many26Keys46 ++ p35_many26Keys48 ++ p35_many26Keys50 ++ p35_many26Keys52 ++ p35_many26Keys54 ++ p35_many26Keys56 ++ p35_many26Keys58 ++ p35_many26Keys60 ++ p35_many26Keys62 ++ p35_many26Keys64 ++ p35_many26Keys66 ++ p35_many26Keys68 ++ p35_many26Keys70 ++ p35_many26Keys72 ++ p35_many26Keys74 ++ p35_many26Keys76 ++ p35_many26Keys78 ++ p35_many26Keys80 ++ p35_many26Keys82 ++ p35_many26Keys84 ++ p35_many26Keys86 ++ p35_many26Keys88 ++ p35_many26Keys90 ++ p35_many26Keys92 ++ p35_many26Keys94 ++ p35_many26Keys96 ++ p35_many26Keys98 ++ p35_many26Keys100 ++ p35_many26Keys102 ++ p35_many26Keys104 ++ p35_many26Keys106 ++ p35_many26Keys108 ++ p35_many26Keys110 ++ p35_many26Keys112 ++ p35_many26Keys114 ++ p35_many26Keys116 ++ p35_many26Keys118 ++ p35_many26Keys120 ++ p35_many26Keys122 ++ p35_many26Keys124 ++ p35_many26Keys126 ++ p35_many26Keys128 ++ p35_many26Keys130 ++ p35_many26Keys132 ++ p35_many26Keys134 ++ p35_many26Keys136 ++ p35_many26Keys138 ++ p35_many26Keys140 ++ p35_many26Keys142 ++ p35_many26Keys144 ++ p35_many26Keys146 ++ p35_many26Keys148 ++ p35_many26Keys150 ++ p35_many26Keys152 ++ p35_many26Keys154 ++ p35_many26Keys156 ++ p35_many26Keys158 ++ p35_many26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_many26Test0, p35_many26Test2, p35_many26Test4, p35_many26Test6, p35_many26Test8, p35_many26Test10, p35_many26Test12, p35_many26Test14, p35_many26Test16, p35_many26Test18, p35_many26Test20, p35_many26Test22, p35_many26Test24, p35_many26Test26, p35_many26Test28, p35_many26Test30, p35_many26Test32, p35_many26Test34, p35_many26Test36, p35_many26Test38, p35_many26Test40, p35_many26Test42, p35_many26Test44, p35_many26Test46, p35_many26Test48, p35_many26Test50, p35_many26Test52, p35_many26Test54, p35_many26Test56, p35_many26Test58, p35_many26Test60, p35_many26Test62, p35_many26Test64, p35_many26Test66, p35_many26Test68, p35_many26Test70, p35_many26Test72, p35_many26Test74, p35_many26Test76, p35_many26Test78, p35_many26Test80, p35_many26Test82, p35_many26Test84, p35_many26Test86, p35_many26Test88, p35_many26Test90, p35_many26Test92, p35_many26Test94, p35_many26Test96, p35_many26Test98, p35_many26Test100, p35_many26Test102, p35_many26Test104, p35_many26Test106, p35_many26Test108, p35_many26Test110, p35_many26Test112, p35_many26Test114, p35_many26Test116, p35_many26Test118, p35_many26Test120, p35_many26Test122, p35_many26Test124, p35_many26Test126, p35_many26Test128, p35_many26Test130, p35_many26Test132, p35_many26Test134, p35_many26Test136, p35_many26Test138, p35_many26Test140, p35_many26Test142, p35_many26Test144, p35_many26Test146, p35_many26Test148, p35_many26Test150, p35_many26Test152, p35_many26Test154, p35_many26Test156, p35_many26Test158, p35_many26Test160]

end Erdos151.Order67.Master
