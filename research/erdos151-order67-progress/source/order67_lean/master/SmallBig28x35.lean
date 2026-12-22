import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 28 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def small35_clean28Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-311823846555,0,29270805997,0,274061019806,0,0,[(11,144079032931)],[]⟩
 else ⟨0,0,0,0,315104950619,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,29270805997,0,29270805997,0,0,[(10,96122166913)],[]⟩
 else (if j < 57 then ⟨0,0,-370365458550,0,29270805997,0,281474792065,0,0,[],[]⟩
 else ⟨-685502441,0,0,0,29613557218,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-58541611994,0,29270805997,0,51574789182,0,0,[(9,85441926145)],[]⟩
 else ⟨0,-5420122497390,-311823846555,0,29270805997,0,262385363914,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5303039273401,0,0,29270805997,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-5420122497390,0,0,29270805997,0,29270805997,0,0,[(9,103844433890)],[]⟩
 else ⟨-58541611994,0,-428907070544,0,29270805997,0,289682079884,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-59227114436,0,0,0,29613557218,0,0,0,0,[],[]⟩
 else ⟨-58541611994,0,-117083223989,0,29270805997,0,80180749393,0,0,[(8,72091625185)],[]⟩)
 else (if j < 117 then ⟨0,-5791171177178,-370365458550,0,29270805997,0,260296962412,0,0,[],[]⟩
 else (if j < 118 then ⟨-685502441,-5793227684501,0,0,29613557218,0,0,0,0,[],[]⟩
 else ⟨0,-5791171177178,-58541611994,0,29270805997,0,49128629447,0,0,[(8,92794446398)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-5361580885395,-311823846555,0,29270805997,0,242454939236,0,0,[],[]⟩
 else ⟨0,-5303039273401,0,0,29270805997,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-5361580885395,0,0,29270805997,0,29534506952,0,0,[(8,95858465958)],[]⟩
 else (if j < 169 then ⟨-117768726430,0,-487448682538,0,29270805997,0,292849819683,0,0,[],[]⟩
 else ⟨-118454228871,0,0,114250407,29499306811,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-117768726430,0,-175624835983,0,29270805997,0,115196896635,0,0,[(7,54926952522)],[]⟩
 else ⟨-58541611994,-6279303080954,-428907070544,0,29270805997,0,250236441143,0,0,[],[]⟩)
 else (if j < 174 then ⟨-58998613622,-6280674085837,0,0,29499306811,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-58541611994,-6279303080954,-117083223989,0,29270805997,0,71373718962,0,0,[(7,78587319623)],[]⟩
 else ⟨0,-5791171177178,-370365458550,0,29270805997,0,222175130541,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-5791171177178,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨0,-5791171177178,-58541611994,0,29270805997,0,42102609225,0,0,[(7,89366982377)],[]⟩)
 else (if j < 181 then ⟨0,-5303039273401,-311823846555,0,29270805997,0,208833496332,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-5303039273401,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨0,-5303039273401,0,0,29270805997,0,29270805997,0,0,[(7,100146645131)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-176995840866,0,-545990294533,0,29270805997,0,285321071431,0,0,[],[]⟩
 else ⟨-177452842493,0,0,228500814,29270805997,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-176995840866,0,-234166447978,0,29270805997,0,178624949570,0,0,[(6,32040722304)],[]⟩
 else (if j < 229 then ⟨-117768726430,-6543307647024,-487448682538,0,29270805997,0,227562491832,0,0,[],[]⟩
 else ⟨-117768726430,-6543307647024,0,0,29270805997,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-117768726430,-6543307647024,-175624835983,0,29270805997,0,116591253897,0,0,[(6,59644483922)],[]⟩
 else ⟨-58541611994,-6279303080954,-428907070544,0,29270805997,0,179055105783,0,0,[],[]⟩)
 else (if j < 234 then ⟨-58541611994,-6279303080954,0,0,29270805997,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-58541611994,-6279303080954,-117083223989,0,29270805997,0,64229260571,0,0,[(6,72220757135)],[]⟩
 else ⟨0,-5791171177178,-370365458550,0,29270805997,0,154401011340,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-5791171177178,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨0,-5791171177178,-58541611994,0,29270805997,0,36206197825,26338468423,0,[(6,89186775085)],[]⟩)
 else (if j < 241 then ⟨0,-5303039273401,-311823846555,0,29270805997,0,146529585956,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-5303039273401,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨0,-5303039273401,0,0,29270805997,0,29270805997,0,0,[(6,97373303561)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-236222955301,0,-604531906527,0,29270805997,0,255211128995,0,0,[],[]⟩
 else ⟨-236908457742,0,0,342751221,29270805997,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-176995840866,-6882319178409,-545990294533,0,29270805997,0,171917200287,0,0,[],[]⟩
 else (if j < 288 then ⟨-176995840866,-6807312213094,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨-117768726430,-6543307647024,-487448682538,0,29270805997,0,105551766694,0,0,[(10,86472790210)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-117768726430,-6543307647024,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨-58541611994,-6279303080954,-428907070544,0,29270805997,0,49496566570,0,0,[(5,188037108275)],[]⟩)
 else (if j < 294 then ⟨-1680960075655,-6279303080954,0,0,29270805997,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-58541611994,-6279303080954,-117083223989,0,29270805997,0,49804743516,439344445673,0,[(10,75588229394)],[]⟩
 else ⟨0,-5791171177178,-370365458550,0,29270805997,0,29270805997,0,0,[(5,203128636130)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-1134100991229,-5793227684501,0,0,29613557218,0,0,0,0,[],[]⟩
 else ⟨0,-5791171177178,-58541611994,0,29270805997,0,29270805997,569226181588,0,[(10,96122166913)],[]⟩)
 else (if j < 301 then ⟨0,-5303039273401,-311823846555,0,29270805997,0,34550356705,0,0,[(5,218220163986)],[]⟩
 else (if j < 302 then ⟨0,-5303039273401,0,0,29270805997,0,0,0,0,[],[]⟩
 else ⟨0,-5303039273401,0,0,29270805997,0,32611955248,460357049806,0,[(10,92781017663)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4543184435238,0,-1597376894091,58393347274,66999625636,0,626115423612,0,0,[],[]⟩
 else ⟨4735625381619,0,0,0,217684411106,4687935332,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4366373481490,-2329752864511,-1480590199543,29270805997,96122166913,29270805997,411498442297,0,0,[],[]⟩
 else (if j < 344 then ⟨4975114118779,-2057816537894,0,0,195066020460,4687935332,0,0,0,[],[]⟩
 else ⟨4488754789236,-1784330247975,-1390128739673,13310882059,112082090851,29270805997,287138695883,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨4541998317473,-1753723645554,0,0,169203755298,29270805997,0,0,0,[],[]⟩
 else ⟨4250476375266,-2337670636176,-1421752058108,58393347274,66999625636,29270805997,301368809320,0,0,[],[]⟩)
 else (if j < 352 then ⟨4600539929468,-1211382217244,0,0,146985127026,29270805997,0,0,0,[],[]⟩
 else (if j < 353 then ⟨4309017987261,-2079526650518,-1363210446113,58393347274,66999625636,29270805997,234576535491,0,0,[(9,86619278091)],[]⟩
 else ⟨4659081541462,-756923141629,0,0,129063765377,29270805997,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨4453473087850,-1528276128692,-1283190461970,47654161199,77738811711,29270805997,200728677875,0,0,[],[]⟩
 else ⟨4717623153457,-377175626339,0,0,113947569365,29270805997,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1250224023012,-1222721943027,46690707725,78702265185,29270805997,176644804800,0,0,[(8,130939397108)],[]⟩
 else (if j < 392 then ⟨0,-85284395604,0,0,98771208791,29270805997,0,0,0,[],[]⟩
 else ⟨4664972684101,0,-1610836040871,35852114667,89540858244,0,818872361582,0,0,[(3,71165951034)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨4589931987838,0,0,0,228578383829,4687935332,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4307831869496,-2598354255064,-1539131811538,29270805997,96122166913,29270805997,567768539013,0,0,[(9,51587088769)],[]⟩
 else ⟨5010331213429,-1566996449616,0,0,105976183689,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4335407590446,-2340884507366,-1488331672304,33141542378,92251430532,29270805997,454746606552,0,0,[],[]⟩
 else (if j < 404 then ⟨5068872825423,-1283593682457,0,0,114292777587,0,0,0,0,[],[]⟩
 else ⟨4191934763272,-2553798267011,-1480293670102,58393347274,66999625636,29270805997,388234494196,0,0,[(10,42170659928)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨4541998317473,-1567140861307,0,0,155036445519,29270805997,0,0,0,[],[]⟩
 else ⟨4250476375266,-2279129024181,-1421752058108,58393347274,66999625636,29270805997,288828271567,0,0,[(10,58732916899)],[]⟩)
 else (if j < 412 then ⟨4600539929468,-1104839957877,0,0,136330901089,29270805997,0,0,0,[],[]⟩
 else (if j < 413 then ⟨4605838013224,-1209500664666,-1273045515685,13310882059,112082090851,29270805997,204892459356,0,0,[],[]⟩
 else ⟨4659081541462,-676854213620,0,0,119871967120,29270805997,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨4453473087850,-1469734516697,-1283190461970,47654161199,77738811711,29270805997,199760882622,0,0,[],[]⟩
 else ⟨4717623153457,-316155715551,0,0,106320080517,29270805997,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-980707333820,-1155962291696,13310882059,112082090851,29270805997,56000000000,0,0,[(6,69392972910)],[]⟩
 else (if j < 452 then ⟨0,-40334920635,0,0,91279629630,29270805997,0,0,0,[],[]⟩
 else ⟨4810674969481,-2301548565828,-1565753575657,5879776331,109760539913,5879776331,757378818720,0,0,[(3,112548727959)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4951789601434,-2169645690143,0,0,143090684695,0,0,0,0,[],[]⟩
 else ⟨4804161811416,-2043482701149,-1507211963662,8590391751,116802581160,8590391751,608138143457,0,0,[(2,180329860857)],[]⟩)
 else (if j < 460 then ⟨4424915093485,-1539798041158,0,0,69905775578,29270805997,0,0,0,[],[]⟩
 else (if j < 461 then ⟨4924576592554,-1817760079753,-1448670351668,13310882059,112082090851,2363073525,460778555922,0,0,[],[]⟩
 else ⟨4483456705479,-1817603702669,0,0,152489564270,29270805997,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨4191934763272,-2495256655016,-1480293670102,58393347274,66999625636,29270805997,365856680968,0,0,[(2,197542417582)],[]⟩
 else ⟨4541998317473,-1368468479736,0,0,135169207362,29270805997,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨4549356357310,-1399833235967,-1331587127679,12795893039,112597079871,29270805997,254407933058,0,0,[],[]⟩
 else (if j < 472 then ⟨4600539929468,-959942485138,0,0,121841153815,29270805997,0,0,0,[],[]⟩
 else ⟨4612390833737,-1121471360364,-1273045515685,11672676931,113720295979,29270805997,232552165747,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨4659081541462,-569804074533,0,0,106490699734,29270805997,0,0,0,[],[]⟩
 else ⟨4664379625219,-881769382069,-1214503903690,13310882059,112082090851,29270805997,257917303899,0,0,[],[]⟩)
 else (if j < 480 then ⟨4717623153457,-249820333184,0,0,92314228504,29270805997,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-697453625004,-1155962291696,13310882059,112082090851,29270805997,259768204995,0,0,[(9,127526671602)],[]⟩
 else ⟨0,0,0,0,74142105263,29270805997,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2018227314266,-1565753575657,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4366373481490,-1787169103790,0,0,0,29270805997,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-1716129369206,-1507211963662,0,0,0,125392972910,0,0,[],[]⟩
 else (if j < 520 then ⟨4424915093485,-1504463310094,0,0,0,29270805997,0,0,0,[],[]⟩
 else ⟨0,-1429302200257,-1448670351668,0,0,0,125392972910,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨4483456705479,-1221757516399,0,0,0,29270805997,0,0,0,[],[]⟩
 else ⟨0,-1173218170681,-1390128739673,0,0,0,125392972910,0,0,[],[]⟩)
 else (if j < 528 then ⟨4541998317473,-939051722703,0,0,0,29270805997,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-917134141104,-1331587127679,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4600539929468,-682967693126,0,0,0,29270805997,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-689478243395,-1273045515685,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4659081541462,-721713804992,0,0,0,29270805997,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-461822345686,-1214503903690,0,0,0,125392972910,0,0,[],[]⟩
 else (if j < 540 then ⟨4717623153457,-323067491183,0,0,0,29270805997,0,0,0,[],[]⟩
 else ⟨0,-234166447978,-1155962291696,0,0,0,125392972910,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,29270805997,0,0,0,[],[]⟩
 else ⟨4351508480680,-1865818370746,0,3716250203,0,29270805997,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-1657587757212,-1507211963662,0,0,0,125392972910,0,0,[],[]⟩
 else (if j < 580 then ⟨5010331213429,-2241722789118,0,0,186810232427,0,0,0,0,[],[]⟩
 else ⟨0,-1370760588263,-1448670351668,0,0,0,125392972910,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨5068872825423,-1561437949445,0,0,156143794945,0,0,0,0,[],[]⟩
 else ⟨0,-1114676558686,-1390128739673,0,0,0,125392972910,0,0,[],[]⟩)
 else (if j < 588 then ⟨4541998317473,-1189974881075,0,0,117319847496,29270805997,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-858592529109,-1331587127679,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4600539929468,-682967693126,0,0,26125233465,29270805997,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-630936631401,-1273045515685,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4560878512652,-455311795417,0,0,80125189301,29270805997,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-403280733692,-1214503903690,0,0,0,125392972910,0,0,[],[]⟩
 else (if j < 600 then ⟨4717623153457,-236519804822,0,0,88989096414,29270805997,0,0,0,[],[]⟩
 else ⟨0,-175624835983,-1155962291696,0,0,0,125392972910,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,84557142857,29270805997,0,0,0,[],[]⟩
 else ⟨4989599040724,-1447999141941,0,3401827476,0,0,0,0,0,[],[⟨2,1,286,36267994587⟩]⟩)
 else (if j < 641 then ⟨0,-1312218976269,-1448670351668,0,0,0,125392972910,0,0,[],[]⟩
 else (if j < 644 then ⟨5397766214965,-945376997436,0,0,0,0,0,0,0,[],[⟨1,2,122,54815564924⟩]⟩
 else ⟨0,-1056134946692,-1390128739673,0,0,0,125392972910,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨5278784480564,-869484738657,0,0,0,0,0,0,0,[],[⟨2,1,286,50456681049⟩]⟩
 else ⟨0,-800050917115,-1331587127679,0,0,0,125392972910,0,0,[],[]⟩)
 else (if j < 652 then ⟨4722997072325,-665453407412,0,0,0,29270805997,0,0,0,[],[⟨2,1,286,40819047619⟩]⟩
 else (if j < 653 then ⟨0,-572395019406,-1273045515685,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4781538684319,-402816557322,0,0,0,29270805997,0,0,0,[],[⟨2,1,286,40819047619⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-344739121697,-1214503903690,0,0,0,125392972910,0,0,[],[]⟩
 else ⟨4869746449422,-276919316569,0,0,0,29270805997,0,0,0,[],[⟨2,1,286,50707765322⟩]⟩)
 else (if j < 661 then ⟨0,-117083223989,-1155962291696,0,0,0,125392972910,0,0,[],[]⟩
 else (if j < 701 then ⟨0,26763439069,0,0,0,29270805997,0,0,0,[],[⟨2,1,286,40048284840⟩]⟩
 else ⟨5335883947786,-1387206411318,0,343097365,0,343097365,0,0,0,[],[⟨1,1,162,137622729563⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨5575669112832,-1056018264279,0,0,0,0,0,0,0,[],[⟨1,2,156,92125054672⟩,⟨1,1,162,39877228363⟩]⟩
 else ⟨5449960615482,-792013698209,0,0,0,0,0,0,0,[],[⟨1,1,162,132002283035⟩]⟩)
 else (if j < 717 then ⟨4858683915125,-516287971314,0,0,0,29270805997,0,0,0,[],[⟨1,1,162,99801186831⟩]⟩
 else (if j < 721 then ⟨4929176151586,-295531766916,0,0,45504601158,24949077517,0,0,0,[],[⟨1,1,162,62559214260⟩]⟩
 else ⟨0,-330624749128,0,0,121778166533,29270805997,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨5281073767632,-1376913490363,0,0,0,0,0,0,0,[],[⟨1,2,186,137622729563⟩]⟩
 else (if j < 769 then ⟨5276832662556,-1418322934067,0,0,0,0,0,0,0,[],[⟨1,2,186,169356839319⟩]⟩
 else ⟨5170380051122,-1348634059495,0,0,0,0,0,0,0,[],[⟨1,2,186,189981117248⟩]⟩))
 else (if j < 777 then ⟨5324807555309,-1023465248274,0,0,0,0,0,0,0,[],[⟨1,2,186,177995380724⟩]⟩
 else (if j < 781 then ⟨4804587497170,-761936395069,0,0,0,29270805997,0,0,0,[],[⟨1,2,186,142042168037⟩]⟩
 else ⟨0,-527318703056,0,6051980365,0,0,0,0,0,[],[⟨1,2,186,156786530169⟩]⟩))))))))

def small35_clean28 : Book := ⟨35,true,false,39382063167642,-44114693086668,-2748751080639,-311823846555,1804812383054,28232593925165,29270805997,29270805997,⟨112,12,18,1,0,0,0,0⟩,small35_clean28Rates⟩
def small35_clean28Root : AcrossRates := ⟨8000000000,25794451734,896600262427,-72587948066,-1186816623118,2129322302597,1,30⟩

theorem small35_clean28_upper : weightedUpper small35_clean28 = -6557825988253 := by decide +kernel

theorem small35_clean28_private : PrivOK small35_clean28 := by
  have a : groups.all (fun p => (small35_clean28.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def small35_clean28Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem small35_clean28Test0 : small35_clean28Keys0.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem small35_clean28Test2 : small35_clean28Keys2.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem small35_clean28Test4 : small35_clean28Keys4.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem small35_clean28Test6 : small35_clean28Keys6.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem small35_clean28Test8 : small35_clean28Keys8.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem small35_clean28Test10 : small35_clean28Keys10.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem small35_clean28Test12 : small35_clean28Keys12.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem small35_clean28Test14 : small35_clean28Keys14.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem small35_clean28Test16 : small35_clean28Keys16.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem small35_clean28Test18 : small35_clean28Keys18.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem small35_clean28Test20 : small35_clean28Keys20.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem small35_clean28Test22 : small35_clean28Keys22.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem small35_clean28Test24 : small35_clean28Keys24.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem small35_clean28Test26 : small35_clean28Keys26.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem small35_clean28Test28 : small35_clean28Keys28.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem small35_clean28Test30 : small35_clean28Keys30.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem small35_clean28Test32 : small35_clean28Keys32.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem small35_clean28Test34 : small35_clean28Keys34.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem small35_clean28Test36 : small35_clean28Keys36.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem small35_clean28Test38 : small35_clean28Keys38.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem small35_clean28Test40 : small35_clean28Keys40.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem small35_clean28Test42 : small35_clean28Keys42.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem small35_clean28Test44 : small35_clean28Keys44.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem small35_clean28Test46 : small35_clean28Keys46.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem small35_clean28Test48 : small35_clean28Keys48.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem small35_clean28Test50 : small35_clean28Keys50.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem small35_clean28Test52 : small35_clean28Keys52.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem small35_clean28Test54 : small35_clean28Keys54.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem small35_clean28Test56 : small35_clean28Keys56.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem small35_clean28Test58 : small35_clean28Keys58.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem small35_clean28Test60 : small35_clean28Keys60.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem small35_clean28Test62 : small35_clean28Keys62.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem small35_clean28Test64 : small35_clean28Keys64.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem small35_clean28Test66 : small35_clean28Keys66.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem small35_clean28Test68 : small35_clean28Keys68.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem small35_clean28Test70 : small35_clean28Keys70.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem small35_clean28Test72 : small35_clean28Keys72.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem small35_clean28Test74 : small35_clean28Keys74.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem small35_clean28Test76 : small35_clean28Keys76.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem small35_clean28Test78 : small35_clean28Keys78.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem small35_clean28Test80 : small35_clean28Keys80.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem small35_clean28Test82 : small35_clean28Keys82.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem small35_clean28Test84 : small35_clean28Keys84.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem small35_clean28Test86 : small35_clean28Keys86.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem small35_clean28Test88 : small35_clean28Keys88.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem small35_clean28Test90 : small35_clean28Keys90.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem small35_clean28Test92 : small35_clean28Keys92.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem small35_clean28Test94 : small35_clean28Keys94.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem small35_clean28Test96 : small35_clean28Keys96.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem small35_clean28Test98 : small35_clean28Keys98.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem small35_clean28Test100 : small35_clean28Keys100.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem small35_clean28Test102 : small35_clean28Keys102.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem small35_clean28Test104 : small35_clean28Keys104.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem small35_clean28Test106 : small35_clean28Keys106.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem small35_clean28Test108 : small35_clean28Keys108.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem small35_clean28Test110 : small35_clean28Keys110.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem small35_clean28Test112 : small35_clean28Keys112.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem small35_clean28Test114 : small35_clean28Keys114.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem small35_clean28Test116 : small35_clean28Keys116.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem small35_clean28Test118 : small35_clean28Keys118.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem small35_clean28Test120 : small35_clean28Keys120.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem small35_clean28Test122 : small35_clean28Keys122.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem small35_clean28Test124 : small35_clean28Keys124.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem small35_clean28Test126 : small35_clean28Keys126.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem small35_clean28Test128 : small35_clean28Keys128.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem small35_clean28Test130 : small35_clean28Keys130.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem small35_clean28Test132 : small35_clean28Keys132.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem small35_clean28Test134 : small35_clean28Keys134.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem small35_clean28Test136 : small35_clean28Keys136.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem small35_clean28Test138 : small35_clean28Keys138.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem small35_clean28Test140 : small35_clean28Keys140.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem small35_clean28Test142 : small35_clean28Keys142.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem small35_clean28Test144 : small35_clean28Keys144.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem small35_clean28Test146 : small35_clean28Keys146.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem small35_clean28Test148 : small35_clean28Keys148.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem small35_clean28Test150 : small35_clean28Keys150.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem small35_clean28Test152 : small35_clean28Keys152.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem small35_clean28Test154 : small35_clean28Keys154.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem small35_clean28Test156 : small35_clean28Keys156.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem small35_clean28Test158 : small35_clean28Keys158.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel
private def small35_clean28Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem small35_clean28Test160 : small35_clean28Keys160.all (sevenTest true small35_clean28 small35_clean28Root) = true := by decide +kernel

theorem small35_clean28_checked : SevenChecked true small35_clean28 small35_clean28Root := by
  apply seven_of_test
  rw [show groups = small35_clean28Keys0 ++ small35_clean28Keys2 ++ small35_clean28Keys4 ++ small35_clean28Keys6 ++ small35_clean28Keys8 ++ small35_clean28Keys10 ++ small35_clean28Keys12 ++ small35_clean28Keys14 ++ small35_clean28Keys16 ++ small35_clean28Keys18 ++ small35_clean28Keys20 ++ small35_clean28Keys22 ++ small35_clean28Keys24 ++ small35_clean28Keys26 ++ small35_clean28Keys28 ++ small35_clean28Keys30 ++ small35_clean28Keys32 ++ small35_clean28Keys34 ++ small35_clean28Keys36 ++ small35_clean28Keys38 ++ small35_clean28Keys40 ++ small35_clean28Keys42 ++ small35_clean28Keys44 ++ small35_clean28Keys46 ++ small35_clean28Keys48 ++ small35_clean28Keys50 ++ small35_clean28Keys52 ++ small35_clean28Keys54 ++ small35_clean28Keys56 ++ small35_clean28Keys58 ++ small35_clean28Keys60 ++ small35_clean28Keys62 ++ small35_clean28Keys64 ++ small35_clean28Keys66 ++ small35_clean28Keys68 ++ small35_clean28Keys70 ++ small35_clean28Keys72 ++ small35_clean28Keys74 ++ small35_clean28Keys76 ++ small35_clean28Keys78 ++ small35_clean28Keys80 ++ small35_clean28Keys82 ++ small35_clean28Keys84 ++ small35_clean28Keys86 ++ small35_clean28Keys88 ++ small35_clean28Keys90 ++ small35_clean28Keys92 ++ small35_clean28Keys94 ++ small35_clean28Keys96 ++ small35_clean28Keys98 ++ small35_clean28Keys100 ++ small35_clean28Keys102 ++ small35_clean28Keys104 ++ small35_clean28Keys106 ++ small35_clean28Keys108 ++ small35_clean28Keys110 ++ small35_clean28Keys112 ++ small35_clean28Keys114 ++ small35_clean28Keys116 ++ small35_clean28Keys118 ++ small35_clean28Keys120 ++ small35_clean28Keys122 ++ small35_clean28Keys124 ++ small35_clean28Keys126 ++ small35_clean28Keys128 ++ small35_clean28Keys130 ++ small35_clean28Keys132 ++ small35_clean28Keys134 ++ small35_clean28Keys136 ++ small35_clean28Keys138 ++ small35_clean28Keys140 ++ small35_clean28Keys142 ++ small35_clean28Keys144 ++ small35_clean28Keys146 ++ small35_clean28Keys148 ++ small35_clean28Keys150 ++ small35_clean28Keys152 ++ small35_clean28Keys154 ++ small35_clean28Keys156 ++ small35_clean28Keys158 ++ small35_clean28Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, small35_clean28Test0, small35_clean28Test2, small35_clean28Test4, small35_clean28Test6, small35_clean28Test8, small35_clean28Test10, small35_clean28Test12, small35_clean28Test14, small35_clean28Test16, small35_clean28Test18, small35_clean28Test20, small35_clean28Test22, small35_clean28Test24, small35_clean28Test26, small35_clean28Test28, small35_clean28Test30, small35_clean28Test32, small35_clean28Test34, small35_clean28Test36, small35_clean28Test38, small35_clean28Test40, small35_clean28Test42, small35_clean28Test44, small35_clean28Test46, small35_clean28Test48, small35_clean28Test50, small35_clean28Test52, small35_clean28Test54, small35_clean28Test56, small35_clean28Test58, small35_clean28Test60, small35_clean28Test62, small35_clean28Test64, small35_clean28Test66, small35_clean28Test68, small35_clean28Test70, small35_clean28Test72, small35_clean28Test74, small35_clean28Test76, small35_clean28Test78, small35_clean28Test80, small35_clean28Test82, small35_clean28Test84, small35_clean28Test86, small35_clean28Test88, small35_clean28Test90, small35_clean28Test92, small35_clean28Test94, small35_clean28Test96, small35_clean28Test98, small35_clean28Test100, small35_clean28Test102, small35_clean28Test104, small35_clean28Test106, small35_clean28Test108, small35_clean28Test110, small35_clean28Test112, small35_clean28Test114, small35_clean28Test116, small35_clean28Test118, small35_clean28Test120, small35_clean28Test122, small35_clean28Test124, small35_clean28Test126, small35_clean28Test128, small35_clean28Test130, small35_clean28Test132, small35_clean28Test134, small35_clean28Test136, small35_clean28Test138, small35_clean28Test140, small35_clean28Test142, small35_clean28Test144, small35_clean28Test146, small35_clean28Test148, small35_clean28Test150, small35_clean28Test152, small35_clean28Test154, small35_clean28Test156, small35_clean28Test158, small35_clean28Test160]

end Erdos151.Order67.Master
