import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front1Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,58332910752,0,169228317530,0,0,[(10,107557660773)],[]⟩
 else ⟨0,0,0,0,58332910752,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,9722151792,58332910752,0,68055062544,672700877372,58332910752,[(10,208730915759)],[]⟩
 else (if j < 57 then ⟨0,0,-136110125088,0,58332910752,0,213422034359,0,0,[(11,63363943943)],[]⟩
 else ⟨0,0,0,0,58332910752,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-77777214336,0,-136110125088,9722151792,58332910752,0,68055062544,881431793130,0,[(9,208730915759)],[]⟩
 else ⟨0,-12276929507341,0,0,58332910752,0,276785978303,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-11947863200463,0,0,58332910752,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-12451928239596,-19444303584,9722151792,58332910752,0,68055062544,444525658029,58332910752,[(9,208730915759)],[]⟩
 else ⟨-136110125088,0,-272220250176,0,58332910752,0,220877667931,0,0,[(5,55908310372)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-136110125088,0,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-136110125088,0,-272220250176,0,58332910752,0,166796140036,144679660280,0,[(8,109989838267)],[]⟩)
 else (if j < 117 then ⟨0,-12965410439357,-136110125088,0,58332910752,0,276785978303,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-12965410439357,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-77777214336,-13179297778781,-155554428672,9722151792,58332910752,0,68055062544,653256573788,0,[(8,208730915759)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-12160263685837,0,0,58332910752,0,276785978303,0,0,[],[]⟩
 else ⟨0,-11947863200463,0,0,58332910752,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-12335262418092,-38888607168,9722151792,58332910752,0,68055062544,216350438686,58332910752,[(8,208730915759)],[]⟩
 else (if j < 169 then ⟨-272220250176,0,-546250654922,0,58332910752,0,276785978303,0,0,[],[]⟩
 else ⟨-272220250176,0,0,0,58332910752,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-272220250176,0,-408330375263,0,58332910752,0,242100684137,0,0,[(8,39722151792)],[]⟩
 else ⟨-136110125088,-14021846285419,-272220250176,0,58332910752,0,276785978303,0,0,[],[]⟩)
 else (if j < 174 then ⟨-136110125088,-14021846285419,0,0,58332910752,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-213887339424,-14235733624843,-291664553759,9722151792,58332910752,0,166391610294,173631655297,0,[(7,110394368009)],[]⟩
 else ⟨0,-12965410439357,-136110125088,0,58332910752,0,276785978303,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-12965410439357,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-77777214336,-13179297778781,-174998732256,9722151792,58332910752,0,99961045117,201739476433,0,[(7,176824933186)],[]⟩)
 else (if j < 181 then ⟨0,-12102426393101,0,0,58332910752,0,276785978303,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-11947863200463,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨0,-12218596596589,-58332910752,9722151792,58332910752,0,68055062544,0,58332910752,[(7,208434889672),(11,296026087)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-408330375263,0,-1099822611527,0,58332910752,0,276785978303,0,0,[],[]⟩
 else ⟨-408330375263,0,0,0,58332910752,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-408330375263,0,-544440500351,0,58332910752,0,367623730357,99684617182,0,[],[]⟩
 else (if j < 229 then ⟨-272220250176,-14697092299345,-546250654922,0,58332910752,0,276785978303,0,0,[],[]⟩
 else ⟨-272220250176,-14697092299345,0,0,58332910752,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-272220250176,-14697092299345,-427774678847,0,58332910752,0,235483581419,0,0,[(8,34500054030),(9,6802342853)],[]⟩
 else ⟨-136110125088,-14021846285419,-272220250176,0,58332910752,0,245725805874,0,0,[(9,31060172429)],[]⟩)
 else (if j < 234 then ⟨-136110125088,-14021846285419,0,0,58332910752,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-213887339424,-14235733624843,-311108857343,9722151792,58332910752,0,150224912368,140793171257,0,[(6,126561065934)],[]⟩
 else ⟨0,-12965410439357,-136110125088,0,58332910752,0,138453163396,0,0,[(5,138332814906)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-12965410439357,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-77777214336,-13179297778781,-194443035840,9722151792,58332910752,0,90893091370,59877962143,58332910752,[(6,185892886933)],[]⟩)
 else (if j < 241 then ⟨0,-12044589100366,0,0,58332910752,0,267714377562,0,0,[(7,9071600741)],[]⟩
 else (if j < 242 then ⟨0,-11947863200463,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨0,-12161750539886,-77777214336,9722151792,58332910752,0,68055062544,0,58332910752,[(6,208730915759)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-544440500351,0,-1653394568133,0,58332910752,0,276785978303,0,0,[],[]⟩
 else ⟨-544440500351,0,0,0,58332910752,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-408330375263,-15661873293343,-1099822611527,0,58332910752,0,276785978303,0,0,[],[]⟩
 else (if j < 288 then ⟨-408330375263,-15661873293343,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-272220250176,-14697092299345,-546250654922,0,58332910752,0,276785978303,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-272220250176,-14697092299345,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-136110125088,-14021846285419,-272220250176,0,58332910752,0,183605461016,0,0,[(3,93180517286)],[]⟩)
 else (if j < 294 then ⟨-136110125088,-14021846285419,0,0,58332910752,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-213887339424,-14235733624843,-330553160927,9722151792,58332910752,0,115297103434,976871220758,0,[(10,161488874869)],[]⟩
 else ⟨0,-13043187653693,-136110125088,0,68055062544,0,68055062544,0,0,[(2,68960139829),(4,139770775930)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-12965410439357,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨-77777214336,-13179297778781,-213887339424,9722151792,58332910752,0,68055062544,1012385494554,58332910752,[(10,208730915759)],[]⟩)
 else (if j < 301 then ⟨0,-11986751807631,0,0,68055062544,0,68055062544,0,0,[(5,208730915759)],[]⟩
 else (if j < 302 then ⟨0,-11947863200463,0,0,58332910752,0,0,0,0,[],[]⟩
 else ⟨0,-12161750539886,-97221517920,9722151792,58332910752,0,70434130884,603055008566,58332910752,[(10,206351847419)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5311866049291,0,-4817893728052,209291891613,9326687100,0,276785978303,0,0,[],[]⟩
 else ⟨1390408562838,0,0,9722151792,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5165740000484,-11955629820659,-2731040872514,127905591846,102313863696,58332910752,274554437957,0,0,[(1,2231540346)],[]⟩
 else (if j < 344 then ⟨-7563192816,-3169611718912,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else ⟨5010769255897,-12047363990413,-2958781834520,164290700555,112495277748,58332910752,176094618499,0,0,[(2,100691359804)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-1000567168425,-2460873497061,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else ⟨6391489195474,-8145050523348,-1266909441321,8714473744,241380660253,58332910752,333594584108,0,0,[(4,228226519724)],[]⟩)
 else (if j < 352 then ⟨10597742346575,-14824959746451,0,22932829856,0,58332910752,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6554752405269,-7395133526476,-1096857960349,5320338155,241380660253,58332910752,238211936669,0,0,[(4,293631205226)],[]⟩
 else ⟨10707926733551,-9317292555122,0,26173547120,0,58332910752,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6651973923189,-6676077031629,-1009358594221,10181414051,211478090117,58332910752,140204217372,0,0,[(4,370886582082)],[]⟩
 else ⟨10818111120527,-6049921022263,0,29414264384,0,58332910752,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5671797112592,-842244964720,0,183652932781,58332910752,68055062544,0,0,[(4,452547084713)],[]⟩
 else (if j < 392 then ⟨0,-3698394601190,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else ⟨5175755924204,0,-5371465684658,209291891613,0,0,1005591084541,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨3727110867977,0,0,9722151792,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6040733661763,-12576228629272,-3360158503110,118183440054,112495277748,0,729814409567,0,0,[],[]⟩
 else ⟨2786609383647,-5475464468239,0,82318266677,0,58332910752,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5751704938791,-11256414904706,-2430191073566,97820611951,142580257643,36752592055,524525250482,0,0,[(2,18125092569)],[]⟩
 else (if j < 404 then ⟨2887172822365,-3169611718912,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else ⟨6041852315935,-9361890568722,-1669928009472,35405318050,241380660253,58332910752,432314914537,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10487557959599,-13489639167612,0,19692112592,0,58332910752,0,0,0,[],[]⟩
 else ⟨6418642280182,-8024774997111,-1232968085436,5320338155,241380660253,58332910752,226261989796,0,0,[(3,276611068935)],[]⟩)
 else (if j < 412 then ⟨10597742346575,-8611966788976,0,22932829856,0,58332910752,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6597315110513,-7335214208798,-1095020911311,0,267063826511,58332910752,113175296768,0,0,[(3,299144094863)],[]⟩
 else ⟨10740829524207,-5434956465780,0,9722151792,0,58332910752,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6715231717757,-6616094769127,-987451848729,2274189730,265185101473,58332910752,91654288200,0,0,[(3,326157674288)],[]⟩
 else ⟨10857495345711,-3665077158808,0,9722151792,0,58332910752,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5853049976378,-861689268303,0,258132604104,58332910752,129162763242,0,0,[(3,318358024119)],[]⟩
 else (if j < 452 then ⟨0,-2103757035735,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else ⟨4879310994937,-16506096706106,-5964355543190,246347507771,30438470532,0,900783900694,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5997276085063,-4587088162613,0,9722151792,0,0,0,0,0,[],[]⟩
 else ⟨6444316125743,-11539084228964,-2673333494727,67735632056,172665237537,0,562504404662,0,0,[],[]⟩)
 else (if j < 460 then ⟨6226874010301,-5224393851489,0,70905965916,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7122311307280,-9156889547151,-1660715869817,0,276785978303,0,501538446352,0,0,[],[]⟩
 else ⟨11364534092944,-10771779571843,0,9722151792,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨6282532155094,-8654416467746,-1369078210524,5320338155,241380660253,58332910752,152329719342,0,0,[(2,242570796352)],[]⟩
 else ⟨10486566723566,-7712085239548,0,19816017096,0,58332910752,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6461204985425,-8003744286601,-1250575339983,0,276785978303,58332910752,115752104025,0,0,[(2,256926031662)],[]⟩
 else (if j < 472 then ⟨10583788241486,-5378822824834,0,24677092992,0,58332910752,0,0,0,[],[]⟩
 else ⟨6597315110513,-7328498272675,-1114465214895,0,276785978303,58332910752,68055062544,0,0,[(2,301366246866)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10740829524207,-3285118995318,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else ⟨6733425235600,-6453945153015,-997799393391,0,265185101473,58332910752,172131532510,0,0,[(2,298763530533)],[]⟩)
 else (if j < 480 then ⟨10857495345711,-2006627799408,0,9722151792,0,58332910752,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5736384154874,-881133571887,0,258132604104,58332910752,324499562506,0,0,[(2,277967296357)],[]⟩
 else ⟨0,-907778861644,0,9722151792,0,58332910752,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10616581121128,-2571141058939,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨-1552519632251,-42544413189192,0,1590326336169,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9785475271030,-2203835193376,0,0,0,276785978303,0,0,[],[]⟩
 else (if j < 520 then ⟨11306201182192,-9195852327957,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8959142905526,-1836529327814,0,0,0,276785978303,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨11442311307280,-5971290692235,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8250404683676,-1469223462251,0,0,0,276785978303,0,0,[],[]⟩)
 else (if j < 528 then ⟨11039928348215,-4278280857050,0,0,0,33655817760,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7541666461825,-1250575339983,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨10857495345711,-2803377716441,0,0,0,48610758960,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6832928239975,-1133909518479,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨10760273827791,-1630077222972,0,0,0,58332910752,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5991122609323,-1017243696975,0,0,0,276785978303,0,0,[],[]⟩
 else (if j < 540 then ⟨8411776756902,-527701748597,0,0,0,58332910752,0,0,0,[],[]⟩
 else ⟨0,-5321799648081,-900577875471,0,0,0,276785978303,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-40352097209,0,0,0,58332910752,0,0,0,[],[]⟩
 else ⟨-6197736504244,-56502888406697,0,2170978445169,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9808299872553,-2203835193376,0,0,0,276785978303,0,0,[],[]⟩
 else (if j < 580 then ⟨9442698184728,-9158808864945,0,232937874683,0,0,0,0,0,[],[]⟩
 else ⟨0,-8977194022454,-1836529327814,0,0,0,276785978303,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨11442311307280,-3141912553788,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8189550052166,-1469223462251,0,0,0,276785978303,0,0,[],[]⟩)
 else (if j < 588 then ⟨11117705562551,-2246986157638,0,0,0,28794741864,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7480811830316,-1270019643567,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨10943981091615,-1583105245791,0,0,110901788442,43314256486,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6772073608465,-1153353822063,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨10760273827791,-1055403497194,0,0,205517963547,58332910752,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5874456787819,-1036688000559,0,0,0,276785978303,0,0,[],[]⟩
 else (if j < 600 then ⟨10604719234567,-527701748597,0,0,205517963547,58332910752,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-920022179055,0,0,0,276785978303,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,205517963547,58332910752,0,0,0,[],[]⟩
 else ⟨11816238925849,-6311304992718,0,111717907645,0,0,0,0,0,[],[⟨1,2,122,233963500803⟩]⟩)
 else (if j < 641 then ⟨0,-9000018623977,-1836529327814,0,0,0,276785978303,0,0,[],[]⟩
 else (if j < 644 then ⟨12280738207804,-2363361048741,0,0,0,0,0,0,0,[],[⟨1,2,122,168811503482⟩]⟩
 else ⟨0,-8168912773879,-1469223462251,0,0,0,276785978303,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨12221848685161,-1746447945567,0,0,0,19444303584,0,0,0,[],[⟨1,2,122,159089351690⟩]⟩
 else ⟨0,-7419957198806,-1289463947151,0,0,0,276785978303,0,0,[],[]⟩)
 else (if j < 652 then ⟨10959311818157,-1690589926325,0,0,0,58332910752,0,0,0,[],[⟨2,1,286,111716038484⟩]⟩
 else (if j < 653 then ⟨0,-6711218976956,-1172798125647,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨11084440636504,-1049195899771,0,0,0,58332910752,0,0,0,[],[⟨2,1,286,114537037432⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-5929878517845,-1056132304143,0,0,0,276785978303,0,0,[],[]⟩
 else ⟨9819483837562,-588057714579,0,0,0,58332910752,0,0,0,[],[⟨2,1,286,126061117167⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-939466482639,0,0,0,276785978303,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-56834276485,0,0,0,58332910752,0,0,0,[],[⟨1,2,122,10120854891⟩,⟨2,1,286,102434744035⟩]⟩
 else ⟨12204690971552,-3376230069631,0,0,0,0,0,0,0,[],[⟨1,2,156,43566825173⟩,⟨1,1,162,294056181790⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12308637044985,-2694259500191,0,0,0,0,0,0,0,[],[⟨1,2,156,29165938224⟩,⟨1,1,162,306775929860⟩]⟩
 else ⟨12389777571381,-2025738041778,0,0,0,0,0,0,0,[],[⟨1,1,162,337623006963⟩]⟩)
 else (if j < 717 then ⟨11922940766109,-1350492027852,0,0,63728596932,22802271646,0,0,0,[],[⟨1,1,162,251092138386⟩]⟩
 else (if j < 721 then ⟨9931036159654,-921153122808,0,0,362213717851,0,0,0,0,[],[]⟩
 else ⟨0,-587966729764,0,0,0,30427315755,0,0,0,[],[⟨1,1,162,323941795171⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3668270993682,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨11785774748169,-3375723601538,0,0,0,0,0,0,0,[],[⟨1,2,186,405096961546⟩]⟩
 else ⟨11671297013225,-3405792257064,0,11789793815,0,0,0,0,0,[],[⟨1,2,186,449690882099⟩]⟩))
 else (if j < 777 then ⟨11737744824644,-2946056488709,0,26999050980,0,0,0,0,0,[],[⟨1,2,186,437781540893⟩]⟩
 else (if j < 781 then ⟨11589697029132,-2833428883829,0,26631536027,0,0,0,0,0,[],[⟨1,2,186,482390496999⟩]⟩
 else ⟨0,-1623756641742,0,11412300761,0,0,0,0,0,[],[⟨1,2,186,415552925049⟩]⟩))))))))

def p36_front1 : Book := ⟨36,true,false,79673512058354,-115288859367024,13631417655728,455697493994,7222420052977,696642145519611,58332910752,9722151792,⟨97,19,10,1,0,0,0,6⟩,p36_front1Rates⟩
def p36_front1Root : AcrossRates := ⟨0,0,0,2603256341821,-32991658781,32991658781,3,32⟩
def p36_front1Ext : FrontRates := ⟨120000000000,0,32991658781,1207975350350⟩

theorem p36_front1_upper : weightedUpper p36_front1 = -2557139213039 := by decide +kernel

theorem p36_front1_private : PrivOK p36_front1 := by
  have a : groups.all (fun p => (p36_front1.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front1Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front1Test0 : p36_front1Keys0.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front1Test2 : p36_front1Keys2.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front1Test4 : p36_front1Keys4.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front1Test6 : p36_front1Keys6.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front1Test8 : p36_front1Keys8.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front1Test10 : p36_front1Keys10.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front1Test12 : p36_front1Keys12.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front1Test14 : p36_front1Keys14.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front1Test16 : p36_front1Keys16.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front1Test18 : p36_front1Keys18.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front1Test20 : p36_front1Keys20.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front1Test22 : p36_front1Keys22.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front1Test24 : p36_front1Keys24.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front1Test26 : p36_front1Keys26.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front1Test28 : p36_front1Keys28.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front1Test30 : p36_front1Keys30.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front1Test32 : p36_front1Keys32.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front1Test34 : p36_front1Keys34.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front1Test36 : p36_front1Keys36.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front1Test38 : p36_front1Keys38.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front1Test40 : p36_front1Keys40.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front1Test42 : p36_front1Keys42.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front1Test44 : p36_front1Keys44.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front1Test46 : p36_front1Keys46.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front1Test48 : p36_front1Keys48.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front1Test50 : p36_front1Keys50.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front1Test52 : p36_front1Keys52.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front1Test54 : p36_front1Keys54.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front1Test56 : p36_front1Keys56.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front1Test58 : p36_front1Keys58.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front1Test60 : p36_front1Keys60.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front1Test62 : p36_front1Keys62.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front1Test64 : p36_front1Keys64.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front1Test66 : p36_front1Keys66.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front1Test68 : p36_front1Keys68.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front1Test70 : p36_front1Keys70.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front1Test72 : p36_front1Keys72.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front1Test74 : p36_front1Keys74.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front1Test76 : p36_front1Keys76.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front1Test78 : p36_front1Keys78.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front1Test80 : p36_front1Keys80.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front1Test82 : p36_front1Keys82.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front1Test84 : p36_front1Keys84.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front1Test86 : p36_front1Keys86.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front1Test88 : p36_front1Keys88.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front1Test90 : p36_front1Keys90.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front1Test92 : p36_front1Keys92.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front1Test94 : p36_front1Keys94.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front1Test96 : p36_front1Keys96.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front1Test98 : p36_front1Keys98.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front1Test100 : p36_front1Keys100.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front1Test102 : p36_front1Keys102.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front1Test104 : p36_front1Keys104.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front1Test106 : p36_front1Keys106.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front1Test108 : p36_front1Keys108.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front1Test110 : p36_front1Keys110.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front1Test112 : p36_front1Keys112.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front1Test114 : p36_front1Keys114.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front1Test116 : p36_front1Keys116.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front1Test118 : p36_front1Keys118.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front1Test120 : p36_front1Keys120.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front1Test122 : p36_front1Keys122.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front1Test124 : p36_front1Keys124.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front1Test126 : p36_front1Keys126.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front1Test128 : p36_front1Keys128.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front1Test130 : p36_front1Keys130.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front1Test132 : p36_front1Keys132.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front1Test134 : p36_front1Keys134.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front1Test136 : p36_front1Keys136.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front1Test138 : p36_front1Keys138.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front1Test140 : p36_front1Keys140.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front1Test142 : p36_front1Keys142.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front1Test144 : p36_front1Keys144.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front1Test146 : p36_front1Keys146.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front1Test148 : p36_front1Keys148.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front1Test150 : p36_front1Keys150.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front1Test152 : p36_front1Keys152.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front1Test154 : p36_front1Keys154.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front1Test156 : p36_front1Keys156.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front1Test158 : p36_front1Keys158.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel
private def p36_front1Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front1Test160 : p36_front1Keys160.all (frontier36Test p36_front1 p36_front1Root p36_front1Ext) = true := by decide +kernel

theorem p36_front1_checked : Frontier36Checked p36_front1 p36_front1Root p36_front1Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front1Keys0 ++ p36_front1Keys2 ++ p36_front1Keys4 ++ p36_front1Keys6 ++ p36_front1Keys8 ++ p36_front1Keys10 ++ p36_front1Keys12 ++ p36_front1Keys14 ++ p36_front1Keys16 ++ p36_front1Keys18 ++ p36_front1Keys20 ++ p36_front1Keys22 ++ p36_front1Keys24 ++ p36_front1Keys26 ++ p36_front1Keys28 ++ p36_front1Keys30 ++ p36_front1Keys32 ++ p36_front1Keys34 ++ p36_front1Keys36 ++ p36_front1Keys38 ++ p36_front1Keys40 ++ p36_front1Keys42 ++ p36_front1Keys44 ++ p36_front1Keys46 ++ p36_front1Keys48 ++ p36_front1Keys50 ++ p36_front1Keys52 ++ p36_front1Keys54 ++ p36_front1Keys56 ++ p36_front1Keys58 ++ p36_front1Keys60 ++ p36_front1Keys62 ++ p36_front1Keys64 ++ p36_front1Keys66 ++ p36_front1Keys68 ++ p36_front1Keys70 ++ p36_front1Keys72 ++ p36_front1Keys74 ++ p36_front1Keys76 ++ p36_front1Keys78 ++ p36_front1Keys80 ++ p36_front1Keys82 ++ p36_front1Keys84 ++ p36_front1Keys86 ++ p36_front1Keys88 ++ p36_front1Keys90 ++ p36_front1Keys92 ++ p36_front1Keys94 ++ p36_front1Keys96 ++ p36_front1Keys98 ++ p36_front1Keys100 ++ p36_front1Keys102 ++ p36_front1Keys104 ++ p36_front1Keys106 ++ p36_front1Keys108 ++ p36_front1Keys110 ++ p36_front1Keys112 ++ p36_front1Keys114 ++ p36_front1Keys116 ++ p36_front1Keys118 ++ p36_front1Keys120 ++ p36_front1Keys122 ++ p36_front1Keys124 ++ p36_front1Keys126 ++ p36_front1Keys128 ++ p36_front1Keys130 ++ p36_front1Keys132 ++ p36_front1Keys134 ++ p36_front1Keys136 ++ p36_front1Keys138 ++ p36_front1Keys140 ++ p36_front1Keys142 ++ p36_front1Keys144 ++ p36_front1Keys146 ++ p36_front1Keys148 ++ p36_front1Keys150 ++ p36_front1Keys152 ++ p36_front1Keys154 ++ p36_front1Keys156 ++ p36_front1Keys158 ++ p36_front1Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front1Test0, p36_front1Test2, p36_front1Test4, p36_front1Test6, p36_front1Test8, p36_front1Test10, p36_front1Test12, p36_front1Test14, p36_front1Test16, p36_front1Test18, p36_front1Test20, p36_front1Test22, p36_front1Test24, p36_front1Test26, p36_front1Test28, p36_front1Test30, p36_front1Test32, p36_front1Test34, p36_front1Test36, p36_front1Test38, p36_front1Test40, p36_front1Test42, p36_front1Test44, p36_front1Test46, p36_front1Test48, p36_front1Test50, p36_front1Test52, p36_front1Test54, p36_front1Test56, p36_front1Test58, p36_front1Test60, p36_front1Test62, p36_front1Test64, p36_front1Test66, p36_front1Test68, p36_front1Test70, p36_front1Test72, p36_front1Test74, p36_front1Test76, p36_front1Test78, p36_front1Test80, p36_front1Test82, p36_front1Test84, p36_front1Test86, p36_front1Test88, p36_front1Test90, p36_front1Test92, p36_front1Test94, p36_front1Test96, p36_front1Test98, p36_front1Test100, p36_front1Test102, p36_front1Test104, p36_front1Test106, p36_front1Test108, p36_front1Test110, p36_front1Test112, p36_front1Test114, p36_front1Test116, p36_front1Test118, p36_front1Test120, p36_front1Test122, p36_front1Test124, p36_front1Test126, p36_front1Test128, p36_front1Test130, p36_front1Test132, p36_front1Test134, p36_front1Test136, p36_front1Test138, p36_front1Test140, p36_front1Test142, p36_front1Test144, p36_front1Test146, p36_front1Test148, p36_front1Test150, p36_front1Test152, p36_front1Test154, p36_front1Test156, p36_front1Test158, p36_front1Test160]

end Erdos151.Order67.Master
