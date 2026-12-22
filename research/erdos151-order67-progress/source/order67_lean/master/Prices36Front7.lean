import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front7Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-6907161149238,0,19307969873,0,19307969873,0,0,[(11,780834695821)],[]⟩
 else ⟨0,0,0,0,19307969873,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,19307969873,0,19307969873,80312761170,0,[(10,176233326597)],[]⟩
 else (if j < 57 then ⟨0,0,-6489073974666,0,19307969873,0,19307969873,0,0,[(9,864445765169)],[]⟩
 else ⟨0,0,0,0,19307969873,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-38615939747,0,19307969873,0,79876966941,0,0,[(9,147728205734)],[]⟩
 else ⟨0,-9994819130435,-6093762461486,0,19307969873,0,19307969873,0,0,[(10,777578296628)],[]⟩)
 else (if j < 62 then ⟨0,-9917587250941,0,0,19307969873,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-9994819130435,0,0,19307969873,0,33025347335,0,0,[(9,186891167200)],[]⟩
 else ⟨-38615939747,0,-5984439330242,0,19307969873,0,19307969873,0,0,[(9,764921627684)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-38615939747,0,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨-38615939747,0,-77231879493,0,19307969873,0,139685372096,0,0,[(8,122135899801)],[]⟩)
 else (if j < 117 then ⟨0,-10975943895926,-5492836508045,0,19307969873,0,19307969873,0,0,[(11,616706765446)],[]⟩
 else (if j < 118 then ⟨0,-10975943895926,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,67858804371,0,0,[(8,166194231450)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-9956203190688,-5179620006847,0,19307969873,0,19307969873,0,0,[(8,176233326597)],[]⟩
 else ⟨0,-9917587250941,0,0,19307969873,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-9956203190688,0,0,19307969873,0,25272619336,0,0,[(8,170268677134)],[]⟩
 else (if j < 169 then ⟨-10164212685153,0,-2331121793906,0,19307969873,0,19307969873,0,0,[(10,283989451988)],[]⟩
 else ⟨-77231879493,0,0,0,19307969873,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-77231879493,0,-115847819240,0,19307969873,0,209989402872,0,0,[(6,104103424203)],[]⟩
 else ⟨-38615939747,-12034300540911,-77231879493,0,19307969873,0,796826065731,0,0,[(8,122135899801)],[]⟩)
 else (if j < 174 then ⟨-38615939747,-12034300540911,0,0,19307969873,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-38615939747,-12034300540911,-77231879493,0,19307969873,0,118817966678,0,0,[(7,139583885487)],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,734774149036,0,0,[(7,189936264515)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-10975943895926,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,51227544905,0,0,[(7,189936264515)],[]⟩)
 else (if j < 181 then ⟨0,-9917587250941,0,0,19307969873,0,706713589182,0,0,[(11,152910954981)],[]⟩
 else (if j < 182 then ⟨0,-9917587250941,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-9917587250941,0,0,19307969873,0,19307969873,0,0,[(7,240288643542)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-115847819240,0,-154463758987,0,19307969873,0,884731153119,0,0,[(8,34019236503)],[]⟩
 else ⟨-115847819240,0,0,0,19307969873,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-115847819240,0,-154463758987,0,19307969873,0,366164815910,0,0,[(7,38879127432)],[]⟩
 else (if j < 229 then ⟨-77231879493,-12563478863403,-115847819240,0,19307969873,0,754010309751,0,0,[(7,89231506459)],[]⟩
 else ⟨-77231879493,-12563478863403,0,0,19307969873,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-77231879493,-12563478863403,-115847819240,0,19307969873,0,221949609100,0,0,[(6,104103424203)],[]⟩
 else ⟨-38615939747,-12034300540911,-77231879493,0,19307969873,0,644618265633,0,0,[(6,162847866402)],[]⟩)
 else (if j < 234 then ⟨-38615939747,-12034300540911,0,0,19307969873,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-38615939747,-12034300540911,-77231879493,0,19307969873,0,100032692415,0,0,[(6,162847866402)],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,591066650492,0,0,[(11,120868531964)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-10975943895926,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,36494406025,0,0,[(6,221592308600)],[]⟩)
 else (if j < 241 then ⟨0,-12118217001788,0,0,19307969873,0,390492478984,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-9917587250941,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-9917587250941,0,0,19307969873,0,19307969873,0,0,[(6,280336750799)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-154463758987,0,-273392459903,0,19307969873,0,793501907455,0,0,[],[]⟩
 else ⟨-154463758987,0,0,0,19307969873,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-115847819240,-13150806106828,-154463758987,0,19307969873,0,127502823464,0,0,[(4,68038473006)],[]⟩
 else (if j < 288 then ⟨-115847819240,-13150806106828,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨-77231879493,-12563478863403,-115847819240,0,19307969873,0,475765257265,0,0,[(7,89231506459)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-77231879493,-12563478863403,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨-38615939747,-12034300540911,-77231879493,0,19307969873,0,223256110921,0,0,[],[]⟩)
 else (if j < 294 then ⟨-38615939747,-12034300540911,0,0,19307969873,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-38615939747,-12034300540911,-77231879493,0,19307969873,0,67306216621,305263600080,0,[(10,128235079849)],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,19307969873,0,0,[(2,469622712697),(3,130102808737)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-10975943895926,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-10975943895926,-38615939747,0,19307969873,0,19307969873,432779414363,0,[(10,176233326597)],[]⟩)
 else (if j < 301 then ⟨0,-9917587250941,0,0,19307969873,0,19307969873,0,0,[(2,602793908479),(11,43312062531)],[]⟩
 else (if j < 302 then ⟨0,-9917587250941,0,0,19307969873,0,0,0,0,[],[]⟩
 else ⟨0,-9917587250941,0,0,19307969873,0,28745430075,0,0,[(10,166795866395)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5095580034235,0,-1836484263783,0,123727879345,19307969873,1176527397075,0,0,[(2,461946554259)],[]⟩
 else ⟨9272324021188,0,0,0,460675298363,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5134195973982,-8219371302359,-1797868324036,0,123727879345,19307969873,1109093549905,0,0,[(10,113273292746)],[]⟩
 else (if j < 344 then ⟨9238967845479,-4345057792738,0,0,411747903175,19307969873,0,0,0,[],[]⟩
 else ⟨5172811913728,-7591118772079,-1759252384290,0,147958027760,19307969873,139859667255,0,0,[(1,1147731559083)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨9415580034235,-3236160508275,0,0,369857036315,19307969873,0,0,0,[],[]⟩
 else ⟨5211427853475,-6962866241800,-1720636444543,0,157339120239,19307969873,817906706809,0,0,[],[]⟩)
 else (if j < 352 then ⟨9454195973982,-2283761055433,0,0,325111269588,19307969873,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5250043793222,-6334613711521,-1682020504796,0,140795678577,19307969873,652514767606,0,0,[(2,30733251846)],[]⟩
 else ⟨9462569611742,-1536041934999,0,7560575497,284200270009,19307969873,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5179512929406,-5971376950023,-1779838069503,13643350445,181897946025,19307969873,482009306077,0,0,[(10,147544496890)],[]⟩
 else ⟨9530892988367,-607954053923,0,133716277,261362041860,19307969873,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5070311578227,-1604788625303,0,19307969873,19307969873,65590445993,0,0,[(10,175925238429)],[]⟩
 else (if j < 392 then ⟨0,-117481592313,0,0,228752459016,19307969873,0,0,0,[],[]⟩
 else ⟨5056964094488,0,-1875100203530,0,19307969873,19307969873,1393954324567,0,0,[(6,60431106064)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨9057042128003,0,0,0,482758542543,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5095580034235,-8998483309865,-1836484263783,0,126456549434,19307969873,1168782318447,0,0,[(2,451031873903)],[]⟩
 else ⟨9338348154742,-4965676103069,0,0,394498372049,19307969873,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5134195973982,-8219371302359,-1797868324036,0,112971828542,19307969873,908125158504,0,0,[],[]⟩
 else (if j < 404 then ⟨9376964094488,-3983782627369,0,0,379070292864,19307969873,0,0,0,[],[]⟩
 else ⟨5129153192303,-7890598650482,-1813825786071,5457340178,179327905489,19307969873,841676846691,0,0,[(2,63595871794),(11,68969646664)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨9415580034235,-2896715379701,0,0,335912523458,19307969873,0,0,0,[],[]⟩
 else ⟨5145939771337,-7230694555041,-1802496547215,8186010267,179273142079,19307969873,19307969873,0,0,[(1,1031167560291),(9,6501209183)],[]⟩)
 else (if j < 412 then ⟨9454195973982,-1978617441756,0,0,294166500658,19307969873,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5250043793222,-6334613711521,-1682020504796,0,140795678577,19307969873,195541296470,0,0,[],[]⟩
 else ⟨9492811913728,-1171758302880,0,0,259456398610,19307969873,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5272702270934,-5746382327221,-1663351392593,1994682754,193546613716,19307969873,324624402086,0,0,[(10,140555296276)],[]⟩
 else ⟨9531427853475,-500191076328,0,0,230787568291,19307969873,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5031695638480,-1604788625303,0,119587011520,19307969873,19307969873,0,0,[(3,176233326597)],[]⟩
 else (if j < 452 then ⟨0,-6104201105,0,339122284,199382060938,19307969873,0,0,0,[],[]⟩
 else ⟨5056964094488,-9914960729137,-1875100203530,0,163526572464,19307969873,1597074621912,0,0,[(5,63413271676)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨7112297222411,-4378101517857,0,7625134582,261212574209,0,0,0,0,[],[]⟩
 else ⟨5404507552208,-9240614621727,-1836484263783,0,195541296470,0,160853889135,0,0,[(6,34687407335)],[]⟩)
 else (if j < 460 then ⟨9511297735298,-4974200677027,0,8883742371,395268614614,8883742371,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5421294131242,-8570014899568,-1825155024927,2728670089,192812626381,0,722311834660,0,0,[(2,248682865750)],[]⟩
 else ⟨9341033583521,-3708613899643,0,8982627742,335384690156,19307969873,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5129153192303,-7976647056903,-1813825786071,5457340178,190083956292,19307969873,19307969873,0,0,[(1,726105831950),(8,9212952315)],[]⟩
 else ⟨9415580034235,-2542318703032,0,0,298481868006,19307969873,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5211427853475,-7164375543753,-1720636444543,0,195541296470,19307969873,212539526607,0,0,[],[]⟩
 else (if j < 472 then ⟨9454195973982,-1774416980195,0,0,268641442963,19307969873,0,0,0,[],[]⟩
 else ⟨5250043793222,-6553596183092,-1682020504796,0,195541296470,19307969873,86397667641,0,0,[(10,118474504729)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9489623634727,-1056762505484,0,797069750,242092912371,19307969873,0,0,0,[],[]⟩
 else ⟨5288659732968,-5714467403152,-1643404565050,0,195541296470,19307969873,234533086353,0,0,[],[]⟩)
 else (if j < 480 then ⟨9531427853475,-458339770855,0,0,209861915554,19307969873,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5233079698733,-1604788625303,0,195541296470,19307969873,256578212687,0,0,[(11,126689533294)],[]⟩
 else ⟨0,0,0,0,172567393750,19307969873,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-9680202317522,-1875100203530,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9299732214995,-3715876362918,0,0,0,19307969873,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9042967831859,-1836484263783,0,0,0,195541296470,0,0,[],[]⟩
 else (if j < 520 then ⟨9338348154742,-3087623832638,0,0,0,19307969873,0,0,0,[],[]⟩
 else ⟨0,-8405733346195,-1797868324036,0,0,0,195541296470,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9376964094488,-2459371302359,0,0,0,19307969873,0,0,0,[],[]⟩
 else ⟨0,-7768498860532,-1759252384290,0,0,0,195541296470,0,0,[],[]⟩)
 else (if j < 528 then ⟨9384060090960,-2004478460089,0,7879985819,0,19307969873,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7131264374868,-1720636444543,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9454195973982,-1412554663573,0,0,0,19307969873,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6494029889205,-1682020504796,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9492811913728,-874760123245,0,0,0,19307969873,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5856795403541,-1643404565050,0,0,0,195541296470,0,0,[],[]⟩
 else (if j < 540 then ⟨9531427853475,-705578313934,0,0,0,19307969873,0,0,0,[],[]⟩
 else ⟨0,-5280000000000,-1604788625303,0,0,0,195541296470,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-56714504165,0,0,0,19307969873,0,0,0,[],[]⟩
 else ⟨9299732214995,-3715876362918,0,0,0,19307969873,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9185295832249,-1836484263783,0,0,0,195541296470,0,0,[],[]⟩
 else (if j < 580 then ⟨8373176011671,-3087623832638,0,0,0,19307969873,0,0,0,[],[]⟩
 else ⟨0,-8548061346585,-1797868324036,0,0,0,195541296470,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9763123491955,-3277447768037,0,0,327744776804,0,0,0,0,[],[]⟩
 else ⟨0,-7910826860921,-1759252384290,0,0,0,195541296470,0,0,[],[]⟩)
 else (if j < 588 then ⟨9415580034235,-2386751879493,0,0,279036015063,19307969873,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7273592375258,-1720636444543,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9454195973982,-1412554663573,0,0,78513318672,19307969873,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6636357889594,-1682020504796,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9492811913728,-874760123245,0,0,159505648750,19307969873,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5999123403931,-1643404565050,0,0,0,195541296470,0,0,[],[]⟩
 else (if j < 600 then ⟨9531427853475,-517132885998,0,0,239258473126,19307969873,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-1604788625303,0,0,0,195541296470,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,199382060938,19307969873,0,0,0,[],[]⟩
 else ⟨9977048260989,-2835083123858,0,0,0,0,0,0,0,[],[⟨1,1,136,84180236260⟩]⟩)
 else (if j < 641 then ⟨0,-8690389346975,-1797868324036,0,0,0,195541296470,0,0,[],[]⟩
 else (if j < 644 then ⟨10242318093103,-1956110828023,0,1493770151,0,0,0,0,0,[],[⟨1,2,122,130123631222⟩]⟩
 else ⟨0,-8053154861311,-1759252384290,0,0,0,195541296470,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10993453238617,-1720892129408,0,0,0,0,0,0,0,[],[⟨1,2,122,198618967819⟩]⟩
 else ⟨0,-7415920375648,-1720636444543,0,0,0,195541296470,0,0,[],[]⟩)
 else (if j < 652 then ⟨9917907845258,-1587534967477,0,0,0,19307969873,0,0,0,[],[⟨2,1,286,90710567614⟩,⟨1,1,136,63860056145⟩]⟩
 else (if j < 653 then ⟨0,-6778685889984,-1682020504796,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9815792848186,-910561863420,0,0,0,19307969873,0,0,0,[],[⟨2,1,286,107660311486⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6141451404321,-1643404565050,0,0,0,195541296470,0,0,[],[]⟩
 else ⟨9873761226303,-521051657205,0,0,0,19307969873,0,0,0,[],[⟨2,1,286,114111124276⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-1604788625303,0,0,0,195541296470,0,0,[],[]⟩
 else (if j < 701 then ⟨0,109582423144,0,0,0,19307969873,0,0,0,[],[⟨1,1,136,197854070198⟩]⟩
 else ⟨10773007063096,-2675256695890,0,0,0,0,0,0,0,[],[⟨1,2,156,252470892785⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨10860096076686,-2116713289969,0,0,0,0,0,0,0,[],[⟨1,2,156,264589161246⟩]⟩
 else ⟨10392898471295,-1587534967477,0,0,0,0,0,0,0,[],[⟨1,2,156,11682388677⟩,⟨1,1,162,252906772569⟩]⟩)
 else (if j < 717 then ⟨10441050074828,-1189958409547,0,0,0,0,0,0,0,[],[⟨1,1,162,281039381816⟩]⟩
 else (if j < 721 then ⟨9979134772215,-1131365739222,0,3989365509,276776134947,0,0,0,0,[],[⟨1,1,162,46731222671⟩]⟩
 else ⟨0,-681891349038,0,0,296557294632,0,0,0,0,[],[⟨1,2,156,17568970507⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3155412964700,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10135142006386,-2969280797895,0,0,0,0,0,0,0,[],[⟨1,2,186,362477035150⟩]⟩
 else ⟨9987576570041,-2822542425153,0,10456391059,0,0,0,0,0,[],[⟨1,2,186,375293316102⟩]⟩))
 else (if j < 777 then ⟨9654194837113,-2433758730264,0,21512101605,0,0,0,0,0,[],[⟨1,2,186,362586561970⟩]⟩
 else (if j < 781 then ⟨10089075673774,-1996939949372,0,25806766281,151235769414,0,0,0,0,[],[⟨1,2,186,188971276539⟩]⟩
 else ⟨0,-2159063085239,0,71164000195,0,0,0,0,0,[],[⟨1,2,186,318617242832⟩]⟩))))))))

def p36_front7 : Book := ⟨36,true,false,78527157726806,-91240625073605,-7986670811366,0,0,-9916097870490,19307969873,19307969873,⟨113,7,9,0,0,0,0,0⟩,p36_front7Rates⟩
def p36_front7Root : AcrossRates := ⟨0,50384697022,1813849092776,-533849092776,-6671664519000,7679358459432,3,24⟩
def p36_front7Ext : FrontRates := ⟨120000000000,0,6873203307087,27492813228346⟩

theorem p36_front7_upper : weightedUpper p36_front7 = -225402998240 := by decide +kernel

theorem p36_front7_private : PrivOK p36_front7 := by
  have a : groups.all (fun p => (p36_front7.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front7Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front7Test0 : p36_front7Keys0.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front7Test2 : p36_front7Keys2.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front7Test4 : p36_front7Keys4.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front7Test6 : p36_front7Keys6.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front7Test8 : p36_front7Keys8.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front7Test10 : p36_front7Keys10.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front7Test12 : p36_front7Keys12.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front7Test14 : p36_front7Keys14.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front7Test16 : p36_front7Keys16.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front7Test18 : p36_front7Keys18.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front7Test20 : p36_front7Keys20.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front7Test22 : p36_front7Keys22.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front7Test24 : p36_front7Keys24.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front7Test26 : p36_front7Keys26.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front7Test28 : p36_front7Keys28.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front7Test30 : p36_front7Keys30.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front7Test32 : p36_front7Keys32.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front7Test34 : p36_front7Keys34.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front7Test36 : p36_front7Keys36.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front7Test38 : p36_front7Keys38.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front7Test40 : p36_front7Keys40.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front7Test42 : p36_front7Keys42.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front7Test44 : p36_front7Keys44.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front7Test46 : p36_front7Keys46.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front7Test48 : p36_front7Keys48.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front7Test50 : p36_front7Keys50.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front7Test52 : p36_front7Keys52.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front7Test54 : p36_front7Keys54.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front7Test56 : p36_front7Keys56.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front7Test58 : p36_front7Keys58.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front7Test60 : p36_front7Keys60.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front7Test62 : p36_front7Keys62.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front7Test64 : p36_front7Keys64.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front7Test66 : p36_front7Keys66.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front7Test68 : p36_front7Keys68.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front7Test70 : p36_front7Keys70.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front7Test72 : p36_front7Keys72.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front7Test74 : p36_front7Keys74.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front7Test76 : p36_front7Keys76.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front7Test78 : p36_front7Keys78.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front7Test80 : p36_front7Keys80.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front7Test82 : p36_front7Keys82.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front7Test84 : p36_front7Keys84.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front7Test86 : p36_front7Keys86.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front7Test88 : p36_front7Keys88.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front7Test90 : p36_front7Keys90.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front7Test92 : p36_front7Keys92.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front7Test94 : p36_front7Keys94.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front7Test96 : p36_front7Keys96.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front7Test98 : p36_front7Keys98.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front7Test100 : p36_front7Keys100.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front7Test102 : p36_front7Keys102.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front7Test104 : p36_front7Keys104.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front7Test106 : p36_front7Keys106.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front7Test108 : p36_front7Keys108.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front7Test110 : p36_front7Keys110.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front7Test112 : p36_front7Keys112.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front7Test114 : p36_front7Keys114.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front7Test116 : p36_front7Keys116.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front7Test118 : p36_front7Keys118.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front7Test120 : p36_front7Keys120.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front7Test122 : p36_front7Keys122.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front7Test124 : p36_front7Keys124.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front7Test126 : p36_front7Keys126.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front7Test128 : p36_front7Keys128.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front7Test130 : p36_front7Keys130.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front7Test132 : p36_front7Keys132.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front7Test134 : p36_front7Keys134.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front7Test136 : p36_front7Keys136.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front7Test138 : p36_front7Keys138.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front7Test140 : p36_front7Keys140.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front7Test142 : p36_front7Keys142.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front7Test144 : p36_front7Keys144.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front7Test146 : p36_front7Keys146.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front7Test148 : p36_front7Keys148.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front7Test150 : p36_front7Keys150.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front7Test152 : p36_front7Keys152.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front7Test154 : p36_front7Keys154.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front7Test156 : p36_front7Keys156.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front7Test158 : p36_front7Keys158.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel
private def p36_front7Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front7Test160 : p36_front7Keys160.all (frontier36Test p36_front7 p36_front7Root p36_front7Ext) = true := by decide +kernel

theorem p36_front7_checked : Frontier36Checked p36_front7 p36_front7Root p36_front7Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front7Keys0 ++ p36_front7Keys2 ++ p36_front7Keys4 ++ p36_front7Keys6 ++ p36_front7Keys8 ++ p36_front7Keys10 ++ p36_front7Keys12 ++ p36_front7Keys14 ++ p36_front7Keys16 ++ p36_front7Keys18 ++ p36_front7Keys20 ++ p36_front7Keys22 ++ p36_front7Keys24 ++ p36_front7Keys26 ++ p36_front7Keys28 ++ p36_front7Keys30 ++ p36_front7Keys32 ++ p36_front7Keys34 ++ p36_front7Keys36 ++ p36_front7Keys38 ++ p36_front7Keys40 ++ p36_front7Keys42 ++ p36_front7Keys44 ++ p36_front7Keys46 ++ p36_front7Keys48 ++ p36_front7Keys50 ++ p36_front7Keys52 ++ p36_front7Keys54 ++ p36_front7Keys56 ++ p36_front7Keys58 ++ p36_front7Keys60 ++ p36_front7Keys62 ++ p36_front7Keys64 ++ p36_front7Keys66 ++ p36_front7Keys68 ++ p36_front7Keys70 ++ p36_front7Keys72 ++ p36_front7Keys74 ++ p36_front7Keys76 ++ p36_front7Keys78 ++ p36_front7Keys80 ++ p36_front7Keys82 ++ p36_front7Keys84 ++ p36_front7Keys86 ++ p36_front7Keys88 ++ p36_front7Keys90 ++ p36_front7Keys92 ++ p36_front7Keys94 ++ p36_front7Keys96 ++ p36_front7Keys98 ++ p36_front7Keys100 ++ p36_front7Keys102 ++ p36_front7Keys104 ++ p36_front7Keys106 ++ p36_front7Keys108 ++ p36_front7Keys110 ++ p36_front7Keys112 ++ p36_front7Keys114 ++ p36_front7Keys116 ++ p36_front7Keys118 ++ p36_front7Keys120 ++ p36_front7Keys122 ++ p36_front7Keys124 ++ p36_front7Keys126 ++ p36_front7Keys128 ++ p36_front7Keys130 ++ p36_front7Keys132 ++ p36_front7Keys134 ++ p36_front7Keys136 ++ p36_front7Keys138 ++ p36_front7Keys140 ++ p36_front7Keys142 ++ p36_front7Keys144 ++ p36_front7Keys146 ++ p36_front7Keys148 ++ p36_front7Keys150 ++ p36_front7Keys152 ++ p36_front7Keys154 ++ p36_front7Keys156 ++ p36_front7Keys158 ++ p36_front7Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front7Test0, p36_front7Test2, p36_front7Test4, p36_front7Test6, p36_front7Test8, p36_front7Test10, p36_front7Test12, p36_front7Test14, p36_front7Test16, p36_front7Test18, p36_front7Test20, p36_front7Test22, p36_front7Test24, p36_front7Test26, p36_front7Test28, p36_front7Test30, p36_front7Test32, p36_front7Test34, p36_front7Test36, p36_front7Test38, p36_front7Test40, p36_front7Test42, p36_front7Test44, p36_front7Test46, p36_front7Test48, p36_front7Test50, p36_front7Test52, p36_front7Test54, p36_front7Test56, p36_front7Test58, p36_front7Test60, p36_front7Test62, p36_front7Test64, p36_front7Test66, p36_front7Test68, p36_front7Test70, p36_front7Test72, p36_front7Test74, p36_front7Test76, p36_front7Test78, p36_front7Test80, p36_front7Test82, p36_front7Test84, p36_front7Test86, p36_front7Test88, p36_front7Test90, p36_front7Test92, p36_front7Test94, p36_front7Test96, p36_front7Test98, p36_front7Test100, p36_front7Test102, p36_front7Test104, p36_front7Test106, p36_front7Test108, p36_front7Test110, p36_front7Test112, p36_front7Test114, p36_front7Test116, p36_front7Test118, p36_front7Test120, p36_front7Test122, p36_front7Test124, p36_front7Test126, p36_front7Test128, p36_front7Test130, p36_front7Test132, p36_front7Test134, p36_front7Test136, p36_front7Test138, p36_front7Test140, p36_front7Test142, p36_front7Test144, p36_front7Test146, p36_front7Test148, p36_front7Test150, p36_front7Test152, p36_front7Test154, p36_front7Test156, p36_front7Test158, p36_front7Test160]

end Erdos151.Order67.Master
