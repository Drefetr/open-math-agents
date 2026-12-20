import order67_lean.master.MiddleRows

/-! Integer prices for H = 31, with 26 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p31_e26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,32346489,0,780122330,0,0,[],[]⟩
 else ⟨0,0,0,0,1613132769,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,32346489,0,32346489,0,0,[(10,1957806939)],[]⟩
 else (if j < 57 then ⟨0,0,-64692979,0,32346489,0,845293935,0,0,[],[]⟩
 else ⟨-178617498619,0,0,0,32346489,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-64692979,0,32346489,0,121693263,0,0,[(9,2043990619)],[]⟩
 else ⟨0,-72995257091,0,0,32346489,0,32346489,0,0,[(4,86550090),(9,551599782)],[]⟩)
 else (if j < 62 then ⟨0,-178746884576,0,0,32346489,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-9125604916,0,0,32346489,0,32346489,0,0,[(9,638149873)],[]⟩
 else ⟨-64692979,0,-129385958,0,32346489,0,920806765,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-80608749309,0,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨-64692979,0,-129385958,0,32346489,0,253631806,0,0,[(8,416864556)],[]⟩)
 else (if j < 117 then ⟨0,-59214208830,-64692979,0,32346489,0,154440790,0,0,[(8,516055572)],[]⟩
 else (if j < 118 then ⟨0,-161346884576,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-17345508130,-64692979,0,32346489,0,32346489,0,0,[(8,2299489446)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-9082476264,0,0,32346489,0,705628487,0,0,[(8,663824800)],[]⟩
 else ⟨0,-80738135267,0,0,32346489,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-9082476264,0,0,32346489,0,32637899,0,0,[(8,637858463)],[]⟩
 else (if j < 169 then ⟨-129385958,0,-194078936,0,32346489,0,711529349,0,0,[(3,556663670)],[]⟩
 else ⟨-47939166206,0,0,0,32346489,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-129385958,0,-194078936,0,32346489,0,439028785,0,0,[(8,231467577)],[]⟩
 else ⟨-64692979,-13965176912,-129385958,0,32346489,0,792915153,0,0,[(7,420898679)],[]⟩)
 else (if j < 174 then ⟨-64692979,-143817498619,0,0,32346489,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-64692979,-25436025386,-129385958,0,32346489,0,32346489,0,0,[(7,2459108821)],[]⟩
 else ⟨0,-11126669904,-64692979,0,32346489,0,669874133,0,0,[(7,589777797)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-72038135267,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-11126669904,-64692979,0,32346489,0,100486277,0,0,[(7,570010085)],[]⟩)
 else (if j < 181 then ⟨0,-9039347611,0,0,32346489,0,601734345,0,0,[(7,758656915)],[]⟩
 else (if j < 182 then ⟨0,-48068552164,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-9039347611,0,0,32346489,0,32346489,0,0,[(7,638149873)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-194078936,0,-258771915,0,32346489,0,1097337280,0,0,[(5,78738253)],[]⟩
 else ⟨-31604374655,0,0,0,32346489,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-194078936,0,-258771915,0,32346489,0,770788648,0,0,[],[]⟩
 else (if j < 229 then ⟨-129385958,-15886267352,-194078936,0,32346489,0,787873825,0,0,[(6,278331835)],[]⟩
 else ⟨-129385958,-126158726703,0,0,32346489,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-129385958,-33591235620,-194078936,0,32346489,0,32346489,0,0,[(6,638149873)],[]⟩
 else ⟨-64692979,-13965176912,-129385958,0,32346489,0,547141395,0,0,[(6,491048459)],[]⟩)
 else (if j < 234 then ⟨-64692979,-63273442288,0,0,32346489,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-64692979,-13965176912,-129385958,0,32346489,0,183057318,0,0,[(6,487439044)],[]⟩
 else ⟨0,-11105105578,-64692979,0,32346489,0,448359782,0,0,[(6,688074097)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-42268552164,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-11105105578,-64692979,0,32346489,0,79785632,0,0,[(6,590710730)],[]⟩)
 else (if j < 241 then ⟨0,-9017783285,0,0,32346489,0,403920790,0,0,[(6,778036437)],[]⟩
 else (if j < 242 then ⟨0,-31733760612,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-9017783285,0,0,32346489,0,33326686,0,0,[(6,637169676)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-258771915,0,-1206073373,0,32346489,0,1014455855,0,0,[],[]⟩
 else ⟨-21803499724,0,0,0,32346489,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-194078936,-18746001915,-258771915,0,32346489,0,403966638,0,0,[(1,393691266)],[]⟩
 else (if j < 288 then ⟨-194078936,-108370568831,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨-129385958,-15886267352,-194078936,0,32346489,0,352335103,0,0,[(5,333998202)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-129385958,-54444056330,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨-64692979,-13965176912,-129385958,0,32346489,0,81238211,0,0,[(5,589258151)],[]⟩)
 else (if j < 294 then ⟨-64692979,-36425423511,0,0,32346489,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-64692979,-13965176912,-129385958,0,32346489,0,84293943,0,0,[(10,586202419)],[]⟩
 else ⟨0,-11083541252,-64692979,0,32346489,0,32346489,0,0,[(5,678383775)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-27383760612,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-11083541252,-64692979,0,32346489,0,32346489,0,0,[(10,638149873)],[]⟩)
 else (if j < 301 then ⟨0,-8996218959,0,0,32346489,0,32346489,0,0,[(5,719498407)],[]⟩
 else (if j < 302 then ⟨0,-21932885681,0,0,32346489,0,0,0,0,[],[]⟩
 else ⟨0,-8996218959,0,0,32346489,0,32346489,0,0,[(10,638149873)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨3167823027,0,-11989304269,623423401,0,32346489,1633054887,0,0,[],[]⟩
 else ⟨-8359089514,0,0,10782163,0,32346489,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3936996864,-18979568887,-9145203908,535363294,135133068,32346489,1417084078,0,0,[],[]⟩
 else (if j < 344 then ⟨8047388603,-90714944992,0,21564326,0,32346489,0,0,0,[],[]⟩
 else ⟨4001689843,-16451321275,-9080510929,535363294,135133068,32346489,730478681,0,0,[(4,276315411)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8112081582,-41527857131,0,21564326,0,32346489,0,0,0,[],[]⟩
 else ⟨5026602673,-11803876374,-8055598099,415335812,255160550,32346489,374037103,0,0,[(4,672658302)],[]⟩)
 else (if j < 352 then ⟨8176774561,-25089032525,0,21564326,0,32346489,0,0,0,[],[]⟩
 else (if j < 353 then ⟨7729829737,-4461488979,-6012004556,85519052,584977310,32346489,336527291,0,0,[(4,1113882093)],[]⟩
 else ⟨8284596192,-16810318324,0,10782163,0,32346489,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨8200223194,-2618290663,-5643036219,34806492,635689870,32346489,231355787,0,0,[(4,1165275383)],[]⟩
 else ⟨8349289171,-11830151208,0,10782163,0,32346489,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-924096467,-5181212445,0,623423401,32346489,132298592,0,0,[(3,10189230),(4,1232563230)],[]⟩
 else (if j < 392 then ⟨0,-8488475471,0,10782163,0,32346489,0,0,0,[],[]⟩
 else ⟨3244090190,0,-14212850327,670496362,0,0,2413920757,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-4697703291,0,0,10782163,0,32346489,0,0,0,[],[]⟩
 else (if j < 397 then ⟨3872303885,-21872073694,-10486196632,535363294,135133068,32346489,1691599977,0,0,[],[]⟩
 else ⟨7982695625,-81362333596,0,21564326,0,32346489,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4897216715,-16421775900,-8184984056,415335812,255160550,32346489,1148781097,0,0,[],[]⟩
 else (if j < 404 then ⟨8047388603,-36916244411,0,21564326,0,32346489,0,0,0,[],[]⟩
 else ⟨7602870355,-7383677015,-6139570582,85215730,585280632,32346489,797997265,0,0,[(3,911604598)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨8112081582,-22057752697,0,21564326,0,32346489,0,0,0,[],[]⟩
 else ⟨7665136759,-5802481702,-6076697534,85519052,584977310,32346489,448267598,0,0,[(3,1059742876)],[]⟩)
 else (if j < 412 then ⟨8176774561,-14596160351,0,21564326,0,32346489,0,0,0,[],[]⟩
 else (if j < 413 then ⟨8284596192,-3499953339,-5563583225,10782163,659714199,32346489,283157251,0,0,[(3,1128267262)],[]⟩
 else ⟨8284596192,-10020009042,0,10782163,0,32346489,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨8349289171,-2135919782,-5434197268,0,670496362,32346489,167600218,0,0,[(2,205682039),(3,1059670289)],[]⟩
 else ⟨8349289171,-7001587993,0,10782163,0,32346489,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1069259658,-5369504289,0,670496362,32346489,179225039,0,0,[(2,204418052),(3,1038948620)],[]⟩
 else (if j < 452 then ⟨0,-4685380819,0,0,10782163,32346489,0,0,0,[],[]⟩
 else ⟨4325154736,-25199121590,-11956575313,535363294,135133068,0,2210985182,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨8521803781,-71643128653,0,10782163,0,0,0,0,0,[],[]⟩
 else ⟨4830097161,-19385646768,-9220544820,415639134,254857228,32346489,1128840750,0,0,[],[]⟩)
 else (if j < 460 then ⟨7982695625,-32239938713,0,21564326,0,32346489,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6263550797,-14170414316,-7548391368,309237031,361259331,0,453974918,0,0,[(2,216521444)],[]⟩
 else ⟨8047388603,-18983344218,0,21564326,0,32346489,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8155210235,-6276914105,-5692969183,10782163,659714199,32346489,642268552,0,0,[(2,951464442)],[]⟩
 else ⟨8112081582,-12322700481,0,21564326,0,32346489,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨8219903213,-4691472286,-5628276204,10782163,659714199,32346489,320355686,0,0,[(2,1054251020)],[]⟩
 else (if j < 472 then ⟨8219903213,-7968346422,0,0,10782163,32346489,0,0,0,[],[]⟩
 else ⟨8284596192,-3305874402,-5498890246,0,670496362,32346489,111523950,0,0,[(2,1157037599)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨8284596192,-5493136188,0,10782163,0,32346489,0,0,0,[],[]⟩
 else ⟨8349289171,-2071226803,-5434197268,0,670496362,32346489,136683138,0,0,[(2,1171764071)],[]⟩)
 else (if j < 480 then ⟨8349289171,-3552614267,0,10782163,0,32346489,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-1026131006,-5369504289,0,670496362,32346489,244191808,0,0,[(2,1139417582)],[]⟩
 else ⟨0,-1962445788,0,0,10782163,32346489,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-13069397645,-5884456218,0,0,0,670496362,0,0,[],[]⟩
 else ⟨-7951224339,-62256135039,0,2069910678,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10259704443,-5569370317,0,0,0,670496362,0,0,[],[]⟩
 else (if j < 520 then ⟨8672754065,-15305134603,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7450011241,-5504677339,0,0,0,670496362,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨8047388603,-10016894121,0,21564326,0,32346489,0,0,0,[],[]⟩
 else ⟨0,-5326675765,-5439984360,0,0,0,670496362,0,0,[],[]⟩)
 else (if j < 528 then ⟨8155210235,-6322093136,0,10782163,0,32346489,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-3449698018,-5375291381,0,0,0,670496362,0,0,[],[]⟩
 else ⟨7624345660,-3665341280,0,10782163,0,32346489,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-2044012315,-5310598402,0,0,0,670496362,0,0,[],[]⟩
 else ⟨8284596192,-2259655577,0,10782163,0,32346489,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-1099066081,-5245905423,0,0,0,670496362,0,0,[],[]⟩
 else (if j < 540 then ⟨8314965391,-840294166,0,0,0,32346489,0,0,0,[],[]⟩
 else ⟨0,-258771915,-5181212445,0,0,0,670496362,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,243871018,32346489,0,0,0,[],[]⟩
 else ⟨-5474463067,-55053727446,0,1760315519,432776251,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10342516048,-5569370317,0,0,0,670496362,0,0,[],[]⟩
 else (if j < 580 then ⟨8501786248,-10749754876,0,21370977,552971072,0,0,0,0,[],[]⟩
 else ⟨0,-7532822846,-5504677339,0,0,0,670496362,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8564932434,-7667547866,0,0,662383730,10782163,0,0,0,[],[]⟩
 else ⟨0,-5261982786,-5439984360,0,0,0,670496362,0,0,[],[]⟩)
 else (if j < 588 then ⟨8155210235,-5283547112,0,10782163,548063849,32346489,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-3385005039,-5375291381,0,0,0,670496362,0,0,[],[]⟩
 else ⟨8219903213,-3703942799,0,0,584977310,32346489,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-1979319336,-5310598402,0,0,0,670496362,0,0,[],[]⟩
 else ⟨8008588222,-2469295199,0,0,584977310,32346489,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1034373102,-5245905423,0,0,0,670496362,0,0,[],[]⟩
 else (if j < 600 then ⟨4905348047,-1234647600,0,0,584977310,32346489,0,0,0,[],[]⟩
 else ⟨0,-194078936,-5181212445,0,0,0,670496362,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,387800593,32346489,0,0,0,[],[]⟩
 else ⟨9088354117,-13393473336,0,0,0,0,0,0,0,[],[⟨3,1,435,359691575⟩]⟩)
 else (if j < 641 then ⟨0,-7615634452,-5504677339,0,0,0,670496362,0,0,[],[]⟩
 else (if j < 644 then ⟨9721641689,-9605452201,0,0,0,0,0,0,0,[],[⟨2,1,286,480272610⟩]⟩
 else ⟨0,-5197289807,-5439984360,0,0,0,670496362,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨9869080192,-6696682798,0,0,0,10782163,0,0,0,[],[⟨2,1,286,413151593⟩]⟩
 else ⟨0,-3320312060,-5375291381,0,0,0,670496362,0,0,[],[]⟩)
 else (if j < 652 then ⟨9360464844,-4756325458,0,0,0,32346489,0,0,0,[],[⟨2,1,286,380187210⟩]⟩
 else (if j < 653 then ⟨0,-1914626357,-5310598402,0,0,0,670496362,0,0,[],[]⟩
 else ⟨9369787630,-3300197090,0,0,0,32346489,0,0,0,[],[⟨2,1,286,361730479⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-969680123,-5245905423,0,0,0,670496362,0,0,[],[]⟩
 else ⟨6780806946,-1844068722,0,0,0,32346489,0,0,0,[],[⟨2,1,286,343273749⟩]⟩)
 else (if j < 661 then ⟨0,-129385958,-5181212445,0,0,0,670496362,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-3357430035,0,0,0,32346489,0,0,0,[],[⟨2,1,286,510410123⟩]⟩
 else ⟨9864224116,-9605452201,0,0,0,0,0,0,0,[],[⟨1,1,162,960545220⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨9928917095,-7684361761,0,0,0,0,0,0,0,[],[⟨1,1,162,960545220⟩]⟩
 else ⟨8919526329,-7767039267,0,0,895069787,0,0,0,0,[],[⟨1,1,162,244489390⟩]⟩)
 else (if j < 717 then ⟨7661790255,-6276046328,0,0,1125093062,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨2527391566,-5857270087,0,0,1185502127,32346489,0,0,0,[],[]⟩
 else ⟨0,-8037263355,0,73752292,1372500112,32346489,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨7819317135,-13013630503,0,0,0,0,0,0,0,[],[⟨1,2,186,1301363050⟩]⟩
 else (if j < 769 then ⟨7033186902,-12597026392,0,9974728,0,0,0,0,0,[],[⟨1,2,186,1429867282⟩]⟩
 else ⟨5454726013,-12823809923,0,0,0,0,0,0,0,[],[⟨1,2,186,1645236243⟩]⟩))
 else (if j < 777 then ⟨3898696672,-10275529926,0,0,0,0,0,0,0,[],[⟨1,2,186,1525041422⟩]⟩
 else (if j < 781 then ⟨-3134337766,-9054791185,0,73752292,0,0,0,0,0,[],[⟨1,2,186,1404846601⟩]⟩
 else ⟨0,-10938932731,0,113938111,0,0,0,0,0,[],[⟨1,2,186,1549585837⟩]⟩))))))))

def p31_e26 : Book := ⟨31,true,false,-150478879419,-200028463303,64692979,14267470989,2781818182,254828228872,32346489,10782163,⟨105,16,13,1,0,0,0,0⟩,p31_e26Rates⟩
def p31_e26Root : RootRates := ⟨0,0,32⟩

theorem p31_e26_upper : weightedUpper p31_e26 = -12158257873 := by decide +kernel

theorem p31_e26_private : PrivOK p31_e26 := by
  have a : groups.all (fun p => (p31_e26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p31_e26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p31_e26Test0 : p31_e26Keys0.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p31_e26Test2 : p31_e26Keys2.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p31_e26Test4 : p31_e26Keys4.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p31_e26Test6 : p31_e26Keys6.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p31_e26Test8 : p31_e26Keys8.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p31_e26Test10 : p31_e26Keys10.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p31_e26Test12 : p31_e26Keys12.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p31_e26Test14 : p31_e26Keys14.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p31_e26Test16 : p31_e26Keys16.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p31_e26Test18 : p31_e26Keys18.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p31_e26Test20 : p31_e26Keys20.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p31_e26Test22 : p31_e26Keys22.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p31_e26Test24 : p31_e26Keys24.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p31_e26Test26 : p31_e26Keys26.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p31_e26Test28 : p31_e26Keys28.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p31_e26Test30 : p31_e26Keys30.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p31_e26Test32 : p31_e26Keys32.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p31_e26Test34 : p31_e26Keys34.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p31_e26Test36 : p31_e26Keys36.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p31_e26Test38 : p31_e26Keys38.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p31_e26Test40 : p31_e26Keys40.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p31_e26Test42 : p31_e26Keys42.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p31_e26Test44 : p31_e26Keys44.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p31_e26Test46 : p31_e26Keys46.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p31_e26Test48 : p31_e26Keys48.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p31_e26Test50 : p31_e26Keys50.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p31_e26Test52 : p31_e26Keys52.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p31_e26Test54 : p31_e26Keys54.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p31_e26Test56 : p31_e26Keys56.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p31_e26Test58 : p31_e26Keys58.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p31_e26Test60 : p31_e26Keys60.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p31_e26Test62 : p31_e26Keys62.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p31_e26Test64 : p31_e26Keys64.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p31_e26Test66 : p31_e26Keys66.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p31_e26Test68 : p31_e26Keys68.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p31_e26Test70 : p31_e26Keys70.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p31_e26Test72 : p31_e26Keys72.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p31_e26Test74 : p31_e26Keys74.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p31_e26Test76 : p31_e26Keys76.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p31_e26Test78 : p31_e26Keys78.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p31_e26Test80 : p31_e26Keys80.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p31_e26Test82 : p31_e26Keys82.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p31_e26Test84 : p31_e26Keys84.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p31_e26Test86 : p31_e26Keys86.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p31_e26Test88 : p31_e26Keys88.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p31_e26Test90 : p31_e26Keys90.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p31_e26Test92 : p31_e26Keys92.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p31_e26Test94 : p31_e26Keys94.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p31_e26Test96 : p31_e26Keys96.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p31_e26Test98 : p31_e26Keys98.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p31_e26Test100 : p31_e26Keys100.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p31_e26Test102 : p31_e26Keys102.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p31_e26Test104 : p31_e26Keys104.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p31_e26Test106 : p31_e26Keys106.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p31_e26Test108 : p31_e26Keys108.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p31_e26Test110 : p31_e26Keys110.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p31_e26Test112 : p31_e26Keys112.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p31_e26Test114 : p31_e26Keys114.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p31_e26Test116 : p31_e26Keys116.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p31_e26Test118 : p31_e26Keys118.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p31_e26Test120 : p31_e26Keys120.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p31_e26Test122 : p31_e26Keys122.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p31_e26Test124 : p31_e26Keys124.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p31_e26Test126 : p31_e26Keys126.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p31_e26Test128 : p31_e26Keys128.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p31_e26Test130 : p31_e26Keys130.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p31_e26Test132 : p31_e26Keys132.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p31_e26Test134 : p31_e26Keys134.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p31_e26Test136 : p31_e26Keys136.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p31_e26Test138 : p31_e26Keys138.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p31_e26Test140 : p31_e26Keys140.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p31_e26Test142 : p31_e26Keys142.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p31_e26Test144 : p31_e26Keys144.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p31_e26Test146 : p31_e26Keys146.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p31_e26Test148 : p31_e26Keys148.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p31_e26Test150 : p31_e26Keys150.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p31_e26Test152 : p31_e26Keys152.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p31_e26Test154 : p31_e26Keys154.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p31_e26Test156 : p31_e26Keys156.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p31_e26Test158 : p31_e26Keys158.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel
private def p31_e26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p31_e26Test160 : p31_e26Keys160.all (middleTest p31_e26 p31_e26Root) = true := by decide +kernel

theorem p31_e26_checked : MiddleChecked p31_e26 p31_e26Root := by
  apply middle_of_test
  rw [show groups = p31_e26Keys0 ++ p31_e26Keys2 ++ p31_e26Keys4 ++ p31_e26Keys6 ++ p31_e26Keys8 ++ p31_e26Keys10 ++ p31_e26Keys12 ++ p31_e26Keys14 ++ p31_e26Keys16 ++ p31_e26Keys18 ++ p31_e26Keys20 ++ p31_e26Keys22 ++ p31_e26Keys24 ++ p31_e26Keys26 ++ p31_e26Keys28 ++ p31_e26Keys30 ++ p31_e26Keys32 ++ p31_e26Keys34 ++ p31_e26Keys36 ++ p31_e26Keys38 ++ p31_e26Keys40 ++ p31_e26Keys42 ++ p31_e26Keys44 ++ p31_e26Keys46 ++ p31_e26Keys48 ++ p31_e26Keys50 ++ p31_e26Keys52 ++ p31_e26Keys54 ++ p31_e26Keys56 ++ p31_e26Keys58 ++ p31_e26Keys60 ++ p31_e26Keys62 ++ p31_e26Keys64 ++ p31_e26Keys66 ++ p31_e26Keys68 ++ p31_e26Keys70 ++ p31_e26Keys72 ++ p31_e26Keys74 ++ p31_e26Keys76 ++ p31_e26Keys78 ++ p31_e26Keys80 ++ p31_e26Keys82 ++ p31_e26Keys84 ++ p31_e26Keys86 ++ p31_e26Keys88 ++ p31_e26Keys90 ++ p31_e26Keys92 ++ p31_e26Keys94 ++ p31_e26Keys96 ++ p31_e26Keys98 ++ p31_e26Keys100 ++ p31_e26Keys102 ++ p31_e26Keys104 ++ p31_e26Keys106 ++ p31_e26Keys108 ++ p31_e26Keys110 ++ p31_e26Keys112 ++ p31_e26Keys114 ++ p31_e26Keys116 ++ p31_e26Keys118 ++ p31_e26Keys120 ++ p31_e26Keys122 ++ p31_e26Keys124 ++ p31_e26Keys126 ++ p31_e26Keys128 ++ p31_e26Keys130 ++ p31_e26Keys132 ++ p31_e26Keys134 ++ p31_e26Keys136 ++ p31_e26Keys138 ++ p31_e26Keys140 ++ p31_e26Keys142 ++ p31_e26Keys144 ++ p31_e26Keys146 ++ p31_e26Keys148 ++ p31_e26Keys150 ++ p31_e26Keys152 ++ p31_e26Keys154 ++ p31_e26Keys156 ++ p31_e26Keys158 ++ p31_e26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p31_e26Test0, p31_e26Test2, p31_e26Test4, p31_e26Test6, p31_e26Test8, p31_e26Test10, p31_e26Test12, p31_e26Test14, p31_e26Test16, p31_e26Test18, p31_e26Test20, p31_e26Test22, p31_e26Test24, p31_e26Test26, p31_e26Test28, p31_e26Test30, p31_e26Test32, p31_e26Test34, p31_e26Test36, p31_e26Test38, p31_e26Test40, p31_e26Test42, p31_e26Test44, p31_e26Test46, p31_e26Test48, p31_e26Test50, p31_e26Test52, p31_e26Test54, p31_e26Test56, p31_e26Test58, p31_e26Test60, p31_e26Test62, p31_e26Test64, p31_e26Test66, p31_e26Test68, p31_e26Test70, p31_e26Test72, p31_e26Test74, p31_e26Test76, p31_e26Test78, p31_e26Test80, p31_e26Test82, p31_e26Test84, p31_e26Test86, p31_e26Test88, p31_e26Test90, p31_e26Test92, p31_e26Test94, p31_e26Test96, p31_e26Test98, p31_e26Test100, p31_e26Test102, p31_e26Test104, p31_e26Test106, p31_e26Test108, p31_e26Test110, p31_e26Test112, p31_e26Test114, p31_e26Test116, p31_e26Test118, p31_e26Test120, p31_e26Test122, p31_e26Test124, p31_e26Test126, p31_e26Test128, p31_e26Test130, p31_e26Test132, p31_e26Test134, p31_e26Test136, p31_e26Test138, p31_e26Test140, p31_e26Test142, p31_e26Test144, p31_e26Test146, p31_e26Test148, p31_e26Test150, p31_e26Test152, p31_e26Test154, p31_e26Test156, p31_e26Test158, p31_e26Test160]

end Erdos151.Order67.Master
