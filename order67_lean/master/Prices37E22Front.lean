import order67_lean.master.SevenFront37

/-! Integer prices for H = 37 at 22 ≤ E ≤ 28. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e22FrontRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨0,0,0,0,10003267837,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,10003267837,0,16529049016,517819887315,0,[(10,188345312429)],[]⟩
 else (if j < 57 then ⟨0,0,-20006535674,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨0,0,0,0,10003267837,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-20006535674,0,10003267837,0,10003267837,777948792716,0,[(9,194871093608)],[]⟩
 else ⟨0,-10946361126705,0,0,10003267837,0,100046582387,0,0,[(8,104827779058)],[]⟩)
 else (if j < 62 then ⟨0,-10926354591032,0,0,10003267837,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10946361126705,0,0,10003267837,0,11916965021,370983330840,0,[(9,192957396424)],[]⟩
 else ⟨-20006535674,0,-40013071348,0,10003267837,0,195018051773,0,0,[(6,9856309672)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-20006535674,0,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨-20006535674,0,-40013071348,0,10003267837,0,168468645108,0,0,[(8,73268607818)],[]⟩)
 else (if j < 117 then ⟨0,-12259661781669,-20006535674,0,10003267837,0,140748640696,0,0,[(7,64125720750)],[]⟩
 else (if j < 118 then ⟨0,-12259661781669,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,71817037329,88567543173,0,[(8,133057324116)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10926354591032,0,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨0,-10926354591032,0,0,10003267837,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10926354591032,0,0,10003267837,0,10003267837,193335511891,0,[(8,194871093608)],[]⟩
 else (if j < 169 then ⟨-40013071348,0,-390623936207,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨-40013071348,0,0,0,10003267837,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-40013071348,0,-60019607022,0,10003267837,0,277664052397,0,0,[(9,21822963925)],[]⟩
 else ⟨-20006535674,-13592968972307,-40013071348,0,10003267837,0,193046789839,0,0,[(5,11827571606)],[]⟩)
 else (if j < 174 then ⟨-20006535674,-13592968972307,0,0,10003267837,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-20006535674,-13592968972307,-40013071348,0,10003267837,0,142667102378,0,0,[(7,83735551792)],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,204874361445,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-12259661781669,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,51094597626,100567296979,0,[(7,153779763820)],[]⟩)
 else (if j < 181 then ⟨0,-10926354591032,0,0,10003267837,0,85290554196,0,0,[(7,119583807249)],[]⟩
 else (if j < 182 then ⟨0,-10926354591032,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-10926354591032,0,0,10003267837,0,10003267837,0,0,[(7,194871093608)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-60019607022,0,-800372659098,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨-60019607022,0,0,0,10003267837,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-60019607022,0,-80026142696,0,10003267837,0,470447069040,193335511891,0,[],[]⟩
 else (if j < 229 then ⟨-40013071348,-14259622567626,-390623936207,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨-40013071348,-14259622567626,0,0,10003267837,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-40013071348,-14259622567626,-60019607022,0,10003267837,0,281512329292,0,0,[(9,21822963925)],[]⟩
 else ⟨-20006535674,-13592968972307,-40013071348,0,10003267837,0,185161742102,0,0,[(3,19712619344)],[]⟩)
 else (if j < 234 then ⟨-20006535674,-13592968972307,0,0,10003267837,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-20006535674,-13592968972307,-40013071348,0,10003267837,0,118485739713,0,0,[(6,52480055657),(8,33908566075)],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,130061020571,0,0,[(6,74813340874)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-12259661781669,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,33160589269,54391583299,0,[(6,171713772176)],[]⟩)
 else (if j < 241 then ⟨0,-10926354591032,0,0,10003267837,0,209225880698,0,0,[(6,139258511505)],[]⟩
 else (if j < 242 then ⟨0,-10926354591032,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-10926354591032,0,0,10003267837,0,10003267837,0,0,[(6,227093678923)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-80026142696,0,-1210121381988,0,10003267837,0,204874361445,0,0,[],[]⟩
 else ⟨-80026142696,0,0,0,10003267837,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-60019607022,-15259602960604,-800372659098,0,10003267837,0,204874361445,0,0,[],[]⟩
 else (if j < 288 then ⟨-60019607022,-15259602960604,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨-40013071348,-14259622567626,-390623936207,0,10003267837,0,204874361445,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-40013071348,-14259622567626,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨-20006535674,-13592968972307,-40013071348,0,10003267837,0,175305432430,0,0,[(2,29568929015)],[]⟩)
 else (if j < 294 then ⟨-20006535674,-13592968972307,0,0,10003267837,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-20006535674,-13592968972307,-40013071348,0,10003267837,0,75834967252,704245079392,0,[(10,129039394193)],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,10003267837,0,0,[(2,165302164593),(4,29568929015)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-12259661781669,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-12259661781669,-20006535674,0,10003267837,0,10003267837,972819886324,0,[(10,194871093608)],[]⟩)
 else (if j < 301 then ⟨0,-11030351976762,0,0,10003267837,0,77644595377,0,0,[(5,166803097463)],[]⟩
 else (if j < 302 then ⟨0,-11030351976762,0,0,10003267837,0,0,0,0,[],[]⟩
 else ⟨0,-11030351976762,0,0,10003267837,0,10003267837,587684444258,0,[(10,194871093608)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5061731614822,0,-3209600838802,103573460446,0,0,204874361445,0,0,[],[]⟩
 else ⟨-1406221879146,0,0,10003267837,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4921685865105,-11922807943305,-2432114622679,103573460446,81931105471,10003267837,204874361445,0,0,[],[]⟩
 else (if j < 344 then ⟨10534336291145,-65777977781502,0,51998692865,0,0,0,0,0,[],[]⟩
 else ⟨5025462816236,-10723531464297,-1896710276602,93102158514,102873709336,10003267837,204874361445,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨10554342826819,-29638357516723,0,51998692865,0,0,0,0,0,[],[]⟩
 else ⟨5116657300672,-9643380912611,-1696058672176,84203664919,120670696526,10003267837,131468563745,0,0,[(4,78969760402)],[]⟩)
 else (if j < 352 then ⟨10646263091597,-17771871892413,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5810293155697,-7342612180373,-838622232463,0,204874361445,10003267837,36053465909,0,0,[(4,219658825953)],[]⟩
 else ⟨10666269627271,-11122130232380,0,10003267837,0,10003267837,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5830299691371,-6269163775130,-818615696789,0,204874361445,10003267837,11342919786,0,0,[(4,255622744770)],[]⟩
 else ⟨10686276162945,-7448454181854,0,10003267837,0,10003267837,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5460045749717,-798609161116,0,204874361445,10003267837,10003267837,0,0,[(4,291586663587)],[]⟩
 else (if j < 392 then ⟨0,-4992667969612,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else ⟨5041725079148,0,-3619349561693,103573460446,0,0,1119985797564,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨1456148242490,0,0,10003267837,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5061731614822,-13070606521991,-3209600838802,103573460446,0,0,539938756979,0,0,[],[]⟩
 else ⟨10514329755471,-59109796086975,0,51998692865,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5087880477363,-12104214308753,-2462914203725,102805669588,81931105471,0,456070256175,0,0,[],[]⟩
 else (if j < 404 then ⟨10534336291145,-26594273205134,0,51998692865,0,0,0,0,0,[],[]⟩
 else ⟨5770280084349,-9015222034650,-878635303811,0,204874361445,10003267837,399193164508,0,0,[(2,49575464689)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10554342826819,-15755761220737,0,51998692865,0,0,0,0,0,[],[]⟩
 else ⟨5771859639421,-8169175650424,-877055748739,2303372575,202570988870,10003267837,170355094474,0,0,[(3,159893208765)],[]⟩)
 else (if j < 412 then ⟨10646263091597,-10219573526331,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5810293155697,-7342612180373,-838622232463,0,204874361445,10003267837,12666120631,0,0,[(3,223829460973)],[]⟩
 else ⟨10666269627271,-6534239871521,0,10003267837,0,10003267837,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5824157364504,-6160543544625,-821686860223,767790858,188993460057,10003267837,41554273520,0,0,[(3,301495713217)],[]⟩
 else ⟨10686276162945,-4330824889559,0,10003267837,0,10003267837,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5720039214043,-798609161116,0,204874361445,10003267837,10003267837,0,0,[(3,319733244485)],[]⟩
 else (if j < 452 then ⟨0,-2751240892251,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else ⟨4231317871158,-16649626724647,-5240163977673,204874361445,0,0,1409639482707,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-16191957147272,-85759451779936,0,3387783738749,0,0,0,0,0,[],[]⟩
 else ⟨5061731614822,-13270439868041,-2881876416917,103573460446,81931105471,0,853537929844,0,0,[],[]⟩)
 else (if j < 460 then ⟨10514329755471,-23530182357870,0,51998692865,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5902968594122,-10040905936691,-1240282028588,919654993,203954706452,0,670240490870,0,0,[],[]⟩
 else ⟨10534336291145,-13906371679677,0,51998692865,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5770280084349,-9030790260084,-878635303811,0,204874361445,10003267837,422789755449,0,0,[(2,49575464689)],[]⟩
 else ⟨10806315376988,-8653511109947,0,10003267837,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5790286620023,-8127714944070,-858628768137,0,204874361445,10003267837,161481399305,0,0,[(2,160242893378)],[]⟩
 else (if j < 472 then ⟨10646263091597,-5912194506682,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else ⟨5810293155697,-7342612180373,-838622232463,0,204874361445,10003267837,10003267837,0,0,[(2,232170731013)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10666269627271,-3942312964282,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else ⟨5830299691371,-6409787936934,-818615696789,0,204874361445,10003267837,118949417794,0,0,[(2,304098568647)],[]⟩)
 else (if j < 480 then ⟨10686276162945,-2503946823635,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5980032678369,-798609161116,0,204874361445,10003267837,12003921404,0,0,[(2,376026406282)],[]⟩
 else ⟨0,-1420170584231,0,10003267837,0,10003267837,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-11932475396015,-2376468036337,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨-7134995661918,-58308243813751,0,2235657017406,0,10003267837,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10984510163379,-1966719313447,0,0,0,204874361445,0,0,[],[]⟩
 else (if j < 520 then ⟨10274251327384,-12743690197886,0,62001960702,0,10003267837,0,0,0,[],[]⟩
 else ⟨0,-10036544930743,-1556970590556,0,0,0,204874361445,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10294257863058,-8437478104096,0,62001960702,0,10003267837,0,0,0,[],[]⟩
 else ⟨0,-9088579698108,-1147221867666,0,0,0,204874361445,0,0,[],[]⟩)
 else (if j < 528 then ⟨10626256555923,-5167365487732,0,10003267837,0,10003267837,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8155458023988,-858628768137,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨7506960622286,-1787574908040,0,0,0,10003267837,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7271074331396,-838622232463,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨10686276162945,-1968039311400,0,0,0,10003267837,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6569748722890,-818615696789,0,0,0,204874361445,0,0,[],[]⟩
 else (if j < 540 then ⟨5789797162847,-409191636013,0,0,0,10003267837,0,0,0,[],[]⟩
 else ⟨0,-6160000000000,-798609161116,0,0,0,204874361445,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-284860999623,0,0,0,10003267837,0,0,0,[],[]⟩
 else ⟨-18701398508875,-93289216806143,0,3681457373275,0,10003267837,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11184343509429,-1966719313447,0,0,0,204874361445,0,0,[],[]⟩
 else (if j < 580 then ⟨7124713615812,-15321160557170,0,475700710323,0,0,0,0,0,[],[]⟩
 else ⟨0,-10236378276793,-1556970590556,0,0,0,204874361445,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9834489906635,-6394293456142,0,139479490929,0,0,0,0,0,[],[]⟩
 else ⟨0,-9288413044158,-1147221867666,0,0,0,204874361445,0,0,[],[]⟩)
 else (if j < 588 then ⟨10410193155347,-2636091658285,0,8851395235,0,10003267837,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8340447811522,-858628768137,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨10666269627271,-1787574908040,0,0,133155986635,10003267837,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7392593577927,-838622232463,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨10686276162945,-1139510517128,0,0,242950746435,10003267837,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6829742187216,-818615696789,0,0,0,204874361445,0,0,[],[]⟩
 else (if j < 600 then ⟨10706282698619,-709755258564,0,0,325836168950,10003267837,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-798609161116,0,0,0,204874361445,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-280000000000,0,0,334592550170,10003267837,0,0,0,[],[]⟩
 else ⟨10510576893460,-8801171204346,0,209772614457,0,0,0,0,0,[],[⟨1,2,122,209739751787⟩]⟩)
 else (if j < 641 then ⟨0,-10456218158517,-1556970590556,0,0,0,204874361445,0,0,[],[]⟩
 else (if j < 644 then ⟨11712465525824,-3093372918908,0,13923204650,0,0,0,0,0,[],[⟨1,2,122,208501075605⟩]⟩
 else ⟨0,-9488246390208,-1147221867666,0,0,0,204874361445,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11904979591703,-1892405337682,0,0,0,0,0,0,0,[],[⟨1,2,122,204291957060⟩]⟩
 else ⟨0,-8540281157572,-858628768137,0,0,0,204874361445,0,0,[],[]⟩)
 else (if j < 652 then ⟨11781958846668,-1048435451841,0,0,0,0,0,0,0,[],[⟨1,2,122,174739241974⟩]⟩
 else (if j < 653 then ⟨0,-7592315924937,-838622232463,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨11193130319103,-1114241094865,0,0,0,0,0,0,0,[],[⟨2,1,286,148407890849⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7089735651542,-818615696789,0,0,0,204874361445,0,0,[],[]⟩
 else ⟨9988453175695,-931000639411,0,0,0,10003267837,0,0,0,[],[⟨2,1,286,189074580681⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-798609161116,0,0,0,204874361445,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-674274597299,0,4704943242,0,10003267837,0,0,0,[],[⟨2,1,286,185538951864⟩]⟩
 else ⟨12179635638974,-3523738565064,0,0,0,0,0,0,0,[],[⟨1,2,156,333326797659⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12199642174648,-2666614381276,0,0,0,0,0,0,0,[],[⟨1,2,156,333326797659⟩]⟩
 else ⟨11760383581653,-1999960785957,0,0,0,0,0,0,0,[],[⟨1,2,156,103694233325⟩,⟨1,1,162,229632564334⟩]⟩)
 else (if j < 717 then ⟨11607015386125,-1807103864147,0,0,42217716464,0,0,0,0,[],[⟨1,1,162,350333665384⟩]⟩
 else (if j < 721 then ⟨9927025306513,-2711159513198,0,69992375047,445372044577,0,0,0,0,[],[⟨1,1,162,6165613430⟩]⟩
 else ⟨0,-2189847026042,0,60759623266,442191846296,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3968730543103,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨11302896813919,-3626602619856,0,0,0,0,0,0,0,[],[⟨1,2,186,448372680364⟩]⟩
 else ⟨11157395415606,-3647374665562,0,7784112717,0,0,0,0,0,[],[⟨1,2,186,499990196489⟩]⟩))
 else (if j < 777 then ⟨10845237849180,-3703640820327,0,33426997922,0,0,0,0,0,[],[⟨1,2,186,515867824047⟩]⟩
 else (if j < 781 then ⟨8249119114629,-4690875368862,0,140882225761,0,0,0,0,0,[],[⟨1,2,186,504944901217⟩]⟩
 else ⟨0,-3581948000833,0,99916673025,0,0,0,0,0,[],[⟨1,2,186,473982616318⟩]⟩))))))))

def p37_e22Front : Book := ⟨37,true,false,87400043143827,-139175243248565,19352205330485,527011004511,5684376650327,935870015949562,10003267837,10003267837,⟨88,22,3,0,0,0,0,0⟩,p37_e22FrontRates⟩
def p37_e22FrontRoot : AcrossRates := ⟨0,0,-220000000000,873047400394,-3450554179061,3450554179061,2,28⟩
def p37_e22FrontExterior : FrontRates := ⟨20000000000,3450554179061,0,13767156656472⟩

theorem p37_e22Front_upper : weightedUpper p37_e22Front = -6037514797440 := by decide +kernel

theorem p37_e22Front_private : PrivOK p37_e22Front := by
  have a : groups.all (fun p => (p37_e22Front.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e22FrontKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e22FrontTest0 : p37_e22FrontKeys0.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e22FrontTest2 : p37_e22FrontKeys2.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e22FrontTest4 : p37_e22FrontKeys4.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e22FrontTest6 : p37_e22FrontKeys6.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e22FrontTest8 : p37_e22FrontKeys8.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e22FrontTest10 : p37_e22FrontKeys10.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e22FrontTest12 : p37_e22FrontKeys12.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e22FrontTest14 : p37_e22FrontKeys14.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e22FrontTest16 : p37_e22FrontKeys16.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e22FrontTest18 : p37_e22FrontKeys18.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e22FrontTest20 : p37_e22FrontKeys20.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e22FrontTest22 : p37_e22FrontKeys22.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e22FrontTest24 : p37_e22FrontKeys24.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e22FrontTest26 : p37_e22FrontKeys26.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e22FrontTest28 : p37_e22FrontKeys28.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e22FrontTest30 : p37_e22FrontKeys30.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e22FrontTest32 : p37_e22FrontKeys32.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e22FrontTest34 : p37_e22FrontKeys34.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e22FrontTest36 : p37_e22FrontKeys36.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e22FrontTest38 : p37_e22FrontKeys38.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e22FrontTest40 : p37_e22FrontKeys40.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e22FrontTest42 : p37_e22FrontKeys42.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e22FrontTest44 : p37_e22FrontKeys44.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e22FrontTest46 : p37_e22FrontKeys46.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e22FrontTest48 : p37_e22FrontKeys48.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e22FrontTest50 : p37_e22FrontKeys50.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e22FrontTest52 : p37_e22FrontKeys52.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e22FrontTest54 : p37_e22FrontKeys54.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e22FrontTest56 : p37_e22FrontKeys56.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e22FrontTest58 : p37_e22FrontKeys58.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e22FrontTest60 : p37_e22FrontKeys60.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e22FrontTest62 : p37_e22FrontKeys62.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e22FrontTest64 : p37_e22FrontKeys64.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e22FrontTest66 : p37_e22FrontKeys66.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e22FrontTest68 : p37_e22FrontKeys68.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e22FrontTest70 : p37_e22FrontKeys70.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e22FrontTest72 : p37_e22FrontKeys72.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e22FrontTest74 : p37_e22FrontKeys74.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e22FrontTest76 : p37_e22FrontKeys76.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e22FrontTest78 : p37_e22FrontKeys78.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e22FrontTest80 : p37_e22FrontKeys80.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e22FrontTest82 : p37_e22FrontKeys82.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e22FrontTest84 : p37_e22FrontKeys84.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e22FrontTest86 : p37_e22FrontKeys86.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e22FrontTest88 : p37_e22FrontKeys88.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e22FrontTest90 : p37_e22FrontKeys90.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e22FrontTest92 : p37_e22FrontKeys92.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e22FrontTest94 : p37_e22FrontKeys94.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e22FrontTest96 : p37_e22FrontKeys96.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e22FrontTest98 : p37_e22FrontKeys98.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e22FrontTest100 : p37_e22FrontKeys100.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e22FrontTest102 : p37_e22FrontKeys102.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e22FrontTest104 : p37_e22FrontKeys104.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e22FrontTest106 : p37_e22FrontKeys106.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e22FrontTest108 : p37_e22FrontKeys108.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e22FrontTest110 : p37_e22FrontKeys110.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e22FrontTest112 : p37_e22FrontKeys112.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e22FrontTest114 : p37_e22FrontKeys114.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e22FrontTest116 : p37_e22FrontKeys116.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e22FrontTest118 : p37_e22FrontKeys118.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e22FrontTest120 : p37_e22FrontKeys120.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e22FrontTest122 : p37_e22FrontKeys122.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e22FrontTest124 : p37_e22FrontKeys124.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e22FrontTest126 : p37_e22FrontKeys126.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e22FrontTest128 : p37_e22FrontKeys128.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e22FrontTest130 : p37_e22FrontKeys130.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e22FrontTest132 : p37_e22FrontKeys132.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e22FrontTest134 : p37_e22FrontKeys134.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e22FrontTest136 : p37_e22FrontKeys136.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e22FrontTest138 : p37_e22FrontKeys138.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e22FrontTest140 : p37_e22FrontKeys140.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e22FrontTest142 : p37_e22FrontKeys142.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e22FrontTest144 : p37_e22FrontKeys144.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e22FrontTest146 : p37_e22FrontKeys146.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e22FrontTest148 : p37_e22FrontKeys148.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e22FrontTest150 : p37_e22FrontKeys150.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e22FrontTest152 : p37_e22FrontKeys152.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e22FrontTest154 : p37_e22FrontKeys154.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e22FrontTest156 : p37_e22FrontKeys156.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e22FrontTest158 : p37_e22FrontKeys158.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel
private def p37_e22FrontKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e22FrontTest160 : p37_e22FrontKeys160.all (sevenFront37Test p37_e22Front p37_e22FrontRoot p37_e22FrontExterior) = true := by decide +kernel

theorem p37_e22Front_checked : SevenFront37Checked p37_e22Front p37_e22FrontRoot p37_e22FrontExterior := by
  apply sevenFront37_of_test
  rw [show groups = p37_e22FrontKeys0 ++ p37_e22FrontKeys2 ++ p37_e22FrontKeys4 ++ p37_e22FrontKeys6 ++ p37_e22FrontKeys8 ++ p37_e22FrontKeys10 ++ p37_e22FrontKeys12 ++ p37_e22FrontKeys14 ++ p37_e22FrontKeys16 ++ p37_e22FrontKeys18 ++ p37_e22FrontKeys20 ++ p37_e22FrontKeys22 ++ p37_e22FrontKeys24 ++ p37_e22FrontKeys26 ++ p37_e22FrontKeys28 ++ p37_e22FrontKeys30 ++ p37_e22FrontKeys32 ++ p37_e22FrontKeys34 ++ p37_e22FrontKeys36 ++ p37_e22FrontKeys38 ++ p37_e22FrontKeys40 ++ p37_e22FrontKeys42 ++ p37_e22FrontKeys44 ++ p37_e22FrontKeys46 ++ p37_e22FrontKeys48 ++ p37_e22FrontKeys50 ++ p37_e22FrontKeys52 ++ p37_e22FrontKeys54 ++ p37_e22FrontKeys56 ++ p37_e22FrontKeys58 ++ p37_e22FrontKeys60 ++ p37_e22FrontKeys62 ++ p37_e22FrontKeys64 ++ p37_e22FrontKeys66 ++ p37_e22FrontKeys68 ++ p37_e22FrontKeys70 ++ p37_e22FrontKeys72 ++ p37_e22FrontKeys74 ++ p37_e22FrontKeys76 ++ p37_e22FrontKeys78 ++ p37_e22FrontKeys80 ++ p37_e22FrontKeys82 ++ p37_e22FrontKeys84 ++ p37_e22FrontKeys86 ++ p37_e22FrontKeys88 ++ p37_e22FrontKeys90 ++ p37_e22FrontKeys92 ++ p37_e22FrontKeys94 ++ p37_e22FrontKeys96 ++ p37_e22FrontKeys98 ++ p37_e22FrontKeys100 ++ p37_e22FrontKeys102 ++ p37_e22FrontKeys104 ++ p37_e22FrontKeys106 ++ p37_e22FrontKeys108 ++ p37_e22FrontKeys110 ++ p37_e22FrontKeys112 ++ p37_e22FrontKeys114 ++ p37_e22FrontKeys116 ++ p37_e22FrontKeys118 ++ p37_e22FrontKeys120 ++ p37_e22FrontKeys122 ++ p37_e22FrontKeys124 ++ p37_e22FrontKeys126 ++ p37_e22FrontKeys128 ++ p37_e22FrontKeys130 ++ p37_e22FrontKeys132 ++ p37_e22FrontKeys134 ++ p37_e22FrontKeys136 ++ p37_e22FrontKeys138 ++ p37_e22FrontKeys140 ++ p37_e22FrontKeys142 ++ p37_e22FrontKeys144 ++ p37_e22FrontKeys146 ++ p37_e22FrontKeys148 ++ p37_e22FrontKeys150 ++ p37_e22FrontKeys152 ++ p37_e22FrontKeys154 ++ p37_e22FrontKeys156 ++ p37_e22FrontKeys158 ++ p37_e22FrontKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e22FrontTest0, p37_e22FrontTest2, p37_e22FrontTest4, p37_e22FrontTest6, p37_e22FrontTest8, p37_e22FrontTest10, p37_e22FrontTest12, p37_e22FrontTest14, p37_e22FrontTest16, p37_e22FrontTest18, p37_e22FrontTest20, p37_e22FrontTest22, p37_e22FrontTest24, p37_e22FrontTest26, p37_e22FrontTest28, p37_e22FrontTest30, p37_e22FrontTest32, p37_e22FrontTest34, p37_e22FrontTest36, p37_e22FrontTest38, p37_e22FrontTest40, p37_e22FrontTest42, p37_e22FrontTest44, p37_e22FrontTest46, p37_e22FrontTest48, p37_e22FrontTest50, p37_e22FrontTest52, p37_e22FrontTest54, p37_e22FrontTest56, p37_e22FrontTest58, p37_e22FrontTest60, p37_e22FrontTest62, p37_e22FrontTest64, p37_e22FrontTest66, p37_e22FrontTest68, p37_e22FrontTest70, p37_e22FrontTest72, p37_e22FrontTest74, p37_e22FrontTest76, p37_e22FrontTest78, p37_e22FrontTest80, p37_e22FrontTest82, p37_e22FrontTest84, p37_e22FrontTest86, p37_e22FrontTest88, p37_e22FrontTest90, p37_e22FrontTest92, p37_e22FrontTest94, p37_e22FrontTest96, p37_e22FrontTest98, p37_e22FrontTest100, p37_e22FrontTest102, p37_e22FrontTest104, p37_e22FrontTest106, p37_e22FrontTest108, p37_e22FrontTest110, p37_e22FrontTest112, p37_e22FrontTest114, p37_e22FrontTest116, p37_e22FrontTest118, p37_e22FrontTest120, p37_e22FrontTest122, p37_e22FrontTest124, p37_e22FrontTest126, p37_e22FrontTest128, p37_e22FrontTest130, p37_e22FrontTest132, p37_e22FrontTest134, p37_e22FrontTest136, p37_e22FrontTest138, p37_e22FrontTest140, p37_e22FrontTest142, p37_e22FrontTest144, p37_e22FrontTest146, p37_e22FrontTest148, p37_e22FrontTest150, p37_e22FrontTest152, p37_e22FrontTest154, p37_e22FrontTest156, p37_e22FrontTest158, p37_e22FrontTest160]

end Erdos151.Order67.Master
