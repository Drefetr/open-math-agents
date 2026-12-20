import order67_lean.master.ThinCheck

/-! Integer prices for the high-debt cut at 34 highs and active order at least 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p34_thinRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,5408474576,0,26815967886,0,0,[],[]⟩
 else ⟨0,0,0,0,94358898305,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,5408474576,0,5923826698,56129332809,0,[(10,20892141188)],[]⟩
 else (if j < 57 then ⟨0,0,-10816949153,0,5408474576,0,17999106155,0,0,[(10,8816861731)],[]⟩
 else ⟨-11059857627119,0,0,0,5408474576,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-10816949153,0,5408474576,0,5408474576,82690347337,0,[(9,21407493310)],[]⟩
 else ⟨0,-1294341973578,0,0,5408474576,0,26815967886,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-11141491525424,0,0,5408474576,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1294341973578,0,0,5408474576,0,5485968048,39177919476,0,[(9,21329999838)],[]⟩
 else ⟨-10816949153,0,-21633898305,0,5408474576,0,15477560214,0,0,[(4,11338407672)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-5011228813559,0,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨-10816949153,0,-21633898305,0,5408474576,0,20331562071,0,0,[(8,8395263229)],[]⟩)
 else (if j < 117 then ⟨0,-1405277966102,-10816949153,0,5408474576,0,17999106155,0,0,[(10,8816861731)],[]⟩
 else (if j < 118 then ⟨0,-10164091525424,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,11157198250,15293064639,0,[(8,15658769636)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-1285889724311,0,0,5408474576,0,26815967886,0,0,[],[]⟩
 else ⟨0,-5152862711864,0,0,5408474576,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1285889724311,0,0,5408474576,0,5408474576,18467867409,0,[(8,21407493310)],[]⟩
 else (if j < 169 then ⟨-21633898305,0,-32450847458,0,5408474576,0,26498637377,0,0,[(8,317330508)],[]⟩
 else ⟨-2995019209040,0,0,0,5408474576,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-21633898305,0,-32450847458,0,5408474576,0,29745762712,0,0,[(8,3043389901)],[]⟩
 else ⟨-10816949153,-1532372881356,-21633898305,0,5408474576,0,11698090990,0,0,[(3,15117876896)],[]⟩)
 else (if j < 174 then ⟨-3827159322034,-1532372881356,0,0,5408474576,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-10816949153,-1532372881356,-21633898305,0,5408474576,0,17757401130,0,0,[(7,5306428217),(8,3752138538)],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,26815967886,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-4694162711864,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,9200629121,13330278903,0,[(7,17615338764)],[]⟩)
 else (if j < 181 then ⟨0,-1278183050847,0,0,5408474576,0,41239774011,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-3196653107345,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1278183050847,0,0,5408474576,0,5408474576,0,0,[(7,21407493310)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-32450847458,0,-83544139161,0,5408474576,0,26815967886,0,0,[],[]⟩
 else ⟨-1986914406780,0,0,0,5408474576,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-32450847458,0,-43267796610,0,5408474576,0,46511092382,18467867409,0,[],[]⟩
 else (if j < 229 then ⟨-21633898305,-1613206779661,-32450847458,0,5408474576,0,26498637377,0,0,[(8,317330508)],[]⟩
 else ⟨-21633898305,-8144389830508,0,0,5408474576,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-21633898305,-1613206779661,-32450847458,0,5408474576,0,29673574730,0,0,[(8,3043389901)],[]⟩
 else ⟨-10816949153,-1532372881356,-21633898305,0,5408474576,0,5408474576,0,0,[(2,20984385965),(8,423107345)],[]⟩)
 else (if j < 234 then ⟨-10816949153,-4224645762712,0,0,5408474576,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-10816949153,-1532372881356,-21633898305,0,5408474576,0,15595232655,162305556,0,[(6,11220735231)],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,9182244425,0,0,[(5,17633723461)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-2910853107345,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,7762263971,4345131041,0,[(6,19053703915)],[]⟩)
 else (if j < 241 then ⟨0,-1278183050847,0,0,5408474576,0,28242114959,0,0,[(6,20688325003)],[]⟩
 else (if j < 242 then ⟨0,-2248548305085,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1278183050847,0,0,5408474576,0,5408474576,0,0,[(6,24323070860)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-43267796610,0,-137176074933,0,5408474576,0,26815967886,0,0,[],[]⟩
 else ⟨-1382051525424,0,0,0,5408474576,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-32450847458,-1722359564165,-83544139161,0,5408474576,0,26815967886,0,0,[],[]⟩
 else (if j < 288 then ⟨-32450847458,-7102088135593,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨-21633898305,-1616665698144,-32450847458,0,5408474576,0,26181306869,0,0,[(4,634661017)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1440064675814,-1616665698144,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨-10816949153,-1532372881356,-21633898305,0,5408474576,0,11698090990,0,0,[(3,15117876896)],[]⟩)
 else (if j < 294 then ⟨-10816949153,-2617841807910,0,0,5408474576,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-10816949153,-1532372881356,-21633898305,0,5408474576,0,11476906780,86228505232,0,[(10,15339061106)],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,7513675290,0,0,[(4,8342845674),(5,10959446922)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-2049198305085,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1405277966102,-10816949153,0,5408474576,0,5408474576,104097840647,0,[(10,21407493310)],[]⟩)
 else (if j < 301 then ⟨0,-1278183050847,0,0,5408474576,0,5408474576,0,0,[(5,23025918956)],[]⟩
 else (if j < 302 then ⟨0,-1703685423729,0,0,5408474576,0,0,0,0,[],[]⟩
 else ⟨0,-1278183050847,0,0,5408474576,0,6607415254,65147456393,0,[(10,20208552632)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨478788261506,0,-345662006057,14846806295,7799568920,5408474576,26815967886,0,0,[],[]⟩
 else ⟨85621027144,0,0,1555137845,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨489605210658,-1378098203379,-296048505186,14846806295,6794960195,5408474576,26815967886,0,0,[],[]⟩
 else (if j < 344 then ⟨1105111864407,-6206942372881,0,5408474576,0,5408474576,0,0,0,[],[]⟩
 else ⟨495510231450,-1299238046476,-291371466484,15460797340,9669225636,5408474576,23181909132,0,0,[(10,3634058754)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨1208408895119,-2770152703793,0,1555137845,0,1555137845,0,0,0,[],[]⟩
 else ⟨594012138376,-978427397177,-170948320115,4500177618,18888963313,5408474576,29532567309,0,0,[(4,25200540094)],[]⟩)
 else (if j < 352 then ⟨1142159109639,-1667256038401,0,1555137845,0,5408474576,0,0,0,[],[]⟩
 else (if j < 353 then ⟨630907205301,-835513067414,-135945255512,1240412897,23094729196,5408474576,5408474576,0,0,[(4,33239411740)],[]⟩
 else ⟨1152976058791,-1065719200544,0,1555137845,0,5408474576,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨635991345596,-760389317928,-128969112895,1957014004,21432126927,5408474576,14977990692,0,0,[(4,36272118834)],[]⟩
 else ⟨1163793007944,-700470318168,0,1555137845,0,5408474576,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-666296025374,-115228957422,1469812950,18444228509,5408474576,5408474576,0,0,[(3,1543100067),(4,42657749450)],[]⟩
 else (if j < 392 then ⟨0,-453365413534,0,1555137845,0,5408474576,0,0,0,[],[]⟩
 else ⟨458753612846,0,-643632701271,26815967886,0,0,121620654062,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨359114693513,0,0,1555137845,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨559965941525,-1510594211697,-378011730764,15516545445,7799568920,0,26815967886,0,0,[],[]⟩
 else ⟨1094294915254,-5377922033898,0,5408474576,0,5408474576,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨546784575676,-1277117354089,-248310718286,10073027605,9581886440,4221653608,41104426731,0,0,[(3,4336117528)],[]⟩
 else (if j < 404 then ⟨1105111864407,-2469672881356,0,5408474576,0,5408474576,0,0,0,[],[]⟩
 else ⟨581657079246,-1088084888142,-190157033154,4692441365,22123526520,5408474576,40039957181,0,0,[(3,19200882087)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨1208408895119,-1413409571952,0,1555137845,0,1555137845,0,0,0,[],[]⟩
 else ⟨625005002903,-907686940515,-144304831287,626069552,24937759229,5408474576,25526578558,0,0,[(3,33183340423)],[]⟩)
 else (if j < 412 then ⟨1142159109639,-940422855868,0,1555137845,0,5408474576,0,0,0,[],[]⟩
 else (if j < 413 then ⟨635472595273,-825919470654,-133662560526,669739150,24806750435,5408474576,15573268864,0,0,[(3,36082067260)],[]⟩
 else ⟨1152976058791,-616560022089,0,1555137845,0,5408474576,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨648968501027,-745769573482,-121506133073,334869575,25811359161,5408474576,10637927078,0,0,[(3,35890159089)],[]⟩
 else ⟨1163793007944,-397045816519,0,1555137845,0,5408474576,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-665619676309,-109349705620,0,26815967886,5408474576,19237038359,0,0,[(3,35698250918)],[]⟩
 else (if j < 452 then ⟨0,-237159398496,0,1555137845,0,5408474576,0,0,0,[],[]⟩
 else ⟨562543775375,-1596309602256,-405523839680,13842197570,8134438496,0,108030516359,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-1100217423419,-7408324321646,0,289187347419,0,0,0,0,0,[],[]⟩
 else ⟨684098305085,-1181927106299,-195757977625,0,24469747203,0,78905141231,0,0,[],[]⟩)
 else (if j < 460 then ⟨1211657202328,-2018031833822,0,1555137845,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨595514584609,-1139380950468,-182204216844,2346220683,24469747203,5039431510,46341840470,0,0,[(2,9001964372)],[]⟩
 else ⟨1222474151480,-1172830403693,0,1555137845,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨619196610169,-999099898050,-152617502230,0,26815967886,5408474576,20361200459,0,0,[(2,28801323131)],[]⟩
 else ⟨1233291100633,-744821214052,0,1555137845,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨630013559322,-896961641392,-141800553078,0,26815967886,5408474576,10144014273,0,0,[(2,31527287050)],[]⟩
 else (if j < 472 then ⟨1142159109639,-552322946349,0,1555137845,0,5408474576,0,0,0,[],[]⟩
 else ⟨640830508475,-816127743087,-130983603925,0,26815967886,5408474576,5408474576,0,0,[(2,33918381394)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨1152976058791,-367120569786,0,1555137845,0,5408474576,0,0,0,[],[]⟩
 else ⟨651647457627,-748533630687,-120166654773,0,26815967886,5408474576,5408474576,0,0,[(2,36309475738)],[]⟩)
 else (if j < 480 then ⟨1201116316214,-176961362243,0,0,1555137845,3853336732,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-684084745763,-109349705620,0,26815967886,5408474576,14247725245,0,0,[(2,38700570082)],[]⟩
 else ⟨0,-93065664160,0,0,1555137845,5408474576,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-1258217612309,-249296360473,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨-193927571404,-4699844394319,0,175901115917,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-1160380991209,-212407903455,0,0,0,26815967886,0,0,[],[]⟩
 else (if j < 520 then ⟨1224098305085,-990223728814,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-1062544370109,-175519446437,0,0,0,26815967886,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨1234915254237,-625164406780,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-964707749009,-152617502230,0,0,0,26815967886,0,0,[],[]⟩)
 else (if j < 528 then ⟨1245732203390,-401802033898,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-871272439208,-141800553078,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨1171281084066,-281176594027,0,0,0,4226124634,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-778904479313,-130983603925,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨944136446810,-109286442430,0,0,0,5408474576,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-713631935772,-120166654773,0,0,0,26815967886,0,0,[],[]⟩
 else (if j < 540 then ⟨836343253810,-34338669438,0,0,0,5408474576,0,0,0,[],[]⟩
 else ⟨0,-660000000000,-109349705620,0,0,0,26815967886,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,5408474576,0,0,0,[],[]⟩
 else ⟨-495576471727,-5618380934556,0,213607228457,1600105277,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-1173970830478,-215347529356,0,0,0,26815967886,0,0,[],[]⟩
 else (if j < 580 then ⟨1080423159273,-824996267913,0,17959393226,0,0,0,0,0,[],[]⟩
 else ⟨0,-1076134209378,-178459072337,0,0,0,26815967886,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨1234915254237,-337521657035,0,0,13545888171,0,0,0,0,[],[]⟩
 else ⟨0,-978297588278,-152617502230,0,0,0,26815967886,0,0,[],[]⟩)
 else (if j < 588 then ⟨1132087736290,-259413680302,0,0,18141670617,5408474576,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-880460967177,-141800553078,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨1142904685442,-205195359585,0,0,26020325815,5408474576,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-797263871543,-130983603925,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨1190299367062,-109518134319,0,0,22802134574,3853336732,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-732814986619,-120166654773,0,0,0,26815967886,0,0,[],[]⟩
 else (if j < 600 then ⟨1164538583748,-84479834355,0,89517638,29360452567,5408474576,0,0,0,[],[]⟩
 else ⟨0,-690000000000,-109349705620,0,0,0,26815967886,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-42462638666,0,115845944,32065411920,5408474576,0,0,0,[],[]⟩
 else ⟨1305789071695,-690136464958,0,10943819630,0,0,0,0,0,[],[⟨1,2,122,28206887275⟩]⟩)
 else (if j < 641 then ⟨0,-1089724048646,-181398698238,0,0,0,26815967886,0,0,[],[]⟩
 else (if j < 644 then ⟨1371638180196,-345234968778,0,0,0,0,0,0,0,[],[⟨1,2,122,19161870779⟩,⟨1,1,136,13888263030⟩]⟩
 else ⟨0,-991887427546,-152617502230,0,0,0,26815967886,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1294688135593,-261098305085,0,0,0,0,0,0,0,[],[⟨2,1,286,16318644068⟩]⟩
 else ⟨0,-894050806446,-141800553078,0,0,0,26815967886,0,0,[],[]⟩)
 else (if j < 652 then ⟨1213897829319,-195823728814,0,0,0,4226124634,0,0,0,[],[⟨2,1,286,14205581751⟩]⟩
 else (if j < 653 then ⟨0,-816446922391,-130983603925,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨1222179681407,-122682757742,0,0,0,2858371352,0,0,0,[],[⟨2,1,286,15417723971⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-751998037467,-120166654773,0,0,0,26815967886,0,0,[],[]⟩
 else ⟨1169229739773,-67589134531,0,0,0,2677943588,0,0,0,[],[⟨2,1,286,16154935984⟩]⟩)
 else (if j < 661 then ⟨0,-720000000000,-109349705620,0,0,0,26815967886,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-53018226628,0,0,0,3365581517,0,0,0,[],[⟨2,1,286,17844203425⟩]⟩
 else ⟨1327437288136,-404169491525,0,0,0,0,0,0,0,[],[⟨1,2,156,5844067797⟩,⟨1,1,162,34572881356⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨1338254237288,-323335593220,0,0,0,0,0,0,0,[],[⟨1,2,156,5844067797⟩,⟨1,1,162,34572881356⟩]⟩
 else ⟨1338208742194,-261363782337,0,0,0,0,0,0,0,[],[⟨1,1,162,40829794826⟩]⟩)
 else (if j < 717 then ⟨1237973773417,-243592863515,0,0,48609455843,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨1086569021587,-187731215212,0,421035668,49058245388,0,0,0,0,[],[]⟩
 else ⟨0,-137937824763,0,756649018,31482916595,0,0,0,0,[],[⟨1,1,162,14701063353⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-436624748311,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨1253297578692,-485683535109,0,1729459241,0,0,0,0,0,[],[⟨1,2,186,52846933010⟩]⟩
 else ⟨1227598336605,-479337635847,0,3486264020,0,0,0,0,0,[],[⟨1,2,186,55654652136⟩]⟩))
 else (if j < 777 then ⟨1178023146294,-510597774512,0,7183344461,0,0,0,0,0,[],[⟨1,2,186,59506589129⟩]⟩
 else (if j < 781 then ⟨1221439562497,-408782019324,0,5194814358,0,0,0,0,0,[],[⟨1,2,186,57420185851⟩]⟩
 else ⟨0,-315357449541,0,6794919634,0,0,0,0,0,[],[⟨1,2,186,48918310550⟩]⟩))))))))

def p34_thin : Book := ⟨34,true,false,10697318644068,-12832810169492,772450847458,21808475143,906905084179,48526711859876,5408474576,1555137845,⟨128,18,12,1,0,0,0,0⟩,p34_thinRates⟩
def p34_thinRoot : AcrossRates := ⟨0,0,0,160000000000,0,0,1,24⟩

theorem p34_thin_upper : weightedUpper p34_thin = -376010132874 := by decide +kernel

theorem p34_thin_private : PrivOK p34_thin := by
  have a : groups.all (fun p => (p34_thin.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_thinKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_thinTest0 : p34_thinKeys0.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_thinTest2 : p34_thinKeys2.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_thinTest4 : p34_thinKeys4.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_thinTest6 : p34_thinKeys6.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_thinTest8 : p34_thinKeys8.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_thinTest10 : p34_thinKeys10.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_thinTest12 : p34_thinKeys12.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_thinTest14 : p34_thinKeys14.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_thinTest16 : p34_thinKeys16.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_thinTest18 : p34_thinKeys18.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_thinTest20 : p34_thinKeys20.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_thinTest22 : p34_thinKeys22.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_thinTest24 : p34_thinKeys24.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_thinTest26 : p34_thinKeys26.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_thinTest28 : p34_thinKeys28.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_thinTest30 : p34_thinKeys30.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_thinTest32 : p34_thinKeys32.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_thinTest34 : p34_thinKeys34.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_thinTest36 : p34_thinKeys36.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_thinTest38 : p34_thinKeys38.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_thinTest40 : p34_thinKeys40.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_thinTest42 : p34_thinKeys42.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_thinTest44 : p34_thinKeys44.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_thinTest46 : p34_thinKeys46.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_thinTest48 : p34_thinKeys48.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_thinTest50 : p34_thinKeys50.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_thinTest52 : p34_thinKeys52.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_thinTest54 : p34_thinKeys54.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_thinTest56 : p34_thinKeys56.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_thinTest58 : p34_thinKeys58.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_thinTest60 : p34_thinKeys60.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_thinTest62 : p34_thinKeys62.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_thinTest64 : p34_thinKeys64.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_thinTest66 : p34_thinKeys66.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_thinTest68 : p34_thinKeys68.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_thinTest70 : p34_thinKeys70.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_thinTest72 : p34_thinKeys72.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_thinTest74 : p34_thinKeys74.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_thinTest76 : p34_thinKeys76.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_thinTest78 : p34_thinKeys78.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_thinTest80 : p34_thinKeys80.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_thinTest82 : p34_thinKeys82.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_thinTest84 : p34_thinKeys84.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_thinTest86 : p34_thinKeys86.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_thinTest88 : p34_thinKeys88.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_thinTest90 : p34_thinKeys90.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_thinTest92 : p34_thinKeys92.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_thinTest94 : p34_thinKeys94.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_thinTest96 : p34_thinKeys96.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_thinTest98 : p34_thinKeys98.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_thinTest100 : p34_thinKeys100.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_thinTest102 : p34_thinKeys102.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_thinTest104 : p34_thinKeys104.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_thinTest106 : p34_thinKeys106.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_thinTest108 : p34_thinKeys108.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_thinTest110 : p34_thinKeys110.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_thinTest112 : p34_thinKeys112.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_thinTest114 : p34_thinKeys114.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_thinTest116 : p34_thinKeys116.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_thinTest118 : p34_thinKeys118.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_thinTest120 : p34_thinKeys120.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_thinTest122 : p34_thinKeys122.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_thinTest124 : p34_thinKeys124.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_thinTest126 : p34_thinKeys126.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_thinTest128 : p34_thinKeys128.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_thinTest130 : p34_thinKeys130.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_thinTest132 : p34_thinKeys132.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_thinTest134 : p34_thinKeys134.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_thinTest136 : p34_thinKeys136.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_thinTest138 : p34_thinKeys138.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_thinTest140 : p34_thinKeys140.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_thinTest142 : p34_thinKeys142.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_thinTest144 : p34_thinKeys144.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_thinTest146 : p34_thinKeys146.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_thinTest148 : p34_thinKeys148.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_thinTest150 : p34_thinKeys150.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_thinTest152 : p34_thinKeys152.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_thinTest154 : p34_thinKeys154.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_thinTest156 : p34_thinKeys156.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_thinTest158 : p34_thinKeys158.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel
private def p34_thinKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_thinTest160 : p34_thinKeys160.all (thinTest p34_thin p34_thinRoot 15000000000) = true := by decide +kernel

theorem p34_thin_checked : ThinChecked p34_thin p34_thinRoot 15000000000 := by
  apply thin_of_test
  rw [show groups = p34_thinKeys0 ++ p34_thinKeys2 ++ p34_thinKeys4 ++ p34_thinKeys6 ++ p34_thinKeys8 ++ p34_thinKeys10 ++ p34_thinKeys12 ++ p34_thinKeys14 ++ p34_thinKeys16 ++ p34_thinKeys18 ++ p34_thinKeys20 ++ p34_thinKeys22 ++ p34_thinKeys24 ++ p34_thinKeys26 ++ p34_thinKeys28 ++ p34_thinKeys30 ++ p34_thinKeys32 ++ p34_thinKeys34 ++ p34_thinKeys36 ++ p34_thinKeys38 ++ p34_thinKeys40 ++ p34_thinKeys42 ++ p34_thinKeys44 ++ p34_thinKeys46 ++ p34_thinKeys48 ++ p34_thinKeys50 ++ p34_thinKeys52 ++ p34_thinKeys54 ++ p34_thinKeys56 ++ p34_thinKeys58 ++ p34_thinKeys60 ++ p34_thinKeys62 ++ p34_thinKeys64 ++ p34_thinKeys66 ++ p34_thinKeys68 ++ p34_thinKeys70 ++ p34_thinKeys72 ++ p34_thinKeys74 ++ p34_thinKeys76 ++ p34_thinKeys78 ++ p34_thinKeys80 ++ p34_thinKeys82 ++ p34_thinKeys84 ++ p34_thinKeys86 ++ p34_thinKeys88 ++ p34_thinKeys90 ++ p34_thinKeys92 ++ p34_thinKeys94 ++ p34_thinKeys96 ++ p34_thinKeys98 ++ p34_thinKeys100 ++ p34_thinKeys102 ++ p34_thinKeys104 ++ p34_thinKeys106 ++ p34_thinKeys108 ++ p34_thinKeys110 ++ p34_thinKeys112 ++ p34_thinKeys114 ++ p34_thinKeys116 ++ p34_thinKeys118 ++ p34_thinKeys120 ++ p34_thinKeys122 ++ p34_thinKeys124 ++ p34_thinKeys126 ++ p34_thinKeys128 ++ p34_thinKeys130 ++ p34_thinKeys132 ++ p34_thinKeys134 ++ p34_thinKeys136 ++ p34_thinKeys138 ++ p34_thinKeys140 ++ p34_thinKeys142 ++ p34_thinKeys144 ++ p34_thinKeys146 ++ p34_thinKeys148 ++ p34_thinKeys150 ++ p34_thinKeys152 ++ p34_thinKeys154 ++ p34_thinKeys156 ++ p34_thinKeys158 ++ p34_thinKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_thinTest0, p34_thinTest2, p34_thinTest4, p34_thinTest6, p34_thinTest8, p34_thinTest10, p34_thinTest12, p34_thinTest14, p34_thinTest16, p34_thinTest18, p34_thinTest20, p34_thinTest22, p34_thinTest24, p34_thinTest26, p34_thinTest28, p34_thinTest30, p34_thinTest32, p34_thinTest34, p34_thinTest36, p34_thinTest38, p34_thinTest40, p34_thinTest42, p34_thinTest44, p34_thinTest46, p34_thinTest48, p34_thinTest50, p34_thinTest52, p34_thinTest54, p34_thinTest56, p34_thinTest58, p34_thinTest60, p34_thinTest62, p34_thinTest64, p34_thinTest66, p34_thinTest68, p34_thinTest70, p34_thinTest72, p34_thinTest74, p34_thinTest76, p34_thinTest78, p34_thinTest80, p34_thinTest82, p34_thinTest84, p34_thinTest86, p34_thinTest88, p34_thinTest90, p34_thinTest92, p34_thinTest94, p34_thinTest96, p34_thinTest98, p34_thinTest100, p34_thinTest102, p34_thinTest104, p34_thinTest106, p34_thinTest108, p34_thinTest110, p34_thinTest112, p34_thinTest114, p34_thinTest116, p34_thinTest118, p34_thinTest120, p34_thinTest122, p34_thinTest124, p34_thinTest126, p34_thinTest128, p34_thinTest130, p34_thinTest132, p34_thinTest134, p34_thinTest136, p34_thinTest138, p34_thinTest140, p34_thinTest142, p34_thinTest144, p34_thinTest146, p34_thinTest148, p34_thinTest150, p34_thinTest152, p34_thinTest154, p34_thinTest156, p34_thinTest158, p34_thinTest160]

end Erdos151.Order67.Master
