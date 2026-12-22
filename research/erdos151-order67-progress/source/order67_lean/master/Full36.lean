import order67_lean.master.Restricted

/-! Full excess ceiling at 36 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full36Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,2707113,217812,0,6294113,0,0,[(7,1165024)],[]⟩
 else ⟨0,0,0,0,1689608,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,4689773,217812,0,4907585,15861278,4206501,[(10,22453)],[]⟩
 else (if j < 57 then ⟨-12323674,0,-5849850,2707113,217812,0,7164391,0,0,[],[]⟩
 else ⟨-211938633,0,0,483272,217812,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-28000864,0,-9815169,4659091,248493,0,5636493,15049372,4206501,[],[]⟩
 else ⟨0,-185643140,-6061492,2814991,217812,0,5050517,0,0,[(5,1094537)],[]⟩)
 else (if j < 62 then ⟨0,-212809880,0,483272,217812,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-110948205,-9379545,4689773,217812,0,4907585,13706645,4206501,[],[]⟩
 else ⟨-13725841,0,-11699699,2707113,217812,0,7892451,0,0,[(9,35667)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-105969316,0,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨-29403031,0,-19630338,4659091,248493,0,6762748,15049372,0,[],[]⟩)
 else (if j < 117 then ⟨-14975351,-217874211,-12558607,2922868,217812,0,4907585,0,0,[(11,78191)],[]⟩
 else (if j < 118 then ⟨-966543,-211843337,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨-28987861,-183534407,-19194714,4669318,238266,0,4907585,13379377,4206501,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-114348081,-12122983,2922868,217812,0,5627861,0,0,[(6,448955)],[]⟩
 else ⟨0,-106840564,0,483272,217812,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-110852979,-18759091,4664196,217812,0,4907585,11566095,4180924,[],[]⟩
 else (if j < 169 then ⟨-30989286,0,-44985780,4689773,217812,0,9698728,0,0,[],[]⟩
 else ⟨-70646211,0,0,483272,217812,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-30805198,0,-29445507,4659091,248493,0,8389364,15049372,0,[],[]⟩
 else ⟨-13192609,-230937469,-17113925,2519641,238266,0,4907585,0,0,[(10,52079)],[]⟩)
 else (if j < 174 then ⟨-2368710,-208072460,0,483272,217812,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-30512754,-252627900,-29009883,4689773,217812,0,4907585,13706645,0,[],[]⟩
 else ⟨-13466056,-127472215,-16678301,2618502,217812,0,4907585,0,0,[(3,362091)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-1933087,-105874021,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨-80381053,-123186799,-28574260,4689773,217812,0,4907585,11873017,4206501,[],[]⟩)
 else (if j < 181 then ⟨0,-90974531,-16242678,2707113,217812,0,5346043,0,0,[(6,309428)],[]⟩
 else (if j < 182 then ⟨0,-71517458,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨0,-111883131,-28138636,4689773,217812,0,4907585,10039388,4206501,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-32207365,0,-54310048,4659091,248493,0,10928508,0,0,[],[]⟩
 else ⟨-52984658,0,0,483272,217812,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-32207365,0,-39260676,4659091,248493,0,11888780,15049372,0,[],[]⟩
 else (if j < 229 then ⟨-31792195,-222366163,-52204430,4669318,238266,0,7286400,0,0,[],[]⟩
 else ⟨-5247012,-197068845,0,483272,217812,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-31792195,-348641857,-38825053,4669318,238266,0,4907585,13379377,0,[],[]⟩
 else ⟨-30608349,-132728554,-48945796,4583461,228039,0,7392245,0,0,[],[]⟩)
 else (if j < 234 then ⟨-4770480,-102070084,0,483272,217812,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-31377026,-135034586,-38389429,4679546,228039,0,7615080,11709383,0,[],[]⟩
 else ⟨-22836245,-95707098,-33458838,3538729,398269,0,6781011,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-4293947,-70086143,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨-25652052,-107402742,-37953805,4026047,217812,0,4907585,2074682,3542775,[],[]⟩)
 else (if j < 241 then ⟨0,-77899376,-21656903,2599235,217812,0,4907585,0,0,[(3,339803)],[]⟩
 else (if j < 242 then ⟨0,-53855906,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨0,-106980732,-37518181,4445688,217812,0,4907585,5276745,3962416,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-39260676,0,-64616118,4689773,217812,0,12103442,0,0,[],[]⟩
 else ⟨-42387727,0,0,483272,217812,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-38825053,-159321156,-62346867,4689773,217812,0,9183068,0,0,[],[]⟩
 else (if j < 288 then ⟨-10762826,-169758576,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨-36137875,-140618612,-56700283,4408328,217812,0,6790885,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-10265840,-90746361,0,473045,228039,0,0,0,0,[],[]⟩
 else ⟨-26170022,-94920333,-36696881,3002062,432550,0,5716725,0,0,[],[]⟩)
 else (if j < 294 then ⟨-9768853,-64104904,0,462817,238266,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-29301984,-109469928,-47768974,3608295,217812,0,4907585,0,0,[],[]⟩
 else ⟨-23880786,-78620884,-31472072,2742662,393241,0,5473701,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-31172579,-46062761,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨-31557536,-105595575,-47333350,3944692,217812,0,4907585,0,0,[],[]⟩)
 else (if j < 301 then ⟨0,-72056805,-31036449,2836988,217812,0,4907585,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-43258974,0,483272,217812,0,0,0,0,[],[]⟩
 else ⟨0,-112818056,-46897727,4689773,217812,0,6063750,6372132,4206501,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨1296836,0,-65171218,4368913,0,217812,16886601,0,0,[],[]⟩
 else ⟨-9966062,0,0,701084,0,217812,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨1686598,-117060977,-60839003,4374646,532939,217812,14490808,0,0,[],[]⟩
 else (if j < 344 then ⟨31075095,-216043093,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨-2141290,-118457827,-69205600,4907585,0,217812,9404639,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨31510718,-93790871,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨13626818,-82167066,-41076145,2991024,188163,217812,4907585,0,0,[],[]⟩)
 else (if j < 352 then ⟨31946342,-52749714,0,701084,0,217812,0,0,0,[],[]⟩
 else (if j < 353 then ⟨12828269,-60183297,-40640521,3145296,667513,217812,7142236,0,0,[(4,474943)],[]⟩
 else ⟨32381966,-32011324,0,701084,0,217812,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨10392222,-60242761,-40204898,3504254,1184082,217812,6023138,0,0,[(2,696628)],[]⟩
 else ⟨32817590,-19394040,0,701084,0,217812,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-57545595,-39865751,3772959,1134626,217812,4907585,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-10837310,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨-3060023,0,-75020783,4371779,0,217812,23917763,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-10821590,0,0,701084,0,217812,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-2670261,-128523456,-72820324,4377512,0,217812,17168727,0,0,[],[]⟩
 else ⟨26741166,-237069372,0,701084,0,217812,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-6475219,-129851513,-79009304,4907585,0,217812,11843526,0,0,[],[]⟩
 else (if j < 404 then ⟨27176790,-106688786,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨6888210,-84708298,-50891314,3291609,1254963,217812,12299943,0,0,[(7,94312)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨27612413,-62938175,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨6361134,-77817402,-50455690,3411946,1386037,217812,10637443,0,0,[(9,58385)],[]⟩)
 else (if j < 412 then ⟨28048037,-40845058,0,701084,0,217812,0,0,0,[],[]⟩
 else (if j < 413 then ⟨9271472,-60544715,-50020067,3108591,1254963,214820,6803766,0,0,[(2,3255842)],[]⟩
 else ⟨28483661,-27414938,0,701084,0,217812,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5089575,-62838830,-49584443,3679797,975639,217812,6831782,0,0,[(9,42835)],[]⟩
 else ⟨28919285,-18316316,0,701084,0,217812,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-57979601,-49245297,3772959,837843,217812,4907585,0,0,[(4,161624)],[]⟩
 else (if j < 452 then ⟨0,-11692837,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨-9535453,-152638886,-91976438,4907585,0,0,25893716,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨24116555,-240483080,0,701084,0,0,0,0,0,[],[]⟩
 else ⟨-9099829,-141245200,-89684255,4907585,0,0,15269576,0,0,[],[]⟩)
 else (if j < 460 then ⟨21067189,-109925757,0,701084,0,217812,0,0,0,[],[]⟩
 else (if j < 461 then ⟨357814,-103673748,-67511997,3779832,1071021,0,14377148,0,0,[],[]⟩
 else ⟨21502813,-67277897,0,701084,0,217812,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨1214233,-84958596,-60270859,3291609,1375301,217812,10573929,0,0,[(6,495860)],[]⟩
 else ⟨21938436,-45736155,0,701084,0,217812,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-1078047,-81680786,-59835236,3632597,1196067,217812,8922361,0,0,[],[]⟩
 else (if j < 472 then ⟨22374060,-32636861,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨-1379406,-74625809,-59399612,3724720,1134626,217812,7101559,0,0,[(9,53599)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨22809684,-23758790,0,701084,0,217812,0,0,0,[],[]⟩
 else ⟨4333071,-55481704,-58963988,3065113,1668422,217812,6189237,0,0,[],[]⟩)
 else (if j < 480 then ⟨-26049068,-10250793,0,701084,0,217812,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-61698046,-58590446,3755760,1146091,217812,4947809,0,0,[(5,272739)],[]⟩
 else ⟨0,-12334483,0,701084,0,217812,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-39038351,-70957276,0,0,0,4907585,0,0,[],[]⟩
 else ⟨-46829149,-247498043,0,8860049,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-31096589,-70521652,0,0,0,4907585,0,0,[],[]⟩
 else (if j < 520 then ⟨24486870,-57438967,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-23671492,-70086029,0,0,0,4907585,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨21437504,-38808909,0,0,0,217812,0,0,0,[],[]⟩
 else ⟨0,-16703675,-69650405,0,0,0,4907585,0,0,[],[]⟩)
 else (if j < 528 then ⟨21873128,-27282375,0,0,0,217812,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-12678865,-69214781,0,0,0,4907585,0,0,[],[]⟩
 else ⟨22308751,-19452811,0,0,0,217812,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-9973989,-68779157,0,0,0,4907585,0,0,[],[]⟩
 else ⟨14152081,-11280860,0,0,0,217812,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7269113,-68343534,0,0,0,4907585,0,0,[],[]⟩
 else (if j < 540 then ⟨17074768,-8575984,0,0,0,217812,0,0,0,[],[]⟩
 else ⟨0,-4564237,-67907910,0,0,0,4907585,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-2821742,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-79682586,-329181779,0,12257482,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-30949771,-79901198,0,0,0,4907585,0,0,[],[]⟩
 else (if j < 580 then ⟨-1352879,-74402929,0,2085098,0,217812,0,0,0,[],[]⟩
 else ⟨0,-25198909,-79465574,0,0,0,4907585,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨18490925,-24554931,0,0,0,47349,0,0,0,[],[]⟩
 else ⟨0,-22494034,-79029950,0,0,0,4907585,0,0,[],[]⟩)
 else (if j < 588 then ⟨12428838,-28949419,0,471289,2195567,217812,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-19789158,-78594326,0,0,0,4907585,0,0,[],[]⟩
 else ⟨6105829,-34692834,0,1316118,1181277,217812,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-17084282,-78158703,0,0,0,4907585,0,0,[],[]⟩
 else ⟨9056323,-28844371,0,1001759,2485364,217812,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-14379406,-77723079,0,0,0,4907585,0,0,[],[]⟩
 else (if j < 600 then ⟨19816470,-14100259,0,0,3644056,73409,0,0,0,[],[]⟩
 else ⟨0,-11674531,-77287455,0,0,0,4907585,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-12234171,0,0,3350586,133322,0,0,0,[],[]⟩
 else ⟨13138916,-35877919,0,0,2684301,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-32309203,-88845119,0,0,0,4907585,0,0,[],[]⟩
 else (if j < 644 then ⟨9822567,-36127921,0,468997,2305797,0,0,0,0,[],[]⟩
 else ⟨0,-29604327,-88409495,0,0,0,4907585,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨8675021,-35673573,0,666893,2713320,0,0,0,0,[],[]⟩
 else ⟨0,-26899451,-87973872,0,0,0,4907585,0,0,[],[]⟩)
 else (if j < 652 then ⟨5441220,-38088227,0,1125571,2596135,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-24194576,-87538248,0,0,0,4907585,0,0,[],[]⟩
 else ⟨3563761,-38678663,0,1414706,2596135,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-21489700,-87102624,0,0,0,4907585,0,0,[],[]⟩
 else ⟨-2995918,-31236055,0,970431,3223431,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-18784824,-86667000,0,0,0,4907585,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-17913577,0,0,3433073,0,0,0,0,[],[]⟩
 else ⟨6030711,-41321187,0,233731,3617909,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨2304635,-47284332,0,753944,3793338,0,0,0,0,[],[]⟩
 else ⟨-2352933,-52300500,0,1390593,3617909,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-5444298,-35234957,0,0,4915781,115526,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-33130028,-30223366,0,0,4859877,0,0,0,0,[],[]⟩
 else ⟨0,-34514654,0,0,5253786,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-3348834,-48867104,0,233731,4325755,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-5955746,-61834179,0,614048,5329727,0,0,0,0,[],[]⟩
 else ⟨-19564346,-65540665,0,1649422,4325755,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-18526903,-60450358,0,825691,5756439,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-1606339,-49941164,0,72678,5973941,0,0,0,0,[],[]⟩
 else ⟨0,-44898947,0,0,5696843,0,0,0,0,[],[]⟩))))))))

def full36Book : Book := ⟨36,false,false,-25395682,-243303543,0,0,0,0,217812,701084,⟨115,19,12,0,0,0,1,0⟩,full36Rates⟩

private def full36Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full36Test0 : full36Keys0.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full36Test2 : full36Keys2.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full36Test4 : full36Keys4.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full36Test6 : full36Keys6.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full36Test8 : full36Keys8.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full36Test10 : full36Keys10.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full36Test12 : full36Keys12.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full36Test14 : full36Keys14.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full36Test16 : full36Keys16.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full36Test18 : full36Keys18.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full36Test20 : full36Keys20.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full36Test22 : full36Keys22.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full36Test24 : full36Keys24.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full36Test26 : full36Keys26.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full36Test28 : full36Keys28.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full36Test30 : full36Keys30.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full36Test32 : full36Keys32.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full36Test34 : full36Keys34.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full36Test36 : full36Keys36.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full36Test38 : full36Keys38.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full36Test40 : full36Keys40.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full36Test42 : full36Keys42.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full36Test44 : full36Keys44.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full36Test46 : full36Keys46.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full36Test48 : full36Keys48.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full36Test50 : full36Keys50.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full36Test52 : full36Keys52.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full36Test54 : full36Keys54.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full36Test56 : full36Keys56.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full36Test58 : full36Keys58.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full36Test60 : full36Keys60.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full36Test62 : full36Keys62.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full36Test64 : full36Keys64.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full36Test66 : full36Keys66.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full36Test68 : full36Keys68.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full36Test70 : full36Keys70.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full36Test72 : full36Keys72.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full36Test74 : full36Keys74.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full36Test76 : full36Keys76.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full36Test78 : full36Keys78.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full36Test80 : full36Keys80.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full36Test82 : full36Keys82.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full36Test84 : full36Keys84.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full36Test86 : full36Keys86.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full36Test88 : full36Keys88.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full36Test90 : full36Keys90.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full36Test92 : full36Keys92.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full36Test94 : full36Keys94.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full36Test96 : full36Keys96.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full36Test98 : full36Keys98.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full36Test100 : full36Keys100.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full36Test102 : full36Keys102.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full36Test104 : full36Keys104.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full36Test106 : full36Keys106.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full36Test108 : full36Keys108.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full36Test110 : full36Keys110.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full36Test112 : full36Keys112.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full36Test114 : full36Keys114.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full36Test116 : full36Keys116.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full36Test118 : full36Keys118.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full36Test120 : full36Keys120.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full36Test122 : full36Keys122.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full36Test124 : full36Keys124.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full36Test126 : full36Keys126.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full36Test128 : full36Keys128.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full36Test130 : full36Keys130.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full36Test132 : full36Keys132.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full36Test134 : full36Keys134.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full36Test136 : full36Keys136.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full36Test138 : full36Keys138.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full36Test140 : full36Keys140.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full36Test142 : full36Keys142.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full36Test144 : full36Keys144.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full36Test146 : full36Keys146.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full36Test148 : full36Keys148.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full36Test150 : full36Keys150.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full36Test152 : full36Keys152.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full36Test154 : full36Keys154.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full36Test156 : full36Keys156.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full36Test158 : full36Keys158.all (reducedTest full36Book) = true := by decide +kernel
private def full36Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full36Test160 : full36Keys160.all (reducedTest full36Book) = true := by decide +kernel

theorem full36Checked : Restricted full36Book := by
  apply restrictedOfTest
  rw [show groups = full36Keys0 ++ full36Keys2 ++ full36Keys4 ++ full36Keys6 ++ full36Keys8 ++ full36Keys10 ++ full36Keys12 ++ full36Keys14 ++ full36Keys16 ++ full36Keys18 ++ full36Keys20 ++ full36Keys22 ++ full36Keys24 ++ full36Keys26 ++ full36Keys28 ++ full36Keys30 ++ full36Keys32 ++ full36Keys34 ++ full36Keys36 ++ full36Keys38 ++ full36Keys40 ++ full36Keys42 ++ full36Keys44 ++ full36Keys46 ++ full36Keys48 ++ full36Keys50 ++ full36Keys52 ++ full36Keys54 ++ full36Keys56 ++ full36Keys58 ++ full36Keys60 ++ full36Keys62 ++ full36Keys64 ++ full36Keys66 ++ full36Keys68 ++ full36Keys70 ++ full36Keys72 ++ full36Keys74 ++ full36Keys76 ++ full36Keys78 ++ full36Keys80 ++ full36Keys82 ++ full36Keys84 ++ full36Keys86 ++ full36Keys88 ++ full36Keys90 ++ full36Keys92 ++ full36Keys94 ++ full36Keys96 ++ full36Keys98 ++ full36Keys100 ++ full36Keys102 ++ full36Keys104 ++ full36Keys106 ++ full36Keys108 ++ full36Keys110 ++ full36Keys112 ++ full36Keys114 ++ full36Keys116 ++ full36Keys118 ++ full36Keys120 ++ full36Keys122 ++ full36Keys124 ++ full36Keys126 ++ full36Keys128 ++ full36Keys130 ++ full36Keys132 ++ full36Keys134 ++ full36Keys136 ++ full36Keys138 ++ full36Keys140 ++ full36Keys142 ++ full36Keys144 ++ full36Keys146 ++ full36Keys148 ++ full36Keys150 ++ full36Keys152 ++ full36Keys154 ++ full36Keys156 ++ full36Keys158 ++ full36Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full36Test0, full36Test2, full36Test4, full36Test6, full36Test8, full36Test10, full36Test12, full36Test14, full36Test16, full36Test18, full36Test20, full36Test22, full36Test24, full36Test26, full36Test28, full36Test30, full36Test32, full36Test34, full36Test36, full36Test38, full36Test40, full36Test42, full36Test44, full36Test46, full36Test48, full36Test50, full36Test52, full36Test54, full36Test56, full36Test58, full36Test60, full36Test62, full36Test64, full36Test66, full36Test68, full36Test70, full36Test72, full36Test74, full36Test76, full36Test78, full36Test80, full36Test82, full36Test84, full36Test86, full36Test88, full36Test90, full36Test92, full36Test94, full36Test96, full36Test98, full36Test100, full36Test102, full36Test104, full36Test106, full36Test108, full36Test110, full36Test112, full36Test114, full36Test116, full36Test118, full36Test120, full36Test122, full36Test124, full36Test126, full36Test128, full36Test130, full36Test132, full36Test134, full36Test136, full36Test138, full36Test140, full36Test142, full36Test144, full36Test146, full36Test148, full36Test150, full36Test152, full36Test154, full36Test156, full36Test158, full36Test160]

end Erdos151.Order67.Master
