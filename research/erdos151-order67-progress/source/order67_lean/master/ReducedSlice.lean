import order67_lean.master.Restricted

/-! Unweighted prices for 27 highs on a reduced host. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def slice27Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,229564842,0,627472053,0,0,[(10,311519598)],[]⟩
 else ⟨0,0,0,0,965979222,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,158255994,359664591,0,517920624,0,443931930,[(10,746327400)],[]⟩
 else (if j < 57 then ⟨-5784585768,0,-670280403,0,229564842,0,572381550,0,0,[(9,299163891)],[]⟩
 else ⟨-71732754483,0,0,0,229564842,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-1186376022,0,-1035841209,158255994,325176033,0,517920624,0,409443411,[(9,815372064)],[]⟩
 else ⟨0,-24942106410,0,0,291474222,0,517920624,0,0,[(9,353624817)],[]⟩)
 else (if j < 62 then ⟨0,-72651013851,0,0,229564842,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-13504101546,-316511988,158255994,353911857,0,517920624,0,438179196,[(9,845792961)],[]⟩
 else ⟨-2963821263,0,-4224118431,288355782,229564842,0,854908431,0,0,[(8,151116771)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-31966377261,0,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨-2963821263,0,-3372680025,288355782,229564842,0,548001831,0,0,[(8,769304484)],[]⟩)
 else (if j < 117 then ⟨0,-23885421066,-686872095,0,304600257,0,517920624,0,0,[(8,353624817)],[]⟩
 else (if j < 118 then ⟨0,-64851013851,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨-1270058634,-16926974181,-1372406178,160261296,357659289,0,517920624,0,443931930,[(8,938927847)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-17642924442,0,0,335140221,0,517920624,0,0,[(8,397134699)],[]⟩
 else ⟨0,-32884636629,0,0,229564842,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-13304283642,-633024015,158255994,348724623,0,517920624,0,432992001,[(8,967531305)],[]⟩
 else (if j < 169 then ⟨-3700468434,0,-4894398834,288355782,229564842,0,872065350,0,0,[(6,137083986)],[]⟩
 else ⟨-18710918148,0,0,0,229564842,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-3700468434,0,-4408521234,288355782,229564842,0,572921583,0,0,[(7,876223764)],[]⟩
 else ⟨-2983739265,-24245150553,-4224118431,288355782,229564842,0,698840571,0,0,[(7,172704870)],[]⟩)
 else (if j < 174 then ⟨-676893165,-55697227560,0,0,229564842,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1942941195,-18550666056,-2388194445,158255994,359664591,0,517920624,0,443931930,[(7,1052906595)],[]⟩
 else ⟨-91829790,-17972439459,-783135795,9959001,361690914,0,517920624,0,59754006,[(7,407701008)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-28984636629,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨-1232448087,-14303533569,-1668865224,158255994,345538362,0,517920624,0,429805701,[(7,1092652119)],[]⟩)
 else (if j < 181 then ⟨0,-13671046467,0,0,335140221,0,517920624,0,0,[(7,428123943)],[]⟩
 else (if j < 182 then ⟨0,-19629177555,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨0,-13233483120,-949536003,158255994,359664591,0,517920624,0,443931930,[(7,1128341955)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-4093169223,0,-5134746279,245362455,272558130,0,894019737,0,0,[(5,173201301)],[]⟩
 else ⟨-12083188611,0,0,0,229564842,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-4437115605,0,-5444362443,288355782,229564842,0,654473703,0,0,[(8,217071738)],[]⟩
 else (if j < 229 then ⟨-3102702096,-26529078771,-4138543305,211145220,306775404,0,638484249,0,0,[(6,233061192)],[]⟩
 else ⟨-1414687833,-45006950391,0,0,229564842,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-2679588366,-21732790833,-3424035654,158255994,359664591,0,517920624,0,443931930,[(6,353624817)],[]⟩
 else ⟨-1700387520,-19879874898,-2633266896,125447049,340992639,0,517920624,0,0,[(6,348465273),(10,5159583)],[]⟩)
 else (if j < 234 then ⟨-696811167,-24387825462,0,0,229564842,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-1962859197,-15697515171,-2704706433,158255994,341754270,0,536221296,0,426021648,[(6,1258573563)],[]⟩
 else ⟨-2132434434,-13735741188,-1786485870,96320328,421600257,0,749289840,0,0,[(6,434534607)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-17029177542,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨-1246130028,-14254966440,-1985377251,158255994,342238572,0,517920624,0,426505911,[(6,353624817)],[]⟩)
 else (if j < 241 then ⟨0,-11647349415,-137838948,8295846,395763849,0,630226350,0,49775076,[(6,495229722)],[]⟩
 else (if j < 242 then ⟨0,-13001447979,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨0,-13146357471,-1266048030,158255994,349938381,0,517920624,0,434205759,[(6,1328978742)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-4980530997,0,-6005972037,262901769,255018855,0,881368371,0,0,[(6,51123852)],[]⟩
 else ⟨-8106550881,0,0,0,229564842,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-4185680733,-19862723634,-4777688292,199666077,315419988,0,668889195,0,441097410,[(5,202656246)],[]⟩
 else (if j < 288 then ⟨-2157987624,-32819063355,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨-2530101483,-17861938575,-3508836240,136430385,355537026,0,549797703,0,0,[(5,312696618),(9,9051120)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1444005888,-19018627797,0,668421,229564842,0,0,0,0,[],[]⟩
 else ⟨-1635230844,-14559539436,-2501346510,114487698,319870122,0,517920624,0,360369204,[(5,375455847)],[]⟩)
 else (if j < 294 then ⟨-730024113,-13942494774,0,1336881,229564842,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1985377251,-15840797661,-3021218460,158255994,359664591,0,517920624,0,443931930,[(10,353624817)],[]⟩
 else ⟨-79672008,-11376157650,-816319179,9959001,358364565,0,517920624,0,59754006,[(5,451757163)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-3586238214,-10154888445,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨-1266048030,-14355097887,-2301889239,158255994,359664591,0,517920624,0,443931930,[(10,353624817)],[]⟩)
 else (if j < 301 then ⟨0,-9872039346,0,0,335140221,0,517920624,0,0,[(5,499520346)],[]⟩
 else (if j < 302 then ⟨0,-9024810288,0,0,229564842,0,0,0,0,[],[]⟩
 else ⟨0,-13175946342,-1582560018,158255994,359664591,0,517920624,0,443931930,[(10,353624817)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-870984543,0,-9781107219,460238376,374916048,229564842,1599791037,0,0,[(3,228514377)],[]⟩
 else ⟨-5323895109,0,0,73988655,0,229564842,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-416069082,-30989099115,-9425879619,491743668,379801773,229564842,953278794,0,0,[(4,225621162)],[]⟩
 else (if j < 344 then ⟨2925970983,-47491484937,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨721869408,-18175767675,-8110860732,421542108,450003333,229564842,1141138635,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨3596251386,-24082447467,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨1406113683,-14434610112,-7437444768,426956244,444589197,229564842,1237340910,0,0,[],[]⟩)
 else (if j < 352 then ⟨4266531789,-15832581375,0,73988655,0,229564842,0,0,0,[],[]⟩
 else (if j < 353 then ⟨2384848635,-12504867414,-6535698702,383288646,488256795,229564842,957172125,0,0,[(2,572585559)],[]⟩
 else ⟨4936812192,-11372508147,0,73988655,0,229564842,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨4568403840,-7635271215,-3865568889,203824764,419960151,229564842,898144143,0,0,[],[]⟩
 else ⟨5607092595,-8428352010,0,73988655,0,229564842,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5205854238,-2196936534,90104937,456395667,229564842,871545441,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-6242154477,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨-267241962,0,-10932046242,467291019,404254422,148704426,2303303418,0,0,[(3,153613746)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-3571548435,0,0,73988655,0,229564842,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-976358643,-20486050104,-10340797428,509282982,362262459,213920772,1852631274,0,0,[(5,69465864)],[]⟩
 else ⟨2255690580,-39453241893,0,73988655,0,229564842,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-385709220,-21831636879,-9342083205,483364011,388181430,229564842,1126124688,0,0,[],[]⟩
 else (if j < 404 then ⟨2925970983,-20733606348,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨406251300,-17091071556,-8603813400,476565063,394980378,227651619,1250445105,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨3596251386,-14046874257,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨1544978604,-13499131581,-7588448751,400492443,471052998,229564842,1390891905,0,0,[],[]⟩)
 else (if j < 412 then ⟨4266531789,-10368367971,0,73988655,0,229564842,0,0,0,[],[]⟩
 else (if j < 413 then ⟨4816564038,-7128678336,-3906090474,67708368,524761068,229564842,875272203,0,0,[],[]⟩
 else ⟨4936812192,-7893152085,0,73988655,0,229564842,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5264028783,-6545353503,-3422479398,122186766,465397842,226907265,978653754,0,0,[],[]⟩
 else ⟨-22428433833,-1346993583,0,73988655,0,229564842,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5268497754,-2535229086,101064288,456326598,229564842,1019662215,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-4489807803,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨854910615,-20177026116,-10883984748,427173981,444371460,98628387,2439486816,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨1532019138,-30141176832,0,80662530,0,229564842,0,0,0,[],[]⟩
 else ⟨-785216211,-18068913330,-10101257868,427173981,444371460,229564842,1901265756,0,0,[(4,157440465)],[]⟩)
 else (if j < 460 then ⟨2287386075,-16674865467,0,73988655,0,227583876,0,0,0,[],[]⟩
 else (if j < 461 then ⟨653619369,-14692977936,-8908779555,306822906,564722535,229564842,1663678302,0,0,[(2,524066400)],[]⟩
 else ⟨2925970983,-11814313524,0,73988655,0,229564842,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨1490245302,-13302712527,-8242729170,289217721,582327720,228772323,1505762115,0,0,[],[]⟩
 else ⟨3596251386,-9029087652,0,73988655,0,229564842,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨1605673446,-13079572038,-7807567638,387056982,484488459,229564842,1546679823,0,0,[(2,621501192)],[]⟩
 else (if j < 472 then ⟨4266531789,-7089839952,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨2081700465,-12500587866,-7256961699,427173981,444371460,229564842,1402611678,0,0,[(2,670218627)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨4936812192,-5573581338,0,73988655,0,229564842,0,0,0,[],[]⟩
 else ⟨5544343662,-5678479794,-3479100807,78071916,467822784,229564842,989293461,0,0,[(2,1493459994)],[]⟩)
 else (if j < 480 then ⟨5778961266,-3520278060,0,0,73988655,229564842,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-4179890403,-2793670113,0,528355386,229564842,925487238,0,0,[(2,1817380032)],[]⟩
 else ⟨0,-2509649883,0,0,73988655,229564842,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨5850356928,-9478329159,-8111588043,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨-1337002368,-18235209564,0,439290228,0,229564842,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨6520637331,-7420650159,-7392258861,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else (if j < 520 then ⟨1923330825,-9716528718,0,115533639,0,229564842,0,0,0,[],[]⟩
 else ⟨7188291513,-5890079676,-6672929640,0,0,0,517920624,0,0,[(1,353624817)],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨2631154500,-7815317796,0,110840730,0,229564842,0,0,0,[],[]⟩
 else ⟨7647421197,-4476572958,-5953600419,0,0,0,517920624,0,0,[(1,353624817)],[]⟩)
 else (if j < 528 then ⟨3338978175,-5508185358,0,57076890,0,229564842,0,0,0,[],[]⟩
 else (if j < 529 then ⟨8106550881,-3414377499,-5234271237,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨3808873185,-3565495440,0,0,0,229564842,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨8565680565,-2591603079,-4514942016,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨2235204387,-2193574422,0,0,0,229564842,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨9024810288,-2132473395,-3795612795,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else (if j < 540 then ⟨-5229644121,-821653443,0,0,0,229564842,0,0,0,[],[]⟩
 else ⟨0,-1673343711,-3076283613,0,0,0,517920624,0,0,[(1,353624817)],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-1413459021,0,0,0,229564842,0,0,0,[],[]⟩
 else ⟨3554641116,-15131819352,0,286964457,523081845,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨6520637331,-6961520475,-7708770849,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else (if j < 580 then ⟨5450270514,-5584131384,0,0,342945252,66897909,0,0,0,[],[]⟩
 else ⟨7188291513,-5430949992,-6989441667,0,0,0,517920624,0,0,[(1,353624817)],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨5632232112,-5898952761,0,12171822,471785340,91331955,0,0,0,[],[]⟩
 else ⟨7647421197,-4017443235,-6270112446,0,0,0,517920624,0,0,[(1,353624817)],[]⟩)
 else (if j < 588 then ⟨3022466187,-6736621788,0,86962434,374371725,229564842,0,0,0,[],[]⟩
 else (if j < 589 then ⟨8106550881,-2955247815,-5550783225,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨3327245727,-4251725868,0,0,393909243,220823928,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨8565680565,-2280450705,-4831454043,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨1386094632,-3003650247,0,0,349469250,229564842,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨9024810288,-1821321021,-4112124822,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else (if j < 600 then ⟨-5807098908,-1608727575,0,0,301532868,229564842,0,0,0,[],[]⟩
 else ⟨0,-1362191337,-3392795601,0,0,0,517920624,0,0,[(1,353624817)],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-3599291319,0,0,535720380,229564842,0,0,0,[],[]⟩
 else ⟨6115579665,-8874460413,0,0,738876060,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨7133509422,-4971820308,-7305953655,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else (if j < 644 then ⟨6743052303,-7460991096,0,20780682,700381617,0,0,0,0,[],[]⟩
 else ⟨7647421197,-3558313551,-6586624434,0,0,0,517920624,0,0,[(1,353624817)],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨7622691453,-4623461427,0,0,563019756,14384214,0,0,0,[],[]⟩
 else ⟨8106550881,-2496118131,-5867295252,0,0,0,517920624,0,0,[(1,353624817)],[]⟩)
 else (if j < 652 then ⟨5828181684,-3649073337,0,0,435547476,128964693,0,0,0,[],[]⟩
 else (if j < 653 then ⟨8565680565,-1969298331,-5147966031,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨3591121872,-4080692070,0,0,439222719,229564842,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨9024810288,-1510168647,-4428636810,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else ⟨-3292223766,-2097906993,0,0,342297813,229564842,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-1051038963,-3709307628,0,0,0,517920624,0,0,[(1,353624817)],[]⟩
 else (if j < 701 then ⟨0,-4538651169,0,0,614000361,229564842,0,0,0,[],[]⟩
 else ⟨6510449205,-7428498948,0,0,742849887,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨7536326655,-4769523213,0,0,589575792,0,0,0,0,[],[]⟩
 else ⟨8106550881,-3125072418,0,0,517397556,3447873,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨6144641958,-3343109406,0,0,475238868,132083484,0,0,0,[],[]⟩
 else (if j < 721 then ⟨2073180369,-3858659688,0,26463840,449331480,229564842,0,0,0,[],[]⟩
 else ⟨0,-5384777463,0,0,684510879,229564842,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨5292379131,-9927852480,0,61364589,845510250,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨5517696054,-9911987787,0,147256005,797230512,0,0,0,0,[],[]⟩
 else ⟨7476937026,-6041178234,0,0,763854234,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨8149262316,-5071116141,0,8770125,738167742,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨8640015267,-4324794045,0,0,757436589,0,0,0,0,[],[]⟩
 else ⟨0,-7064545215,0,0,830795745,223260609,0,0,0,[],[]⟩))))))))

def slice27Book : Book := ⟨27,true,false,-46190756118,-104325757575,4138765956,5796939954,4085714295,235034457684,229564842,73988655,⟨4602,858,507,0,0,0,39,0⟩,slice27Rates⟩

def slice27Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
theorem slice27Test0 : slice27Keys0.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
theorem slice27Test2 : slice27Keys2.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
theorem slice27Test4 : slice27Keys4.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
theorem slice27Test6 : slice27Keys6.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
theorem slice27Test8 : slice27Keys8.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
theorem slice27Test10 : slice27Keys10.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
theorem slice27Test12 : slice27Keys12.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
theorem slice27Test14 : slice27Keys14.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
theorem slice27Test16 : slice27Keys16.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
theorem slice27Test18 : slice27Keys18.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
theorem slice27Test20 : slice27Keys20.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
theorem slice27Test22 : slice27Keys22.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
theorem slice27Test24 : slice27Keys24.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
theorem slice27Test26 : slice27Keys26.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
theorem slice27Test28 : slice27Keys28.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
theorem slice27Test30 : slice27Keys30.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
theorem slice27Test32 : slice27Keys32.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
theorem slice27Test34 : slice27Keys34.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
theorem slice27Test36 : slice27Keys36.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
theorem slice27Test38 : slice27Keys38.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
theorem slice27Test40 : slice27Keys40.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
theorem slice27Test42 : slice27Keys42.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
theorem slice27Test44 : slice27Keys44.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
theorem slice27Test46 : slice27Keys46.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
theorem slice27Test48 : slice27Keys48.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
theorem slice27Test50 : slice27Keys50.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
theorem slice27Test52 : slice27Keys52.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
theorem slice27Test54 : slice27Keys54.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
theorem slice27Test56 : slice27Keys56.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
theorem slice27Test58 : slice27Keys58.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
theorem slice27Test60 : slice27Keys60.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
theorem slice27Test62 : slice27Keys62.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
theorem slice27Test64 : slice27Keys64.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
theorem slice27Test66 : slice27Keys66.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
theorem slice27Test68 : slice27Keys68.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
theorem slice27Test70 : slice27Keys70.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
theorem slice27Test72 : slice27Keys72.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
theorem slice27Test74 : slice27Keys74.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
theorem slice27Test76 : slice27Keys76.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
theorem slice27Test78 : slice27Keys78.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
theorem slice27Test80 : slice27Keys80.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
theorem slice27Test82 : slice27Keys82.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
theorem slice27Test84 : slice27Keys84.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
theorem slice27Test86 : slice27Keys86.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
theorem slice27Test88 : slice27Keys88.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
theorem slice27Test90 : slice27Keys90.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
theorem slice27Test92 : slice27Keys92.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
theorem slice27Test94 : slice27Keys94.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
theorem slice27Test96 : slice27Keys96.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
theorem slice27Test98 : slice27Keys98.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
theorem slice27Test100 : slice27Keys100.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
theorem slice27Test102 : slice27Keys102.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
theorem slice27Test104 : slice27Keys104.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
theorem slice27Test106 : slice27Keys106.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
theorem slice27Test108 : slice27Keys108.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
theorem slice27Test110 : slice27Keys110.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
theorem slice27Test112 : slice27Keys112.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
theorem slice27Test114 : slice27Keys114.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
theorem slice27Test116 : slice27Keys116.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
theorem slice27Test118 : slice27Keys118.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
theorem slice27Test120 : slice27Keys120.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
theorem slice27Test122 : slice27Keys122.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
theorem slice27Test124 : slice27Keys124.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
theorem slice27Test126 : slice27Keys126.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
theorem slice27Test128 : slice27Keys128.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
theorem slice27Test130 : slice27Keys130.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
theorem slice27Test132 : slice27Keys132.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
theorem slice27Test134 : slice27Keys134.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
theorem slice27Test136 : slice27Keys136.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
theorem slice27Test138 : slice27Keys138.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
theorem slice27Test140 : slice27Keys140.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
theorem slice27Test142 : slice27Keys142.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
theorem slice27Test144 : slice27Keys144.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
theorem slice27Test146 : slice27Keys146.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
theorem slice27Test148 : slice27Keys148.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
theorem slice27Test150 : slice27Keys150.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
theorem slice27Test152 : slice27Keys152.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
theorem slice27Test154 : slice27Keys154.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
theorem slice27Test156 : slice27Keys156.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
theorem slice27Test158 : slice27Keys158.all (reducedTest slice27Book) = true := by decide +kernel
def slice27Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
theorem slice27Test160 : slice27Keys160.all (reducedTest slice27Book) = true := by decide +kernel

theorem slice27Checked : Restricted slice27Book := by
  apply restrictedOfTest
  rw [show groups = slice27Keys0 ++ slice27Keys2 ++ slice27Keys4 ++ slice27Keys6 ++ slice27Keys8 ++ slice27Keys10 ++ slice27Keys12 ++ slice27Keys14 ++ slice27Keys16 ++ slice27Keys18 ++ slice27Keys20 ++ slice27Keys22 ++ slice27Keys24 ++ slice27Keys26 ++ slice27Keys28 ++ slice27Keys30 ++ slice27Keys32 ++ slice27Keys34 ++ slice27Keys36 ++ slice27Keys38 ++ slice27Keys40 ++ slice27Keys42 ++ slice27Keys44 ++ slice27Keys46 ++ slice27Keys48 ++ slice27Keys50 ++ slice27Keys52 ++ slice27Keys54 ++ slice27Keys56 ++ slice27Keys58 ++ slice27Keys60 ++ slice27Keys62 ++ slice27Keys64 ++ slice27Keys66 ++ slice27Keys68 ++ slice27Keys70 ++ slice27Keys72 ++ slice27Keys74 ++ slice27Keys76 ++ slice27Keys78 ++ slice27Keys80 ++ slice27Keys82 ++ slice27Keys84 ++ slice27Keys86 ++ slice27Keys88 ++ slice27Keys90 ++ slice27Keys92 ++ slice27Keys94 ++ slice27Keys96 ++ slice27Keys98 ++ slice27Keys100 ++ slice27Keys102 ++ slice27Keys104 ++ slice27Keys106 ++ slice27Keys108 ++ slice27Keys110 ++ slice27Keys112 ++ slice27Keys114 ++ slice27Keys116 ++ slice27Keys118 ++ slice27Keys120 ++ slice27Keys122 ++ slice27Keys124 ++ slice27Keys126 ++ slice27Keys128 ++ slice27Keys130 ++ slice27Keys132 ++ slice27Keys134 ++ slice27Keys136 ++ slice27Keys138 ++ slice27Keys140 ++ slice27Keys142 ++ slice27Keys144 ++ slice27Keys146 ++ slice27Keys148 ++ slice27Keys150 ++ slice27Keys152 ++ slice27Keys154 ++ slice27Keys156 ++ slice27Keys158 ++ slice27Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, slice27Test0, slice27Test2, slice27Test4, slice27Test6, slice27Test8, slice27Test10, slice27Test12, slice27Test14, slice27Test16, slice27Test18, slice27Test20, slice27Test22, slice27Test24, slice27Test26, slice27Test28, slice27Test30, slice27Test32, slice27Test34, slice27Test36, slice27Test38, slice27Test40, slice27Test42, slice27Test44, slice27Test46, slice27Test48, slice27Test50, slice27Test52, slice27Test54, slice27Test56, slice27Test58, slice27Test60, slice27Test62, slice27Test64, slice27Test66, slice27Test68, slice27Test70, slice27Test72, slice27Test74, slice27Test76, slice27Test78, slice27Test80, slice27Test82, slice27Test84, slice27Test86, slice27Test88, slice27Test90, slice27Test92, slice27Test94, slice27Test96, slice27Test98, slice27Test100, slice27Test102, slice27Test104, slice27Test106, slice27Test108, slice27Test110, slice27Test112, slice27Test114, slice27Test116, slice27Test118, slice27Test120, slice27Test122, slice27Test124, slice27Test126, slice27Test128, slice27Test130, slice27Test132, slice27Test134, slice27Test136, slice27Test138, slice27Test140, slice27Test142, slice27Test144, slice27Test146, slice27Test148, slice27Test150, slice27Test152, slice27Test154, slice27Test156, slice27Test158, slice27Test160]

end Erdos151.Order67.Master
