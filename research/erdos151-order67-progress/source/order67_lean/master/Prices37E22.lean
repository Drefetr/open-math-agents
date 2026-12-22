import order67_lean.master.AcrossCheck

/-! Integer prices for H = 37 at 22 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p37_e22Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,604434668,0,1326709851,0,0,[],[]⟩
 else ⟨0,0,0,0,2022615964,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1043568103,283141748,0,1326709851,3607988916,1137179872,[],[]⟩
 else (if j < 57 then ⟨-1035043321,0,-2977340937,172874404,855066943,0,1326709851,0,0,[],[]⟩
 else ⟨-240042184061,0,0,0,283141748,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-8000592913,0,-2653419701,1043568103,283141748,0,1326709851,3355823572,0,[],[]⟩
 else ⟨0,-29285098793,-1825537764,18722354,283141748,0,1326709851,0,112334123,[],[]⟩)
 else (if j < 62 then ⟨0,-241174751052,0,0,283141748,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-46826580522,-2087136206,1043568103,283141748,0,1326709851,2091634722,1137179872,[],[]⟩
 else ⟨-2137072071,0,-6109143859,84434817,283141748,0,1326709851,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-111321092030,0,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-9810138362,0,-5306839403,1043568103,283141748,0,1326709851,3103658228,0,[],[]⟩)
 else (if j < 117 then ⟨-912747294,-34996956023,-2781176510,140878110,897949568,0,1326709851,0,0,[(7,6231967)],[]⟩
 else (if j < 118 then ⟨0,-223774751052,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-8038626179,-51367853913,-4740555907,1043568103,283141748,0,1326709851,1626461069,0,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-29979746778,-1916567355,0,283141748,0,1326709851,0,0,[],[]⟩
 else ⟨0,-112453659021,0,0,283141748,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-46260297027,-4174272412,1043568103,283141748,0,1326709851,575280527,1137179872,[],[]⟩
 else (if j < 169 then ⟨-8225257509,0,-13403452847,619264815,540398794,0,1326709851,0,0,[],[]⟩
 else ⟨-68414061354,0,0,0,283141748,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-9050851012,0,-7960259104,722464003,283141748,0,1326709851,0,0,[],[]⟩
 else ⟨-2459091883,-39906174948,-4460434938,119933135,880738392,0,1326709851,0,719598809,[],[]⟩)
 else (if j < 174 then ⟨-1739493074,-202895764904,0,0,283141748,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-8996138392,-54297472978,-7393975609,937063948,283141748,0,1326709851,5567020743,0,[(8,737098936)],[]⟩
 else ⟨-324886604,-33188899241,-2153633078,54514951,913271685,0,1326709851,0,327089707,[(6,33004812)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-103753659021,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-7465391007,-49486300753,-6827692113,967159548,283141748,0,1326709851,0,1060771317,[(8,119951611)],[]⟩)
 else (if j < 181 then ⟨0,-29883988210,-349153830,43567407,957146379,0,1326709851,0,0,[(5,58019655)],[]⟩
 else (if j < 182 then ⟨0,-69546628344,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨0,-45694013532,-6261408618,1043568103,283141748,0,1326709851,0,1137179872,[(7,134439095)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-8903327525,0,-13268607490,477830386,626151143,0,1326709851,0,0,[],[]⟩
 else ⟨-46960546015,0,0,0,283141748,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-13429229261,0,-10613678806,1043568103,283141748,0,2752424707,2599327540,0,[],[]⟩
 else (if j < 229 then ⟨-7242954080,-50047916794,-11762326361,491722728,646978614,0,1326709851,0,0,[],[]⟩
 else ⟨-3697045953,-177883613194,0,0,283141748,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-9380093187,-53742028141,-10047395310,758865117,283141748,0,1326709851,0,0,[],[]⟩
 else ⟨-2910356502,-40797605333,-5109692494,154727384,901731210,0,1326709851,0,0,[],[]⟩)
 else (if j < 234 then ⟨-1848522976,-93205136045,0,0,283141748,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-8707617849,-53399450004,-9481111815,896244722,283141748,0,1326709851,0,989856491,[(11,219781283)],[]⟩
 else ⟨-327089707,-33276817663,-2284642586,54514951,924261488,0,1326709851,0,0,[(6,9549958)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-2203103,-63745893977,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-7694415671,-50011527097,-8914828319,991033473,283141748,0,1326709851,0,1084645242,[(6,356955357)],[]⟩)
 else (if j < 241 then ⟨0,-28220161375,-361153320,0,829844175,0,1741907018,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-48093113006,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨0,-45588166149,-8348544824,1038275734,283141748,0,1326709851,0,1131887503,[(6,421920172)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-10978608528,0,-15811749861,511047330,653686367,0,1326709851,0,0,[],[]⟩
 else ⟨-34088436812,0,0,0,283141748,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-7921024095,-50815802903,-11627481004,350288299,732730963,0,1326709851,0,0,[],[]⟩
 else (if j < 288 then ⟨-5654598831,-148956355727,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-4764810429,-43884804045,-6869326980,138944332,913313944,0,1326709851,0,833665989,[(9,3599671)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-3806075855,-80644545239,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-2350327849,-38903274184,-4307880728,65462495,913313944,0,1326709851,0,392774971,[],[]⟩)
 else (if j < 294 then ⟨-2058085797,-56574571146,0,0,283141748,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-9295382125,-54911210282,-11568248021,964961099,283141748,0,1326709851,0,1058572868,[],[]⟩
 else ⟨-347951911,-32242842677,-2271082438,19016633,885756092,0,1326709851,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-347951911,-43656125028,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨-8348544824,-51224610365,-11001964525,1043568103,283141748,0,1326709851,0,1137179872,[],[]⟩)
 else (if j < 301 then ⟨0,-28118780985,-666241192,0,832496667,0,1326709851,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-35221003803,0,0,283141748,0,0,0,0,[],[]⟩
 else ⟨0,-45694013532,-10435681030,1043568103,283141748,0,1326709851,0,1137179872,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨14220501894,0,-16325697244,696664053,630045798,0,1326709851,0,0,[],[]⟩
 else ⟨-8514919032,0,0,189529979,0,283141748,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨11652442584,-31389570403,-12906931745,659512138,667197713,283141748,1326709851,0,0,[],[]⟩
 else (if j < 344 then ⟨15347676641,-128960464390,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨15270483796,-23111114203,-7441531698,415381153,774723268,283141748,1326709851,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨17007364992,-60692054071,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨18441353794,-15698546253,-3740925511,227146570,791290677,283141748,1326709851,0,0,[(2,271929154)],[]⟩)
 else (if j < 352 then ⟨18667053343,-36829458398,0,189529979,0,283141748,0,0,0,[],[]⟩
 else (if j < 353 then ⟨20920924239,-10108522101,-1006750658,90499554,845883934,283141748,1326709851,0,0,[],[]⟩
 else ⟨20326741693,-24068316386,0,189529979,0,283141748,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨22302473309,-8659765123,629402819,136856101,833043669,283141748,1687738970,0,0,[],[]⟩
 else ⟨21986430044,-15747755838,0,189529979,0,283141748,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6703733561,2417738672,157848919,794839676,283141748,1326709851,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-9647486023,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨7515142180,0,-31060076071,1326709851,0,0,3994371116,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5300809527,0,0,189529979,0,283141748,0,0,0,[],[]⟩
 else (if j < 397 then ⟨14989291387,-31967354784,-15166702895,600565366,726144484,0,1326709851,0,0,[],[]⟩
 else ⟨18277574490,-120722072839,0,189529979,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨13395715080,-26578857357,-9877417072,441603076,804590166,283141748,1326709851,0,0,[],[]⟩
 else (if j < 404 then ⟨15153806987,-58248461594,0,221841588,0,283141748,0,0,0,[],[]⟩
 else ⟨14416575548,-25012545983,-9395469255,522119684,804590166,283141748,1326709851,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨17007364992,-36177609210,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨18441353794,-15185460717,-4033925293,227146570,804590166,283141748,1326709851,0,0,[(2,188629984)],[]⟩)
 else (if j < 412 then ⟨18667053343,-24409273670,0,189529979,0,283141748,0,0,0,[],[]⟩
 else (if j < 413 then ⟨20085127197,-12245641212,-2233822317,229799061,804590166,283141748,2122021861,0,0,[(6,24867075)],[]⟩
 else ⟨20326741693,-16684397006,0,189529979,0,283141748,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨21885433161,-9374905826,-235681030,209963734,788022758,281941434,1823141830,0,0,[],[]⟩
 else ⟨21986430044,-10981249780,0,189529979,0,283141748,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-8488777000,330602466,285391006,808732019,283141748,1326709851,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-6433376518,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨13073835356,-35302289114,-17918490014,631873204,694836647,0,5830937676,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨16612581157,-114493413485,0,189529979,0,0,0,0,0,[],[]⟩
 else ⟨15151683192,-31035689728,-15372103346,580266391,746443460,0,3942629146,0,0,[],[]⟩)
 else (if j < 460 then ⟨18277574490,-53935396163,0,189529979,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨16808392821,-27716651307,-13773277644,581301854,745407997,0,2259616542,0,0,[],[]⟩
 else ⟨19942567823,-32639394834,0,189529979,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨16797580390,-18534348332,-7065690675,224494079,963552457,283141748,2134668965,0,0,[],[]⟩
 else ⟨16797580390,-24287509833,0,224494079,0,283141748,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨19245071421,-11994279020,-3455384227,93193632,885106775,283141748,1981037426,0,0,[(2,153877116)],[]⟩
 else (if j < 472 then ⟨18667053343,-16957162834,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨20328167652,-10951810401,-2889100731,189292319,845883934,283141748,1978208777,0,0,[(4,40540205)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨20326741693,-11761784087,0,189529979,0,283141748,0,0,0,[],[]⟩
 else ⟨21800006650,-9498570026,-2322817236,220600544,905917710,283141748,1751984584,0,0,[],[]⟩)
 else (if j < 480 then ⟨6123610092,-5310485459,0,189529979,0,283141748,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6948587766,-1756533740,178886851,1021740328,283141748,1502090928,0,0,[],[]⟩
 else ⟨0,-1369374688,0,0,189529979,283141748,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-18323519496,-12422393761,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨-16432403256,-121041658363,0,4320153030,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-15630579081,-10804929724,0,0,0,1326709851,0,0,[],[]⟩
 else (if j < 520 then ⟨19437077493,-29644040350,0,44592103,0,0,0,0,0,[],[]⟩
 else ⟨0,-12937638665,-9187465687,0,0,0,1326709851,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨21175083607,-18986265028,0,0,0,17732753,0,0,0,[],[]⟩
 else ⟨0,-10244698250,-7570001650,0,0,0,1326709851,0,0,[],[]⟩)
 else (if j < 528 then ⟨23123800986,-12158314147,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8217825442,-5952537613,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨19695489225,-9660357204,0,0,0,283141748,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6190952633,-4976236937,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨21463921565,-6133726524,0,0,0,283141748,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-4164079825,-4409953442,0,0,0,1326709851,0,0,[],[]⟩
 else (if j < 540 then ⟨14405805129,-1898945843,0,0,0,280080990,0,0,0,[],[]⟩
 else ⟨0,-2137207017,-3843669946,0,0,0,1326709851,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-252597391,0,0,0,283141748,0,0,0,[],[]⟩
 else ⟨-36919492586,-182502926354,0,6881039197,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-15064295585,-11375711735,0,0,0,1326709851,0,0,[],[]⟩
 else (if j < 580 then ⟨13981065524,-31670091565,0,726593599,0,0,0,0,0,[],[]⟩
 else ⟨0,-12371355170,-9758247698,0,0,0,1326709851,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨20519464193,-13923735104,0,117417932,0,0,0,0,0,[],[]⟩
 else ⟨0,-9678414755,-8195940134,0,0,0,1326709851,0,0,[],[]⟩)
 else (if j < 588 then ⟨20818632383,-7979564268,0,0,0,126913211,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7651541946,-7629656639,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨21567142456,-5952691460,0,0,533649094,185202345,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-5624669138,-7063373143,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨20680669228,-4413457139,0,0,794839676,283141748,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-3597796330,-6497089648,0,0,0,1326709851,0,0,[],[]⟩
 else (if j < 600 then ⟨21246952723,-2257494291,0,0,845605398,283141748,0,0,0,[],[]⟩
 else ⟨0,-1570923521,-5930806152,0,0,0,1326709851,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-127926965,0,0,730294656,283141748,0,0,0,[],[]⟩
 else ⟨24886671570,-18389744634,0,45029344,0,0,0,0,0,[],[⟨1,2,122,1120978609⟩]⟩)
 else (if j < 641 then ⟨0,-11805071674,-10849359835,0,0,0,1326709851,0,0,[],[]⟩
 else (if j < 644 then ⟨24471230975,-10307512123,0,0,0,0,0,0,0,[],[⟨1,2,122,596275534⟩]⟩
 else ⟨0,-9112131259,-10283076340,0,0,0,1326709851,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨26742333244,-6983461719,0,0,0,0,0,0,0,[],[⟨1,2,122,603088710⟩]⟩
 else ⟨0,-7085258451,-9716792845,0,0,0,1326709851,0,0,[],[]⟩)
 else (if j < 652 then ⟨20837235598,-4508836558,0,0,0,283141748,0,0,0,[],[⟨1,2,122,468331012⟩]⟩
 else (if j < 653 then ⟨0,-5058385642,-9150509349,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨21006630750,-3682252546,0,0,0,222334988,0,0,0,[],[⟨2,1,286,398987513⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-3031512834,-8584225854,0,0,0,1326709851,0,0,[],[]⟩
 else ⟨16424372710,-1677165675,0,0,0,283141748,0,0,0,[],[⟨2,1,286,374441981⟩]⟩)
 else (if j < 661 then ⟨0,-1004640026,-8017942358,0,0,0,1326709851,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-127926965,0,0,0,283141748,0,0,0,[],[⟨1,2,122,108040483⟩,⟨2,1,286,311127087⟩]⟩
 else ⟨23279058316,-15155890016,0,0,0,0,0,0,0,[],[⟨1,1,162,1404338516⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨25253356706,-13459717840,0,0,0,0,0,0,0,[],[⟨1,2,156,425881233⟩,⟨1,1,162,1256583497⟩]⟩
 else ⟨24967877735,-10094788380,0,0,0,0,0,0,0,[],[⟨1,1,162,1682464730⟩]⟩)
 else (if j < 717 then ⟨19277790077,-7573422725,0,0,0,283141748,0,0,0,[],[⟨1,1,162,1385696630⟩]⟩
 else (if j < 721 then ⟨21066686241,-5117259210,0,0,1521933181,83441451,0,0,0,[],[]⟩
 else ⟨0,-2792197393,0,0,1063328460,283141748,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨19992660024,-19605909440,0,0,0,0,0,0,0,[],[⟨1,2,186,1960590944⟩]⟩
 else (if j < 769 then ⟨19678112984,-18178966249,0,0,0,23873925,0,0,0,[],[⟨1,2,186,2186140889⟩]⟩
 else ⟨20467059993,-14601027946,0,0,0,23873925,0,0,0,[],[⟨1,2,186,2074809132⟩]⟩))
 else (if j < 777 then ⟨18648604545,-11492600400,0,0,0,0,0,0,0,[],[⟨1,2,186,2060756146⟩]⟩
 else (if j < 781 then ⟨5027026847,-5117259210,0,0,0,0,0,0,0,[],[⟨1,2,186,1605374632⟩]⟩
 else ⟨0,-4524997557,0,0,0,0,0,0,0,[],[⟨1,2,186,1563070228⟩]⟩))))))))

def p37_e22 : Book := ⟨37,true,false,-124896366795,-299347162724,0,10200000000,34923189661,1993445000338,283141748,189529979,⟨90,18,14,0,0,1,0,0⟩,p37_e22Rates⟩
def p37_e22Root : AcrossRates := ⟨0,0,-9560246419,9560246419,0,0,2,52⟩

theorem p37_e22_upper : weightedUpper p37_e22 = -15064527186 := by decide +kernel

theorem p37_e22_private : PrivOK p37_e22 := by
  have a : groups.all (fun p => (p37_e22.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e22Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e22Test0 : p37_e22Keys0.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e22Test2 : p37_e22Keys2.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e22Test4 : p37_e22Keys4.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e22Test6 : p37_e22Keys6.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e22Test8 : p37_e22Keys8.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e22Test10 : p37_e22Keys10.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e22Test12 : p37_e22Keys12.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e22Test14 : p37_e22Keys14.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e22Test16 : p37_e22Keys16.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e22Test18 : p37_e22Keys18.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e22Test20 : p37_e22Keys20.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e22Test22 : p37_e22Keys22.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e22Test24 : p37_e22Keys24.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e22Test26 : p37_e22Keys26.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e22Test28 : p37_e22Keys28.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e22Test30 : p37_e22Keys30.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e22Test32 : p37_e22Keys32.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e22Test34 : p37_e22Keys34.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e22Test36 : p37_e22Keys36.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e22Test38 : p37_e22Keys38.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e22Test40 : p37_e22Keys40.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e22Test42 : p37_e22Keys42.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e22Test44 : p37_e22Keys44.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e22Test46 : p37_e22Keys46.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e22Test48 : p37_e22Keys48.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e22Test50 : p37_e22Keys50.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e22Test52 : p37_e22Keys52.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e22Test54 : p37_e22Keys54.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e22Test56 : p37_e22Keys56.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e22Test58 : p37_e22Keys58.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e22Test60 : p37_e22Keys60.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e22Test62 : p37_e22Keys62.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e22Test64 : p37_e22Keys64.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e22Test66 : p37_e22Keys66.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e22Test68 : p37_e22Keys68.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e22Test70 : p37_e22Keys70.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e22Test72 : p37_e22Keys72.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e22Test74 : p37_e22Keys74.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e22Test76 : p37_e22Keys76.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e22Test78 : p37_e22Keys78.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e22Test80 : p37_e22Keys80.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e22Test82 : p37_e22Keys82.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e22Test84 : p37_e22Keys84.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e22Test86 : p37_e22Keys86.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e22Test88 : p37_e22Keys88.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e22Test90 : p37_e22Keys90.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e22Test92 : p37_e22Keys92.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e22Test94 : p37_e22Keys94.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e22Test96 : p37_e22Keys96.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e22Test98 : p37_e22Keys98.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e22Test100 : p37_e22Keys100.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e22Test102 : p37_e22Keys102.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e22Test104 : p37_e22Keys104.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e22Test106 : p37_e22Keys106.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e22Test108 : p37_e22Keys108.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e22Test110 : p37_e22Keys110.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e22Test112 : p37_e22Keys112.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e22Test114 : p37_e22Keys114.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e22Test116 : p37_e22Keys116.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e22Test118 : p37_e22Keys118.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e22Test120 : p37_e22Keys120.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e22Test122 : p37_e22Keys122.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e22Test124 : p37_e22Keys124.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e22Test126 : p37_e22Keys126.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e22Test128 : p37_e22Keys128.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e22Test130 : p37_e22Keys130.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e22Test132 : p37_e22Keys132.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e22Test134 : p37_e22Keys134.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e22Test136 : p37_e22Keys136.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e22Test138 : p37_e22Keys138.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e22Test140 : p37_e22Keys140.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e22Test142 : p37_e22Keys142.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e22Test144 : p37_e22Keys144.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e22Test146 : p37_e22Keys146.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e22Test148 : p37_e22Keys148.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e22Test150 : p37_e22Keys150.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e22Test152 : p37_e22Keys152.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e22Test154 : p37_e22Keys154.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e22Test156 : p37_e22Keys156.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e22Test158 : p37_e22Keys158.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel
private def p37_e22Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e22Test160 : p37_e22Keys160.all (acrossTest p37_e22 p37_e22Root) = true := by decide +kernel

theorem p37_e22_checked : AcrossChecked p37_e22 p37_e22Root := by
  apply across_of_test
  rw [show groups = p37_e22Keys0 ++ p37_e22Keys2 ++ p37_e22Keys4 ++ p37_e22Keys6 ++ p37_e22Keys8 ++ p37_e22Keys10 ++ p37_e22Keys12 ++ p37_e22Keys14 ++ p37_e22Keys16 ++ p37_e22Keys18 ++ p37_e22Keys20 ++ p37_e22Keys22 ++ p37_e22Keys24 ++ p37_e22Keys26 ++ p37_e22Keys28 ++ p37_e22Keys30 ++ p37_e22Keys32 ++ p37_e22Keys34 ++ p37_e22Keys36 ++ p37_e22Keys38 ++ p37_e22Keys40 ++ p37_e22Keys42 ++ p37_e22Keys44 ++ p37_e22Keys46 ++ p37_e22Keys48 ++ p37_e22Keys50 ++ p37_e22Keys52 ++ p37_e22Keys54 ++ p37_e22Keys56 ++ p37_e22Keys58 ++ p37_e22Keys60 ++ p37_e22Keys62 ++ p37_e22Keys64 ++ p37_e22Keys66 ++ p37_e22Keys68 ++ p37_e22Keys70 ++ p37_e22Keys72 ++ p37_e22Keys74 ++ p37_e22Keys76 ++ p37_e22Keys78 ++ p37_e22Keys80 ++ p37_e22Keys82 ++ p37_e22Keys84 ++ p37_e22Keys86 ++ p37_e22Keys88 ++ p37_e22Keys90 ++ p37_e22Keys92 ++ p37_e22Keys94 ++ p37_e22Keys96 ++ p37_e22Keys98 ++ p37_e22Keys100 ++ p37_e22Keys102 ++ p37_e22Keys104 ++ p37_e22Keys106 ++ p37_e22Keys108 ++ p37_e22Keys110 ++ p37_e22Keys112 ++ p37_e22Keys114 ++ p37_e22Keys116 ++ p37_e22Keys118 ++ p37_e22Keys120 ++ p37_e22Keys122 ++ p37_e22Keys124 ++ p37_e22Keys126 ++ p37_e22Keys128 ++ p37_e22Keys130 ++ p37_e22Keys132 ++ p37_e22Keys134 ++ p37_e22Keys136 ++ p37_e22Keys138 ++ p37_e22Keys140 ++ p37_e22Keys142 ++ p37_e22Keys144 ++ p37_e22Keys146 ++ p37_e22Keys148 ++ p37_e22Keys150 ++ p37_e22Keys152 ++ p37_e22Keys154 ++ p37_e22Keys156 ++ p37_e22Keys158 ++ p37_e22Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e22Test0, p37_e22Test2, p37_e22Test4, p37_e22Test6, p37_e22Test8, p37_e22Test10, p37_e22Test12, p37_e22Test14, p37_e22Test16, p37_e22Test18, p37_e22Test20, p37_e22Test22, p37_e22Test24, p37_e22Test26, p37_e22Test28, p37_e22Test30, p37_e22Test32, p37_e22Test34, p37_e22Test36, p37_e22Test38, p37_e22Test40, p37_e22Test42, p37_e22Test44, p37_e22Test46, p37_e22Test48, p37_e22Test50, p37_e22Test52, p37_e22Test54, p37_e22Test56, p37_e22Test58, p37_e22Test60, p37_e22Test62, p37_e22Test64, p37_e22Test66, p37_e22Test68, p37_e22Test70, p37_e22Test72, p37_e22Test74, p37_e22Test76, p37_e22Test78, p37_e22Test80, p37_e22Test82, p37_e22Test84, p37_e22Test86, p37_e22Test88, p37_e22Test90, p37_e22Test92, p37_e22Test94, p37_e22Test96, p37_e22Test98, p37_e22Test100, p37_e22Test102, p37_e22Test104, p37_e22Test106, p37_e22Test108, p37_e22Test110, p37_e22Test112, p37_e22Test114, p37_e22Test116, p37_e22Test118, p37_e22Test120, p37_e22Test122, p37_e22Test124, p37_e22Test126, p37_e22Test128, p37_e22Test130, p37_e22Test132, p37_e22Test134, p37_e22Test136, p37_e22Test138, p37_e22Test140, p37_e22Test142, p37_e22Test144, p37_e22Test146, p37_e22Test148, p37_e22Test150, p37_e22Test152, p37_e22Test154, p37_e22Test156, p37_e22Test158, p37_e22Test160]

end Erdos151.Order67.Master
