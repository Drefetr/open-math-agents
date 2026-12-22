import order67_lean.master.SevenCheck

/-! Integer prices for H = 34 at 32 ≤ E ≤ 38. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_clean32Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-943697365423,0,55038504754,0,481436642764,0,0,[(10,344631375324)],[]⟩
 else ⟨0,0,0,0,387462687730,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,55038504754,0,59072843870,0,0,[(10,155891902239)],[]⟩
 else (if j < 57 then ⟨0,0,-1053774374931,0,55038504754,0,503508434561,0,0,[],[]⟩
 else ⟨-2097407892388,0,0,0,325890764566,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-110077009507,0,55038504754,0,78984996358,0,0,[(9,151746776085)],[]⟩
 else ⟨0,-6776845814984,-943697365423,0,55038504754,0,490563817285,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-7218497450988,0,24306912890,77466627053,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-6776845814984,0,0,55038504754,0,57515091504,0,0,[(9,150909609077)],[]⟩
 else ⟨-110077009507,0,-1163851384438,0,55038504754,0,523365900295,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-318307567836,0,0,0,89743597808,0,0,0,0,[],[]⟩
 else ⟨-110077009507,0,-220154019015,0,55038504754,0,104176767791,0,0,[(8,140306317045)],[]⟩)
 else (if j < 117 then ⟨0,-7012825084030,-1053774374931,0,55038504754,0,507067264986,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-6990499607633,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨0,-7012825084030,-110077009507,0,55038504754,0,77080369059,0,0,[(8,155710063791)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-6666768805477,-943697365423,0,55038504754,0,497189136757,0,0,[],[]⟩
 else ⟨0,-7229770194537,0,24541761714,78171173525,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-6666768805477,0,0,55038504754,0,56578004625,0,0,[(8,171113810537)],[]⟩
 else (if j < 169 then ⟨-220154019015,0,-1273928393945,0,55038504754,0,537030399935,0,0,[],[]⟩
 else ⟨-428384577343,0,0,23136728703,66606869105,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-220154019015,0,-330231028522,0,55038504754,0,132392366136,0,0,[(7,116908811093)],[]⟩
 else ⟨-110077009507,-7431822581663,-1163851384438,0,55038504754,0,512970120408,0,0,[],[]⟩)
 else (if j < 174 then ⟨-110077009507,-7431822581663,0,0,55038504754,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-110077009507,-7431822581663,-220154019015,0,55038504754,0,95424799564,0,0,[(7,134513093089)],[]⟩
 else ⟨0,-6990499607633,-1053774374931,0,55038504754,0,500218039699,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-6990499607633,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨0,-6990499607633,-110077009507,0,55038504754,0,69765431809,0,0,[(7,152117375084)],[]⟩)
 else (if j < 181 then ⟨0,-6556691795969,-943697365423,0,55038504754,0,498398399688,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-7226012613354,0,24776610538,76996929405,0,0,0,0,[],[]⟩
 else ⟨0,-6556691795969,0,0,55038504754,0,55038504754,0,0,[(7,153386195827)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-330231028522,0,-1384005403453,0,55038504754,0,536257381951,0,0,[],[]⟩
 else ⟨-538461586851,0,0,23136728703,66606869105,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-330231028522,0,-440308038029,0,55038504754,0,185500070903,0,0,[(7,73084183714)],[]⟩
 else (if j < 229 then ⟨-220154019015,-7841156820458,-1273928393945,0,55038504754,0,500629686280,0,0,[],[]⟩
 else ⟨-428384577343,-8182290325226,0,14308490851,75435106958,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-220154019015,-7841156820458,-330231028522,0,55038504754,0,130652088548,0,0,[(6,106250465486)],[]⟩
 else ⟨-110077009507,-7431822581663,-1163851384438,0,55038504754,0,478361000577,0,0,[],[]⟩)
 else (if j < 234 then ⟨-110077009507,-7431822581663,0,0,55038504754,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-110077009507,-7431822581663,-220154019015,0,55038504754,0,89770343888,0,0,[(6,126788794481)],[]⟩
 else ⟨0,-6990499607633,-1053774374931,0,55038504754,0,471537546706,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-10260525761297,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨0,-6990499607633,-110077009507,0,55038504754,0,65035887053,0,0,[(6,147327123476)],[]⟩)
 else (if j < 241 then ⟨0,-6556691795969,-943697365423,0,55038504754,0,478810425000,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-8593176240208,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨0,-6556691795969,0,0,55038504754,0,55038504754,0,0,[(6,153386195827)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-509718224139,0,-1494082412960,0,55038504754,0,493141300379,0,0,[],[]⟩
 else ⟨-2765564119027,0,0,0,55038504754,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-376504485928,-8258006221619,-1384005403453,0,55038504754,0,443738674154,0,0,[],[]⟩
 else (if j < 288 then ⟨-2346264516324,-8201890206781,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨-243290747718,-7824198409955,-1273928393945,0,55038504754,0,412488640486,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1921963089407,-7798093340399,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨-110077009507,-7431822581663,-1163851384438,0,55038504754,0,395735436135,0,0,[],[]⟩)
 else (if j < 294 then ⟨-1428867940486,-7431822581663,0,0,55038504754,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-110077009507,-7431822581663,-220154019015,0,55038504754,0,74946946511,757587191494,0,[(10,133477754069)],[]⟩
 else ⟨0,-6990499607633,-1053774374931,0,55038504754,0,399775644560,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-998332872371,-6990499607633,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨0,-6990499607633,-110077009507,0,55038504754,0,55038504754,920317174960,0,[(10,153386195827)],[]⟩)
 else (if j < 301 then ⟨0,-7868853666571,-943697365423,0,55038504754,0,229701346051,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-6556691795969,0,0,55038504754,0,0,0,0,[],[]⟩
 else ⟨0,-6556691795969,0,0,55038504754,0,55158691659,1029192315409,0,[(10,153266008921)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4338909143790,0,-3971720183055,208424700580,0,0,1090128916716,0,0,[],[]⟩
 else ⟨5846975775550,0,0,19916371610,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3568370077239,-6813029861114,-3861643173548,208424700580,0,55038504754,854721083326,0,0,[],[]⟩
 else (if j < 344 then ⟨556813027887,-1895307557222,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨3678447086746,-6403692429969,-3751566164041,208424700580,0,55038504754,681610621575,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨5125690672374,-4982649806560,0,0,117989634523,55038504754,0,0,0,[],[]⟩
 else ⟨3788524096253,-5994354998825,-3641489154533,208424700580,0,55038504754,533950673370,0,0,[],[]⟩)
 else (if j < 352 then ⟨5235767681881,-2749585726404,0,0,117989634523,55038504754,0,0,0,[],[]⟩
 else (if j < 353 then ⟨4194152796446,-4911045194292,-3235860454341,171480739245,36943961336,55038504754,448459396873,0,0,[],[]⟩
 else ⟨5266179204947,-4279418047600,0,19916371610,0,55038504754,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨4952640180961,-3100698506077,-2564248609688,90429442369,116653491738,55038504754,466198400118,0,0,[(4,483139075939)],[]⟩
 else ⟨5376256214455,-2741252089840,0,19916371610,0,55038504754,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-2085639714213,-2332534779579,60020237218,116653491738,55038504754,405123530872,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-1673782448164,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨4228832134283,0,-4081797192563,208424700580,0,0,1553025109341,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5736898766043,0,0,19916371610,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨3458293067731,-7112290282751,-3971720183055,208424700580,0,55038504754,1139550891245,0,0,[],[]⟩
 else ⟨1899555474899,-2344477731587,0,19916371610,0,55038504754,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨3568370077239,-6702952851607,-3861643173548,208424700580,0,55038504754,874561235361,0,0,[],[]⟩
 else (if j < 404 then ⟨4902556736210,-2078960478405,0,28264231664,0,55038504754,0,0,0,[],[]⟩
 else ⟨3678447086746,-6293615420462,-3751566164041,208424700580,0,55038504754,647747349794,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨5046025185933,-6004208844801,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨4732486161947,-3604074297327,-2784402628703,90429442369,116653491738,55038504754,654404679264,0,0,[],[]⟩)
 else (if j < 412 then ⟨5156102195440,-4147246599002,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else (if j < 413 then ⟨4842563171454,-3336677775123,-2674325619196,90429442369,116653491738,55038504754,560676094826,0,0,[],[]⟩
 else ⟨5266179204947,-2730267595900,0,19916371610,0,55038504754,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5269684502888,-2290587696626,-2572299208528,46559299502,161865401078,55038504754,506111426655,0,0,[(2,2900196775)],[]⟩
 else ⟨5376256214455,-1713898300512,0,19916371610,0,55038504754,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1650092034627,-2282462368797,47502134523,104135389043,55038504754,417619227446,0,0,[(2,90838208209)],[]⟩
 else (if j < 452 then ⟨0,-660569280023,0,0,19916371610,55038504754,0,0,0,[],[]⟩
 else ⟨4732845588369,-6025513705651,-3577783738476,145423018820,0,0,1332128629338,0,0,[(10,7114784231)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨2861042325637,-2810343626060,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨4616808744564,-6237989371116,-3693820582281,173687250484,0,0,1030379034654,0,0,[(10,8132088962)],[]⟩)
 else (if j < 460 then ⟨4033562695955,-2344477731587,0,19916371610,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨3620155824700,-6450465036581,-3809857426087,201951482148,6473218433,55038504754,819340271179,0,0,[(11,29508581165)],[]⟩
 else ⟨4935948176425,-4925389712402,0,19916371610,0,55038504754,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨4264172861201,-4572792531203,-3165840389585,135208978773,73215721807,55038504754,795407813709,0,0,[(10,84827938703)],[]⟩
 else ⟨5046025185933,-3490304863263,0,19916371610,0,55038504754,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨4732486161947,-3493997287820,-2784402628703,90429442369,116653491738,55038504754,725817221336,0,0,[],[]⟩
 else (if j < 472 then ⟨5156102195440,-2588423149976,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨5125690672374,-2589563888546,-2674325619196,55038504754,152044429353,55038504754,671216638641,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨5266179204947,-1734476337949,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨5277735101727,-1798647777579,-2564248609688,9446421727,197636512380,55038504754,534889987509,0,0,[(10,142278958400)],[]⟩)
 else (if j < 480 then ⟨5376256214455,-1054854674531,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-1265283323017,-2332534779579,0,176673728957,55038504754,444355021188,0,0,[(5,306590698461)],[]⟩
 else ⟨0,-253530420656,0,0,19916371610,55038504754,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2716130282114,-3053001435349,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5896229738925,-2332350707412,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2306792850969,-2942924425842,0,0,0,208424700580,0,0,[],[]⟩
 else (if j < 520 then ⟨3999517079212,-2344477731587,0,19916371610,0,55038504754,0,0,0,[],[]⟩
 else ⟨0,-1897455419825,-2832847416334,0,0,0,208424700580,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5015613662866,-2554654010783,0,0,0,55038504754,0,0,0,[],[]⟩
 else ⟨0,-1579107632231,-2722770406827,0,0,0,208424700580,0,0,[],[]⟩)
 else (if j < 528 then ⟨5125690672374,-1911200174507,0,0,0,55038504754,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1260759844638,-2612693397319,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5235767681881,-1448205280487,0,0,0,55038504754,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-942412057044,-2502616387812,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5345844691389,-870044067757,0,0,0,55038504754,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-691360047537,-2392539378305,0,0,0,208424700580,0,0,[],[]⟩
 else (if j < 540 then ⟨4244570095073,-251052009507,0,0,0,55038504754,0,0,0,[],[]⟩
 else ⟨0,-440308038029,-2282462368797,0,0,0,208424700580,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,55038504754,0,0,0,[],[]⟩
 else ⟨5637355685186,-2332350707412,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2196715841462,-2942924425842,0,0,0,208424700580,0,0,[],[]⟩
 else (if j < 580 then ⟨6006306748433,-1866484812940,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-1787378410317,-2832847416334,0,0,0,208424700580,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6116383757940,-1457147381795,0,0,113931910241,0,0,0,0,[],[]⟩
 else ⟨0,-1469030622724,-2722770406827,0,0,0,208424700580,0,0,[],[]⟩)
 else (if j < 588 then ⟨5125690672374,-1138799594202,0,0,42774793292,55038504754,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1150682835130,-2612693397319,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5235767681881,-820451806608,0,0,11476548167,55038504754,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-832335047537,-2502616387812,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5345844691389,-502104019015,0,0,26588486576,55038504754,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-581283038029,-2392539378305,0,0,0,208424700580,0,0,[],[]⟩
 else (if j < 600 then ⟨5455921700896,-251052009507,0,0,54260728703,55038504754,0,0,0,[],[]⟩
 else ⟨0,-330231028522,-2282462368797,0,0,0,208424700580,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,70487500000,55038504754,0,0,0,[],[]⟩
 else ⟨6203252103733,-2843449805855,0,52969427114,0,0,0,0,0,[],[⟨1,2,122,103450128702⟩]⟩)
 else (if j < 641 then ⟨0,-1677301400810,-2832847416334,0,0,0,208424700580,0,0,[],[]⟩
 else (if j < 644 then ⟨6701223821709,-1219720777735,0,469697648,0,0,0,0,0,[],[⟨1,2,122,98099607492⟩]⟩
 else ⟨0,-1358953613217,-2722770406827,0,0,0,208424700580,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨6421817317639,-1041901601021,0,0,0,0,0,0,0,[],[⟨2,1,286,65118850064⟩]⟩
 else ⟨0,-1040605825623,-2612693397319,0,0,0,208424700580,0,0,[],[]⟩)
 else (if j < 652 then ⟨5919234709086,-781426200766,0,0,0,28495796189,0,0,0,[],[⟨2,1,286,50870951969⟩]⟩
 else (if j < 653 then ⟨0,-722258038029,-2502616387812,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5472690284363,-593832767420,0,0,0,55038504754,0,0,0,[],[⟨2,1,286,42281864325⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-471206028522,-2392539378305,0,0,0,208424700580,0,0,[],[]⟩
 else ⟨5580255648037,-309691939659,0,0,0,55038504754,0,0,0,[],[⟨2,1,286,41444649047⟩]⟩)
 else (if j < 661 then ⟨0,-220154019015,-2282462368797,0,0,0,208424700580,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-134591556172,0,0,0,55038504754,0,0,0,[],[⟨2,1,286,22857745988⟩,⟨1,1,136,58419897068⟩]⟩
 else ⟨6446498289207,-1362540636067,0,0,0,0,0,0,0,[],[⟨1,2,156,75079646524⟩,⟨1,1,162,61174417083⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨6566798508732,-1069586088818,0,0,0,0,0,0,0,[],[⟨1,2,156,40228190723⟩,⟨1,1,162,93470070379⟩]⟩
 else ⟨6600473738184,-795268444664,0,0,0,0,0,0,0,[],[⟨1,1,162,131967980615⟩]⟩)
 else (if j < 717 then ⟨5503164204086,-534793044409,0,0,0,55038504754,0,0,0,[],[⟨1,1,162,78659756349⟩]⟩
 else (if j < 721 then ⟨5557620153576,-406449172247,0,0,41715795013,55038504754,0,0,0,[],[⟨1,1,162,50849226340⟩]⟩
 else ⟨0,-589539773927,0,0,149630210819,55038504754,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6282795047400,-1336982611022,0,0,0,0,0,0,0,[],[⟨1,2,186,133698261102⟩]⟩
 else (if j < 769 then ⟨6297264917137,-1547621787669,0,0,0,0,0,0,0,[],[⟨1,2,186,181501830987⟩]⟩
 else ⟨6287076901512,-1548655648031,0,0,0,0,0,0,0,[],[⟨1,2,186,208344869244⟩]⟩))
 else (if j < 777 then ⟨6476625731743,-1216794765300,0,0,0,0,0,0,0,[],[⟨1,2,186,201898433191⟩]⟩
 else (if j < 781 then ⟨6404195839678,-745658931144,0,0,0,11162738198,0,0,0,[],[⟨1,2,186,170361763798⟩]⟩
 else ⟨0,-928710553896,0,0,0,20301054657,0,0,0,[],[⟨1,2,186,212631892579⟩]⟩))))))))

def p34_clean32 : Book := ⟨34,true,false,42116482627485,-52694925531273,6033165927206,-943697365423,3480000000,309357804099272,55038504754,19916371610,⟨54,24,10,1,0,0,0,40⟩,p34_clean32Rates⟩
def p34_clean32Root : AcrossRates := ⟨8000000000,47134108806,2450973657928,-774437222702,-2813084019743,4392302631094,1,38⟩

theorem p34_clean32_upper : weightedUpper p34_clean32 = -14008870872853 := by decide +kernel

theorem p34_clean32_private : PrivOK p34_clean32 := by
  have a : groups.all (fun p => (p34_clean32.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_clean32Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_clean32Test0 : p34_clean32Keys0.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_clean32Test2 : p34_clean32Keys2.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_clean32Test4 : p34_clean32Keys4.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_clean32Test6 : p34_clean32Keys6.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_clean32Test8 : p34_clean32Keys8.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_clean32Test10 : p34_clean32Keys10.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_clean32Test12 : p34_clean32Keys12.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_clean32Test14 : p34_clean32Keys14.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_clean32Test16 : p34_clean32Keys16.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_clean32Test18 : p34_clean32Keys18.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_clean32Test20 : p34_clean32Keys20.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_clean32Test22 : p34_clean32Keys22.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_clean32Test24 : p34_clean32Keys24.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_clean32Test26 : p34_clean32Keys26.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_clean32Test28 : p34_clean32Keys28.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_clean32Test30 : p34_clean32Keys30.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_clean32Test32 : p34_clean32Keys32.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_clean32Test34 : p34_clean32Keys34.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_clean32Test36 : p34_clean32Keys36.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_clean32Test38 : p34_clean32Keys38.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_clean32Test40 : p34_clean32Keys40.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_clean32Test42 : p34_clean32Keys42.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_clean32Test44 : p34_clean32Keys44.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_clean32Test46 : p34_clean32Keys46.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_clean32Test48 : p34_clean32Keys48.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_clean32Test50 : p34_clean32Keys50.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_clean32Test52 : p34_clean32Keys52.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_clean32Test54 : p34_clean32Keys54.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_clean32Test56 : p34_clean32Keys56.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_clean32Test58 : p34_clean32Keys58.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_clean32Test60 : p34_clean32Keys60.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_clean32Test62 : p34_clean32Keys62.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_clean32Test64 : p34_clean32Keys64.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_clean32Test66 : p34_clean32Keys66.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_clean32Test68 : p34_clean32Keys68.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_clean32Test70 : p34_clean32Keys70.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_clean32Test72 : p34_clean32Keys72.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_clean32Test74 : p34_clean32Keys74.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_clean32Test76 : p34_clean32Keys76.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_clean32Test78 : p34_clean32Keys78.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_clean32Test80 : p34_clean32Keys80.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_clean32Test82 : p34_clean32Keys82.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_clean32Test84 : p34_clean32Keys84.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_clean32Test86 : p34_clean32Keys86.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_clean32Test88 : p34_clean32Keys88.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_clean32Test90 : p34_clean32Keys90.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_clean32Test92 : p34_clean32Keys92.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_clean32Test94 : p34_clean32Keys94.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_clean32Test96 : p34_clean32Keys96.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_clean32Test98 : p34_clean32Keys98.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_clean32Test100 : p34_clean32Keys100.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_clean32Test102 : p34_clean32Keys102.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_clean32Test104 : p34_clean32Keys104.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_clean32Test106 : p34_clean32Keys106.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_clean32Test108 : p34_clean32Keys108.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_clean32Test110 : p34_clean32Keys110.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_clean32Test112 : p34_clean32Keys112.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_clean32Test114 : p34_clean32Keys114.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_clean32Test116 : p34_clean32Keys116.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_clean32Test118 : p34_clean32Keys118.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_clean32Test120 : p34_clean32Keys120.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_clean32Test122 : p34_clean32Keys122.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_clean32Test124 : p34_clean32Keys124.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_clean32Test126 : p34_clean32Keys126.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_clean32Test128 : p34_clean32Keys128.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_clean32Test130 : p34_clean32Keys130.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_clean32Test132 : p34_clean32Keys132.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_clean32Test134 : p34_clean32Keys134.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_clean32Test136 : p34_clean32Keys136.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_clean32Test138 : p34_clean32Keys138.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_clean32Test140 : p34_clean32Keys140.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_clean32Test142 : p34_clean32Keys142.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_clean32Test144 : p34_clean32Keys144.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_clean32Test146 : p34_clean32Keys146.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_clean32Test148 : p34_clean32Keys148.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_clean32Test150 : p34_clean32Keys150.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_clean32Test152 : p34_clean32Keys152.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_clean32Test154 : p34_clean32Keys154.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_clean32Test156 : p34_clean32Keys156.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_clean32Test158 : p34_clean32Keys158.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel
private def p34_clean32Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_clean32Test160 : p34_clean32Keys160.all (sevenTest true p34_clean32 p34_clean32Root) = true := by decide +kernel

theorem p34_clean32_checked : SevenChecked true p34_clean32 p34_clean32Root := by
  apply seven_of_test
  rw [show groups = p34_clean32Keys0 ++ p34_clean32Keys2 ++ p34_clean32Keys4 ++ p34_clean32Keys6 ++ p34_clean32Keys8 ++ p34_clean32Keys10 ++ p34_clean32Keys12 ++ p34_clean32Keys14 ++ p34_clean32Keys16 ++ p34_clean32Keys18 ++ p34_clean32Keys20 ++ p34_clean32Keys22 ++ p34_clean32Keys24 ++ p34_clean32Keys26 ++ p34_clean32Keys28 ++ p34_clean32Keys30 ++ p34_clean32Keys32 ++ p34_clean32Keys34 ++ p34_clean32Keys36 ++ p34_clean32Keys38 ++ p34_clean32Keys40 ++ p34_clean32Keys42 ++ p34_clean32Keys44 ++ p34_clean32Keys46 ++ p34_clean32Keys48 ++ p34_clean32Keys50 ++ p34_clean32Keys52 ++ p34_clean32Keys54 ++ p34_clean32Keys56 ++ p34_clean32Keys58 ++ p34_clean32Keys60 ++ p34_clean32Keys62 ++ p34_clean32Keys64 ++ p34_clean32Keys66 ++ p34_clean32Keys68 ++ p34_clean32Keys70 ++ p34_clean32Keys72 ++ p34_clean32Keys74 ++ p34_clean32Keys76 ++ p34_clean32Keys78 ++ p34_clean32Keys80 ++ p34_clean32Keys82 ++ p34_clean32Keys84 ++ p34_clean32Keys86 ++ p34_clean32Keys88 ++ p34_clean32Keys90 ++ p34_clean32Keys92 ++ p34_clean32Keys94 ++ p34_clean32Keys96 ++ p34_clean32Keys98 ++ p34_clean32Keys100 ++ p34_clean32Keys102 ++ p34_clean32Keys104 ++ p34_clean32Keys106 ++ p34_clean32Keys108 ++ p34_clean32Keys110 ++ p34_clean32Keys112 ++ p34_clean32Keys114 ++ p34_clean32Keys116 ++ p34_clean32Keys118 ++ p34_clean32Keys120 ++ p34_clean32Keys122 ++ p34_clean32Keys124 ++ p34_clean32Keys126 ++ p34_clean32Keys128 ++ p34_clean32Keys130 ++ p34_clean32Keys132 ++ p34_clean32Keys134 ++ p34_clean32Keys136 ++ p34_clean32Keys138 ++ p34_clean32Keys140 ++ p34_clean32Keys142 ++ p34_clean32Keys144 ++ p34_clean32Keys146 ++ p34_clean32Keys148 ++ p34_clean32Keys150 ++ p34_clean32Keys152 ++ p34_clean32Keys154 ++ p34_clean32Keys156 ++ p34_clean32Keys158 ++ p34_clean32Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_clean32Test0, p34_clean32Test2, p34_clean32Test4, p34_clean32Test6, p34_clean32Test8, p34_clean32Test10, p34_clean32Test12, p34_clean32Test14, p34_clean32Test16, p34_clean32Test18, p34_clean32Test20, p34_clean32Test22, p34_clean32Test24, p34_clean32Test26, p34_clean32Test28, p34_clean32Test30, p34_clean32Test32, p34_clean32Test34, p34_clean32Test36, p34_clean32Test38, p34_clean32Test40, p34_clean32Test42, p34_clean32Test44, p34_clean32Test46, p34_clean32Test48, p34_clean32Test50, p34_clean32Test52, p34_clean32Test54, p34_clean32Test56, p34_clean32Test58, p34_clean32Test60, p34_clean32Test62, p34_clean32Test64, p34_clean32Test66, p34_clean32Test68, p34_clean32Test70, p34_clean32Test72, p34_clean32Test74, p34_clean32Test76, p34_clean32Test78, p34_clean32Test80, p34_clean32Test82, p34_clean32Test84, p34_clean32Test86, p34_clean32Test88, p34_clean32Test90, p34_clean32Test92, p34_clean32Test94, p34_clean32Test96, p34_clean32Test98, p34_clean32Test100, p34_clean32Test102, p34_clean32Test104, p34_clean32Test106, p34_clean32Test108, p34_clean32Test110, p34_clean32Test112, p34_clean32Test114, p34_clean32Test116, p34_clean32Test118, p34_clean32Test120, p34_clean32Test122, p34_clean32Test124, p34_clean32Test126, p34_clean32Test128, p34_clean32Test130, p34_clean32Test132, p34_clean32Test134, p34_clean32Test136, p34_clean32Test138, p34_clean32Test140, p34_clean32Test142, p34_clean32Test144, p34_clean32Test146, p34_clean32Test148, p34_clean32Test150, p34_clean32Test152, p34_clean32Test154, p34_clean32Test156, p34_clean32Test158, p34_clean32Test160]

end Erdos151.Order67.Master
