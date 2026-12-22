import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 32 ≤ E ≤ 40. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_clean32Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-267787520097,0,51720016692,0,505009009335,0,0,[],[]⟩
 else ⟨0,0,0,0,378973986530,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,51720016692,0,57630260632,0,0,[(10,149319408930)],[]⟩
 else (if j < 57 then ⟨0,0,-371227553481,0,51720016692,0,519949814063,0,0,[],[]⟩
 else ⟨-187969640958,0,0,0,98712426932,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-103440033384,0,51720016692,0,61152682933,0,0,[(9,145796986629)],[]⟩
 else ⟨0,-6759471288984,-267787520097,0,51720016692,0,515795350052,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-6552591222215,0,0,51720016692,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-6759471288984,0,0,51720016692,0,55410599597,0,0,[(9,151539069965)],[]⟩
 else ⟨-103440033384,0,-474667586866,0,51720016692,0,528678131312,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-103440033384,0,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨-103440033384,0,-206880066769,0,51720016692,0,104200014013,0,0,[(8,141219035949)],[]⟩)
 else (if j < 117 then ⟨0,-7012821209949,-371227553481,0,51720016692,0,522935637830,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-7012821209949,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨0,-7012821209949,-103440033384,0,51720016692,0,75242854033,0,0,[(8,159590246619)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-6656031255599,-267787520097,0,51720016692,0,524070773846,0,0,[],[]⟩
 else ⟨0,-6552591222215,0,0,51720016692,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-6656031255599,0,0,51720016692,0,53349205430,0,0,[(8,177961457289)],[]⟩
 else (if j < 169 then ⟨-206880066769,0,-578107620250,0,51720016692,0,524729890625,0,0,[],[]⟩
 else ⟨-394849707727,0,0,0,98712426932,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-206880066769,0,-310320100153,0,51720016692,0,135022010900,0,0,[(7,71927658661)],[]⟩
 else ⟨-103440033384,-7473051197683,-474667586866,0,51720016692,0,513242899642,0,0,[],[]⟩)
 else (if j < 174 then ⟨-103440033384,-7473051197683,0,0,51720016692,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-103440033384,-7473051197683,-206880066769,0,51720016692,0,95095014353,0,0,[(7,156328768698)],[]⟩
 else ⟨0,-7012821209949,-371227553481,0,51720016692,0,206949669562,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-7012821209949,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨0,-7012821209949,-197086030931,0,51720016692,0,51720016692,0,0,[(7,155229652870)],[]⟩)
 else (if j < 181 then ⟨0,-6552591222215,-267787520097,0,51720016692,0,206949669562,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-6641177601796,0,0,62793314140,0,0,0,0,[],[]⟩
 else ⟨0,-6552591222215,0,0,51720016692,0,51720016692,0,0,[(7,155229652870)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-404304920632,0,-681547653634,0,51720016692,0,487219774204,0,0,[(10,124812352695)],[]⟩
 else ⟨-874229023028,0,0,0,145704837171,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-404304920632,0,-413760133537,0,51720016692,0,184452295209,0,0,[(6,118758081126)],[]⟩
 else (if j < 229 then ⟨-206880066769,-7766474360964,-578107620250,0,51720016692,0,51720016692,0,0,[(1,437898643703),(4,245105408683)],[]⟩
 else ⟨-206880066769,-7753360619906,0,0,51720016692,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-206880066769,-7766474360964,-310320100153,0,51720016692,0,136596303372,0,0,[(6,147124206373)],[]⟩
 else ⟨-103440033384,-7473051197683,-474667586866,0,51720016692,0,470295869071,0,0,[],[]⟩)
 else (if j < 234 then ⟨-103440033384,-7473051197683,0,0,51720016692,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-103440033384,-7473051197683,-206880066769,0,51720016692,0,89195470123,0,0,[(6,117754199439)],[]⟩
 else ⟨0,-7012821209949,-371227553481,0,51720016692,0,51720016692,0,0,[(9,155229652870)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-7012821209949,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨0,-7012821209949,-103440033384,0,51720016692,0,62167062627,0,0,[(6,200970026589)],[]⟩)
 else (if j < 241 then ⟨0,-6552591222215,-267787520097,0,51720016692,0,508641102044,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-6552591222215,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨0,-6552591222215,0,0,51720016692,0,51720016692,0,0,[(6,223495479331)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-601729774496,0,-784987687019,0,51720016692,0,51720016692,0,0,[(1,407652214243),(4,132503001742)],[]⟩
 else ⟨-1872919950935,0,0,182394977175,51720016692,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-404304920632,-8180373700088,-681547653634,0,51720016692,0,374550093427,0,0,[],[]⟩
 else (if j < 288 then ⟨-404304920632,-8046398123542,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨-206880066769,-7753360619906,-578107620250,0,51720016692,0,376239019335,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1056407019141,-7753360619906,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨-103440033384,-7473051197683,-474667586866,0,51720016692,0,373430764001,0,0,[],[]⟩)
 else (if j < 294 then ⟨-468229987734,-7473051197683,0,0,51720016692,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-103440033384,-7473051197683,-206880066769,0,51720016692,0,73984390926,335388769473,0,[(10,132965278636)],[]⟩
 else ⟨0,-7012821209949,-371227553481,0,51720016692,0,402664303953,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-7012821209949,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨0,-7012821209949,-103440033384,0,51720016692,0,51720016692,396495051160,0,[(10,155229652870)],[]⟩)
 else (if j < 301 then ⟨0,-6552591222215,-267787520097,0,51720016692,0,453356076514,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-6552591222215,0,0,51720016692,0,0,0,0,[],[]⟩
 else ⟨0,-6552591222215,0,0,51720016692,0,52255014606,247333064732,0,[(10,154694654956)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5991097865503,0,-2176141125359,5536648724,137393664001,0,666371476691,0,0,[],[]⟩
 else ⟨5796914564855,0,0,0,216535423971,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5021711972515,-2681063690567,-2084518060878,20679695580,113555455170,51720016692,551353626750,0,0,[],[]⟩
 else (if j < 344 then ⟨6138831088678,-1408486115151,0,0,140848611515,0,0,0,0,[],[]⟩
 else ⟨5131390256093,-2495402445656,-2092777752448,19120133032,145795093514,51720016692,515047959033,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨5676389071499,-1736511690357,0,0,173526788811,28294102528,0,0,0,[],[]⟩
 else ⟨5211273457608,-2291430212717,-1938659901652,25009340999,132488747016,51720016692,478816670187,0,0,[],[]⟩)
 else (if j < 352 then ⟨5256771338510,-1493252741153,0,0,153944702029,51720016692,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5291274200445,-2240258396917,-2073882175346,30869163636,157544124118,51720016692,444576544663,0,0,[(10,154046101691)],[]⟩
 else ⟨5414750854987,-1139578466470,0,0,126674960483,51720016692,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5435472106052,-1576397218605,-1723120544045,20679695580,136818392435,51720016692,431106035354,0,0,[(10,177189888986)],[]⟩
 else ⟨5518190888372,-533456111080,0,0,114304483628,51720016692,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1227648940013,-1567317893956,20679695580,119296374920,51720016692,407904123212,0,0,[(11,182111555768)],[]⟩
 else (if j < 392 then ⟨0,-106630654977,0,0,99791660321,51720016692,0,0,0,[],[]⟩
 else ⟨5797734055652,0,-2331943775449,16777120782,139243846119,0,1015448590177,0,0,[(3,234875207768)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5524175998062,0,0,0,229324267113,8373473534,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5530395336244,-2760575918365,-2331953498641,0,168952186474,25249785952,696888920555,0,0,[(10,102191846995)],[]⟩
 else ⟨6008815141419,-1797907905510,0,1107329745,132967671750,1107329745,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5997027461844,-2391049619677,-2111402833400,17725453354,134880294727,0,51720016692,0,0,[(1,1034613847365)],[]⟩
 else (if j < 404 then ⟨6138831088678,-1801211222024,0,0,180121122202,0,0,0,0,[],[]⟩
 else ⟨5171821075137,-2622068495517,-2429053296577,24402124693,182547544869,43443132013,51720016692,0,0,[(1,848841448315),(6,70390376440)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨6242271122062,-1105462761125,0,0,130879446421,0,0,0,0,[],[]⟩
 else ⟨5262720046882,-1930369566913,-1897981165677,12147693680,138822654163,51720016692,508414413025,0,0,[],[]⟩)
 else (if j < 412 then ⟨5311310821603,-1680470466048,0,0,126674960483,51720016692,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5291274200445,-2070125104242,-2073882175346,27163982564,161249305190,51720016692,51720016692,0,0,[(1,744440214837),(4,199323494377)],[]⟩
 else ⟨5414750854987,-881947133902,0,0,120983863607,51720016692,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5447289074955,-1389245892155,-1686677126591,17725453354,132138901410,51720016692,520973462234,0,0,[],[]⟩
 else ⟨5722051617574,-331583105804,0,3067634196,97561424330,40913453393,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1188729270233,-1555500925053,17725453354,125204859371,51720016692,488667828462,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-80625711943,0,4479206219,86462828448,51720016692,0,0,0,[],[]⟩
 else ⟨5386431154639,-2794856351994,-2278181776319,10478955497,105955349263,25180202264,918923896056,0,0,[(10,92410848527)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5589367585474,-2540955172899,0,0,164367626242,17129171822,0,0,0,[],[]⟩
 else ⟨5991097865503,-2614762244296,-2447924805487,5536648724,177911951106,0,985734342908,0,0,[(10,83622566297)],[]⟩)
 else (if j < 460 then ⟨5991097865503,-2422947581452,0,5536648724,186725862666,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6074430944694,-2074750008456,-2072701091975,8050017998,134880294727,0,197677147673,0,0,[(1,1134619035644)],[]⟩
 else ⟨5104430754834,-2428683793000,0,0,126674960483,51720016692,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5892182073083,-1885229714781,-1967861676166,14587043707,43082075444,14587043707,108309284901,0,0,[(10,98640384660)],[]⟩
 else ⟨5187003892727,-1679621160395,0,5216723873,131891684355,51720016692,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5235147119442,-2006153561887,-1988070399201,19040925540,145715886023,51720016692,644353486473,0,0,[],[]⟩
 else (if j < 472 then ⟨5311310821603,-1210454825681,0,0,125664910482,51720016692,0,0,0,[],[]⟩
 else ⟨5414750854987,-1069931547484,-1987085022374,0,86462828448,51720016692,206949669562,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨5414750854987,-762269709918,0,0,109016121209,51720016692,0,0,0,[],[]⟩
 else ⟨5459106043858,-1202094565706,-1657541576013,14771211128,127459410385,51720016692,688804649841,0,0,[],[]⟩)
 else (if j < 480 then ⟨5518190888372,-337181979979,0,0,94677070518,51720016692,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-923771239162,-1554101542629,17375607748,109915361642,51720016692,595554702146,0,0,[(10,190941698067)],[]⟩
 else ⟨0,0,0,0,74142105263,51720016692,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2460879297684,-2278181776319,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨4839411774274,-2366883190000,0,14534728448,0,51720016692,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2127544438400,-2174741742935,0,0,0,206949669562,0,0,[],[]⟩
 else (if j < 520 then ⟨5000990721450,-1879503122298,0,0,0,51720016692,0,0,0,[],[]⟩
 else ⟨0,-1822246248688,-2071301709550,0,0,0,206949669562,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5054752850833,-1661665099077,0,12419476000,0,51720016692,0,0,0,[],[]⟩
 else ⟨0,-1519222894662,-1967861676166,0,0,0,206949669562,0,0,[],[]⟩)
 else (if j < 528 then ⟨5176954910772,-1272727249466,0,7728969362,0,51720016692,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1242857204381,-1864421642782,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨5299156970712,-883789399855,0,3038462723,0,51720016692,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-966491514100,-1760981609397,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨5414750854987,-552731380563,0,0,0,51720016692,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-690125823819,-1657541576013,0,0,0,206949669562,0,0,[],[]⟩
 else (if j < 540 then ⟨5518190888372,-276365690281,0,0,0,51720016692,0,0,0,[],[]⟩
 else ⟨0,-413760133537,-1554101542629,0,0,0,206949669562,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,51720016692,0,0,0,[],[]⟩
 else ⟨4827594805371,-2437785003417,0,17488970674,0,51720016692,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2024104405016,-2174741742935,0,0,0,206949669562,0,0,[],[]⟩
 else (if j < 580 then ⟨5815526410843,-2255639071688,0,10471402472,172262818932,0,0,0,0,[],[]⟩
 else ⟨0,-1718806215304,-2071301709550,0,0,0,206949669562,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6138831088678,-1598675941298,0,0,159867594130,0,0,0,0,[],[]⟩
 else ⟨0,-1415782861278,-1967861676166,0,0,0,206949669562,0,0,[],[]⟩)
 else (if j < 588 then ⟨5395491053768,-1105462761125,0,0,32847465708,42339003415,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1139417170997,-1864421642782,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨5405120954378,-829097070844,0,0,19239263449,47029510053,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-863051480716,-1760981609397,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨5414750854987,-552731380563,0,0,46524560470,51720016692,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-586685790434,-1657541576013,0,0,0,206949669562,0,0,[],[]⟩
 else (if j < 600 then ⟨5518190888372,-276365690281,0,0,74315849622,51720016692,0,0,0,[],[]⟩
 else ⟨0,-310320100153,-1554101542629,0,0,0,206949669562,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,86462828448,51720016692,0,0,0,[],[]⟩
 else ⟨6290391393657,-1536297048633,0,5536648724,0,0,0,0,0,[],[⟨1,2,122,49882254692⟩]⟩)
 else (if j < 641 then ⟨0,-1615366181919,-2071301709550,0,0,0,206949669562,0,0,[],[]⟩
 else (if j < 644 then ⟨6449230244937,-1065377511058,0,2336389131,0,2336389131,0,0,0,[],[⟨1,2,122,61078749234⟩]⟩
 else ⟨0,-1321301240332,-1967861676166,0,0,0,206949669562,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨6413814125894,-960885853387,0,0,0,0,0,0,0,[],[⟨2,1,286,57181001277⟩]⟩
 else ⟨0,-1044935550051,-1864421642782,0,0,0,206949669562,0,0,[],[]⟩)
 else (if j < 652 then ⟨6044648986711,-699303810812,0,0,0,22134331230,0,0,0,[],[⟨2,1,286,47208151953⟩]⟩
 else (if j < 653 then ⟨0,-768569859769,-1760981609397,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨5553432105713,-596650169336,0,0,0,51720016692,0,0,0,[],[⟨2,1,286,46227083575⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-492204169488,-1657541576013,0,0,0,206949669562,0,0,[],[]⟩
 else ⟨5655748379719,-307461217116,0,0,0,51720016692,0,0,0,[],[⟨2,1,286,45852497116⟩]⟩)
 else (if j < 661 then ⟨0,-215838479207,-1554101542629,0,0,0,206949669562,0,0,[],[]⟩
 else (if j < 701 then ⟨0,83498088380,0,0,0,51720016692,0,0,0,[],[⟨2,1,286,30818833606⟩]⟩
 else ⟨6411542351465,-1390514194666,0,0,0,0,0,0,0,[],[⟨1,1,162,136355631394⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨6602112253083,-1121237688893,0,0,0,0,0,0,0,[],[⟨1,2,156,39765854399⟩,⟨1,1,162,100388856713⟩]⟩
 else ⟨6623222785588,-835332682507,0,0,0,0,0,0,0,[],[⟨1,1,162,138755815071⟩]⟩)
 else (if j < 717 then ⟨5567711919239,-560618844447,0,0,11954162293,51720016692,0,0,0,[],[⟨1,1,162,76480532126⟩]⟩
 else (if j < 721 then ⟨5959648120892,-288636227064,0,0,3865590901,39468042880,0,0,0,[],[⟨1,1,162,98208878137⟩]⟩
 else ⟨0,-286224850840,0,0,114947412950,51720016692,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6317363853381,-1408486115151,0,0,0,0,0,0,0,[],[⟨1,2,186,140848611515⟩]⟩
 else (if j < 769 then ⟨6357975471932,-1440930966291,0,0,0,0,0,0,0,[],[⟨1,2,186,172262818932⟩]⟩
 else ⟨6314632437403,-1342712578152,0,0,0,0,0,0,0,[],[⟨1,2,186,190610702421⟩]⟩))
 else (if j < 777 then ⟨6375189708354,-1104609913741,0,0,0,6556870529,0,0,0,[],[⟨1,2,186,188413287754⟩]⟩
 else (if j < 781 then ⟨6540825737439,-755176590508,0,0,0,4345562545,0,0,0,[],[⟨1,2,186,183850985718⟩]⟩
 else ⟨0,-542341078790,0,0,0,51720016692,0,0,0,[],[⟨1,2,186,131165039454⟩]⟩))))))))

def p35_clean32 : Book := ⟨35,true,false,40463562136598,-53056358114135,4910116990702,-267787520097,3572727273,272136344268992,51720016692,0,⟨107,22,11,1,0,0,0,0⟩,p35_clean32Rates⟩
def p35_clean32Root : AcrossRates := ⟨8000000000,39597717667,3352791204511,-1706400333843,-2400760457189,3864714810528,1,40⟩

theorem p35_clean32_upper : weightedUpper p35_clean32 = -2180759365626 := by decide +kernel

theorem p35_clean32_private : PrivOK p35_clean32 := by
  have a : groups.all (fun p => (p35_clean32.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_clean32Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_clean32Test0 : p35_clean32Keys0.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_clean32Test2 : p35_clean32Keys2.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_clean32Test4 : p35_clean32Keys4.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_clean32Test6 : p35_clean32Keys6.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_clean32Test8 : p35_clean32Keys8.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_clean32Test10 : p35_clean32Keys10.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_clean32Test12 : p35_clean32Keys12.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_clean32Test14 : p35_clean32Keys14.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_clean32Test16 : p35_clean32Keys16.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_clean32Test18 : p35_clean32Keys18.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_clean32Test20 : p35_clean32Keys20.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_clean32Test22 : p35_clean32Keys22.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_clean32Test24 : p35_clean32Keys24.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_clean32Test26 : p35_clean32Keys26.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_clean32Test28 : p35_clean32Keys28.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_clean32Test30 : p35_clean32Keys30.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_clean32Test32 : p35_clean32Keys32.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_clean32Test34 : p35_clean32Keys34.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_clean32Test36 : p35_clean32Keys36.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_clean32Test38 : p35_clean32Keys38.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_clean32Test40 : p35_clean32Keys40.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_clean32Test42 : p35_clean32Keys42.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_clean32Test44 : p35_clean32Keys44.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_clean32Test46 : p35_clean32Keys46.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_clean32Test48 : p35_clean32Keys48.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_clean32Test50 : p35_clean32Keys50.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_clean32Test52 : p35_clean32Keys52.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_clean32Test54 : p35_clean32Keys54.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_clean32Test56 : p35_clean32Keys56.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_clean32Test58 : p35_clean32Keys58.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_clean32Test60 : p35_clean32Keys60.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_clean32Test62 : p35_clean32Keys62.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_clean32Test64 : p35_clean32Keys64.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_clean32Test66 : p35_clean32Keys66.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_clean32Test68 : p35_clean32Keys68.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_clean32Test70 : p35_clean32Keys70.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_clean32Test72 : p35_clean32Keys72.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_clean32Test74 : p35_clean32Keys74.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_clean32Test76 : p35_clean32Keys76.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_clean32Test78 : p35_clean32Keys78.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_clean32Test80 : p35_clean32Keys80.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_clean32Test82 : p35_clean32Keys82.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_clean32Test84 : p35_clean32Keys84.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_clean32Test86 : p35_clean32Keys86.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_clean32Test88 : p35_clean32Keys88.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_clean32Test90 : p35_clean32Keys90.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_clean32Test92 : p35_clean32Keys92.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_clean32Test94 : p35_clean32Keys94.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_clean32Test96 : p35_clean32Keys96.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_clean32Test98 : p35_clean32Keys98.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_clean32Test100 : p35_clean32Keys100.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_clean32Test102 : p35_clean32Keys102.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_clean32Test104 : p35_clean32Keys104.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_clean32Test106 : p35_clean32Keys106.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_clean32Test108 : p35_clean32Keys108.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_clean32Test110 : p35_clean32Keys110.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_clean32Test112 : p35_clean32Keys112.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_clean32Test114 : p35_clean32Keys114.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_clean32Test116 : p35_clean32Keys116.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_clean32Test118 : p35_clean32Keys118.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_clean32Test120 : p35_clean32Keys120.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_clean32Test122 : p35_clean32Keys122.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_clean32Test124 : p35_clean32Keys124.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_clean32Test126 : p35_clean32Keys126.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_clean32Test128 : p35_clean32Keys128.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_clean32Test130 : p35_clean32Keys130.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_clean32Test132 : p35_clean32Keys132.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_clean32Test134 : p35_clean32Keys134.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_clean32Test136 : p35_clean32Keys136.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_clean32Test138 : p35_clean32Keys138.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_clean32Test140 : p35_clean32Keys140.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_clean32Test142 : p35_clean32Keys142.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_clean32Test144 : p35_clean32Keys144.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_clean32Test146 : p35_clean32Keys146.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_clean32Test148 : p35_clean32Keys148.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_clean32Test150 : p35_clean32Keys150.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_clean32Test152 : p35_clean32Keys152.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_clean32Test154 : p35_clean32Keys154.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_clean32Test156 : p35_clean32Keys156.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_clean32Test158 : p35_clean32Keys158.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel
private def p35_clean32Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_clean32Test160 : p35_clean32Keys160.all (sevenTest true p35_clean32 p35_clean32Root) = true := by decide +kernel

theorem p35_clean32_checked : SevenChecked true p35_clean32 p35_clean32Root := by
  apply seven_of_test
  rw [show groups = p35_clean32Keys0 ++ p35_clean32Keys2 ++ p35_clean32Keys4 ++ p35_clean32Keys6 ++ p35_clean32Keys8 ++ p35_clean32Keys10 ++ p35_clean32Keys12 ++ p35_clean32Keys14 ++ p35_clean32Keys16 ++ p35_clean32Keys18 ++ p35_clean32Keys20 ++ p35_clean32Keys22 ++ p35_clean32Keys24 ++ p35_clean32Keys26 ++ p35_clean32Keys28 ++ p35_clean32Keys30 ++ p35_clean32Keys32 ++ p35_clean32Keys34 ++ p35_clean32Keys36 ++ p35_clean32Keys38 ++ p35_clean32Keys40 ++ p35_clean32Keys42 ++ p35_clean32Keys44 ++ p35_clean32Keys46 ++ p35_clean32Keys48 ++ p35_clean32Keys50 ++ p35_clean32Keys52 ++ p35_clean32Keys54 ++ p35_clean32Keys56 ++ p35_clean32Keys58 ++ p35_clean32Keys60 ++ p35_clean32Keys62 ++ p35_clean32Keys64 ++ p35_clean32Keys66 ++ p35_clean32Keys68 ++ p35_clean32Keys70 ++ p35_clean32Keys72 ++ p35_clean32Keys74 ++ p35_clean32Keys76 ++ p35_clean32Keys78 ++ p35_clean32Keys80 ++ p35_clean32Keys82 ++ p35_clean32Keys84 ++ p35_clean32Keys86 ++ p35_clean32Keys88 ++ p35_clean32Keys90 ++ p35_clean32Keys92 ++ p35_clean32Keys94 ++ p35_clean32Keys96 ++ p35_clean32Keys98 ++ p35_clean32Keys100 ++ p35_clean32Keys102 ++ p35_clean32Keys104 ++ p35_clean32Keys106 ++ p35_clean32Keys108 ++ p35_clean32Keys110 ++ p35_clean32Keys112 ++ p35_clean32Keys114 ++ p35_clean32Keys116 ++ p35_clean32Keys118 ++ p35_clean32Keys120 ++ p35_clean32Keys122 ++ p35_clean32Keys124 ++ p35_clean32Keys126 ++ p35_clean32Keys128 ++ p35_clean32Keys130 ++ p35_clean32Keys132 ++ p35_clean32Keys134 ++ p35_clean32Keys136 ++ p35_clean32Keys138 ++ p35_clean32Keys140 ++ p35_clean32Keys142 ++ p35_clean32Keys144 ++ p35_clean32Keys146 ++ p35_clean32Keys148 ++ p35_clean32Keys150 ++ p35_clean32Keys152 ++ p35_clean32Keys154 ++ p35_clean32Keys156 ++ p35_clean32Keys158 ++ p35_clean32Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_clean32Test0, p35_clean32Test2, p35_clean32Test4, p35_clean32Test6, p35_clean32Test8, p35_clean32Test10, p35_clean32Test12, p35_clean32Test14, p35_clean32Test16, p35_clean32Test18, p35_clean32Test20, p35_clean32Test22, p35_clean32Test24, p35_clean32Test26, p35_clean32Test28, p35_clean32Test30, p35_clean32Test32, p35_clean32Test34, p35_clean32Test36, p35_clean32Test38, p35_clean32Test40, p35_clean32Test42, p35_clean32Test44, p35_clean32Test46, p35_clean32Test48, p35_clean32Test50, p35_clean32Test52, p35_clean32Test54, p35_clean32Test56, p35_clean32Test58, p35_clean32Test60, p35_clean32Test62, p35_clean32Test64, p35_clean32Test66, p35_clean32Test68, p35_clean32Test70, p35_clean32Test72, p35_clean32Test74, p35_clean32Test76, p35_clean32Test78, p35_clean32Test80, p35_clean32Test82, p35_clean32Test84, p35_clean32Test86, p35_clean32Test88, p35_clean32Test90, p35_clean32Test92, p35_clean32Test94, p35_clean32Test96, p35_clean32Test98, p35_clean32Test100, p35_clean32Test102, p35_clean32Test104, p35_clean32Test106, p35_clean32Test108, p35_clean32Test110, p35_clean32Test112, p35_clean32Test114, p35_clean32Test116, p35_clean32Test118, p35_clean32Test120, p35_clean32Test122, p35_clean32Test124, p35_clean32Test126, p35_clean32Test128, p35_clean32Test130, p35_clean32Test132, p35_clean32Test134, p35_clean32Test136, p35_clean32Test138, p35_clean32Test140, p35_clean32Test142, p35_clean32Test144, p35_clean32Test146, p35_clean32Test148, p35_clean32Test150, p35_clean32Test152, p35_clean32Test154, p35_clean32Test156, p35_clean32Test158, p35_clean32Test160]

end Erdos151.Order67.Master
