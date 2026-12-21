import order67_lean.master.SevenCheck

/-! Integer prices for H = 36 at 34 ≤ E ≤ 34. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_small34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-830435573554,0,50554862575,0,320058567888,0,0,[],[]⟩
 else ⟨0,0,0,0,375905719217,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,50554862575,0,51156706177,0,0,[(10,57360522682)],[]⟩
 else (if j < 57 then ⟨0,0,-931545298705,0,50554862575,0,333395116596,0,0,[],[]⟩
 else ⟨0,0,0,0,50554862575,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-101109725150,0,50554862575,0,74821101317,0,0,[(9,50853388250)],[]⟩
 else ⟨0,-6845143571875,-830435573554,0,50554862575,0,307264840496,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-6642924121574,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-6845143571875,0,0,50554862575,0,50554862575,0,0,[(9,58779259354)],[]⟩
 else ⟨-101109725150,0,-1032655023855,0,50554862575,0,346377876793,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-101109725150,0,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨-101109725150,0,-202219450301,0,50554862575,0,104060698277,0,0,[(8,42719470210)],[]⟩)
 else (if j < 117 then ⟨0,-7143047612634,-931545298705,0,50554862575,0,312732610096,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-7143047612634,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7143047612634,-101109725150,0,50554862575,0,74004281733,0,0,[(8,51636075202)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-6744033846724,-830435573554,0,50554862575,0,285596483214,0,0,[],[]⟩
 else ⟨0,-6642924121574,0,0,50554862575,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-6744033846724,0,0,50554862575,0,50821619744,0,0,[(8,58575036086)],[]⟩
 else (if j < 169 then ⟨-202219450301,0,-1133764749005,0,50554862575,0,355171605209,0,0,[],[]⟩
 else ⟨-202219450301,0,0,0,50554862575,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-202219450301,0,-303329175451,0,50554862575,0,137898139754,0,0,[(7,32261575588)],[]⟩
 else ⟨-101109725150,-7643171103693,-1032655023855,0,50554862575,0,307637371294,0,0,[],[]⟩)
 else (if j < 174 then ⟨-101109725150,-7643171103693,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-101109725150,-7643171103693,-202219450301,0,50554862575,0,95911663251,0,0,[(7,42451981293)],[]⟩
 else ⟨0,-7143047612634,-931545298705,0,50554862575,0,271718371984,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-7143047612634,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7143047612634,-101109725150,0,50554862575,0,67492312277,0,0,[(7,50382222303)],[]⟩)
 else (if j < 181 then ⟨0,-6642924121574,-830435573554,0,50554862575,0,249233164871,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-6642924121574,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-6642924121574,0,0,50554862575,0,50554862575,0,0,[(7,58312463314)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-303329175451,0,-1234874474156,0,50554862575,0,354258130192,0,0,[],[]⟩
 else ⟨-303329175451,0,0,0,50554862575,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-303329175451,0,-404438900601,0,50554862575,0,201074661318,0,0,[(8,13738287068)],[]⟩
 else (if j < 229 then ⟨-202219450301,-7945713599984,-1133764749005,0,50554862575,0,290138851800,0,0,[],[]⟩
 else ⟨-202219450301,-7945713599984,0,0,50554862575,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-202219450301,-7945713599984,-303329175451,0,50554862575,0,141605994014,0,0,[(7,25891305212)],[]⟩
 else ⟨-101109725150,-7643171103693,-1032655023855,0,50554862575,0,232579401380,0,0,[],[]⟩)
 else (if j < 234 then ⟨-101109725150,-7643171103693,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-101109725150,-7643171103693,-202219450301,0,50554862575,0,91656998126,0,0,[(6,39458470593)],[]⟩
 else ⟨0,-7143047612634,-931545298705,0,50554862575,0,196837527626,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-7143047612634,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7143047612634,-101109725150,0,50554862575,0,61855617489,0,0,[(6,48710418438)],[]⟩)
 else (if j < 241 then ⟨0,-6642924121574,-830435573554,0,50554862575,0,178791904563,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-6642924121574,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-6642924121574,0,0,50554862575,0,50554862575,0,0,[(6,57962366284)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-404438900601,0,-1335984199306,0,50554862575,0,331807401915,0,0,[],[]⟩
 else ⟨-404438900601,0,0,0,50554862575,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-303329175451,-8368877891577,-1234874474156,0,50554862575,0,238644420371,0,0,[],[]⟩
 else (if j < 288 then ⟨-303329175451,-8368877891577,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨-202219450301,-7945713599984,-1133764749005,0,50554862575,0,161451899926,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-202219450301,-7945713599984,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨-101109725150,-7643171103693,-1032655023855,0,50554862575,0,92795960274,0,0,[(5,367441785034)],[]⟩)
 else (if j < 294 then ⟨-101109725150,-7643171103693,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-101109725150,-7643171103693,-202219450301,0,50554862575,0,75312580766,155708702867,0,[(10,33204648093)],[]⟩
 else ⟨0,-7143047612634,-931545298705,0,50554862575,0,59704418310,0,0,[(5,378544122449)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-2015962696182,-7143047612634,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7143047612634,-101109725150,0,50554862575,0,50554862575,347774197704,0,[(10,57962366284)],[]⟩)
 else (if j < 301 then ⟨0,-6642924121574,-830435573554,0,50554862575,0,50554862575,0,0,[(5,381507123933)],[]⟩
 else (if j < 302 then ⟨0,-6642924121574,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-6642924121574,0,0,50554862575,0,51235504753,326152768506,0,[(10,57281724106)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5732936595221,0,-1987087572461,50554862575,57962366284,0,552977018834,0,0,[],[]⟩
 else ⟨6033461411593,0,0,0,228733481779,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5138204184200,-2653010964376,-1707369975825,22295946317,86221282542,50554862575,324740911629,0,0,[],[]⟩
 else (if j < 344 then ⟨5207031891056,-1630317645282,0,5089019604,82067746476,50554862575,0,0,0,[],[]⟩
 else ⟨5239313909351,-2340067343700,-1606260250675,22295946317,83621001446,50554862575,244019325222,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨5272343484096,-1953460994968,0,0,177029125641,50554862575,0,0,0,[],[]⟩
 else ⟨5308781328783,-2190316347523,-1520971678383,30206522747,78310706112,50554862575,206539366804,0,0,[],[]⟩)
 else (if j < 352 then ⟨5404506251732,-1577409219616,0,6275292009,155227312389,50554862575,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5409891053934,-1887773851232,-1419861953233,30206522747,78310706112,50554862575,159774182033,0,0,[],[]⟩
 else ⟨5530717144921,-950474830759,0,0,135255369388,50554862575,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5505479632228,-1584073704830,-1329794521795,31586809461,76930419398,50554862575,134153622082,0,0,[],[]⟩
 else ⟨5631826870071,-438537995286,0,0,119333372429,50554862575,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1109095109765,-1201821350074,22295946317,86221282542,50554862575,128380492672,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-72575581395,0,4031976744,101972674419,50554862575,0,0,0,[],[]⟩
 else ⟨5857898200133,0,-1909589426126,22295946317,28258916258,0,50554862575,0,0,[(1,814339116558)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5827168130977,0,0,0,241881426212,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5037094459050,-2854443735516,-1808479700975,22295946317,86221282542,50554862575,410762495376,0,0,[],[]⟩
 else ⟨6054837577478,-2060871667863,0,3439079931,152677670684,3439079931,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5025168519169,-3116660526472,-1885977847311,50554862575,57962366284,50554862575,357625284634,0,0,[],[]⟩
 else (if j < 404 then ⟨5227387969470,-1611894435986,0,0,110634581023,50554862575,0,0,0,[],[]⟩
 else ⟨5207671603633,-2391749118663,-1622081403534,30206522747,78310706112,50554862575,232930975337,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨5328497694620,-2100528467505,0,0,148952020379,50554862575,0,0,0,[],[]⟩
 else ⟨5308781328783,-2089206622372,-1520971678383,30206522747,78310706112,50554862575,163013007806,0,0,[],[]⟩)
 else (if j < 412 then ⟨5429607419770,-1340903050398,0,0,145382337888,50554862575,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5409891053934,-1786664126081,-1419861953233,30206522747,78310706112,50554862575,119274136667,0,0,[(3,399730028360)],[]⟩
 else ⟨5530717144921,-835279707570,0,0,123735857069,50554862575,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5542643084802,-1315728443098,-1302931075224,22295946317,86221282542,50554862575,115420704247,0,0,[],[]⟩
 else ⟨5631826870071,-353718971567,0,0,108730994464,50554862575,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-700268470368,-1201821350074,5200562193,103316666667,50554862575,108650703721,0,0,[],[]⟩
 else (if j < 452 then ⟨0,0,0,0,90097142857,50554862575,0,0,0,[],[]⟩
 else ⟨5269937649480,-2918686693121,-1909589426126,14385369888,94131858971,35439332082,571285948366,0,0,[(10,87986224653)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5010899102235,-2892982279904,0,3567354234,152519374613,50554862575,0,0,0,[],[]⟩
 else ⟨5037094459050,-2753334010366,-1808479700975,22295946317,86221282542,50554862575,365226673761,0,0,[],[]⟩)
 else (if j < 460 then ⟨5087969887491,-2655106384786,0,0,168106198794,50554862575,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5513528675050,-2587981327612,-1723191128684,30206522747,78310706112,30206522747,295002153130,0,0,[],[]⟩
 else ⟨5214864458757,-2101518670603,0,3130877678,152082898058,50554862575,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5228034919841,-2422628644857,-1685366014969,38117099176,70400129683,47954581479,148299582403,0,0,[],[]⟩
 else ⟨5328497694620,-1573514657017,0,0,139034491846,50554862575,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5308781328783,-1988096897222,-1520971678383,30206522747,78310706112,50554862575,79769089678,0,0,[(2,541632676255)],[]⟩
 else (if j < 472 then ⟨5429607419770,-1185620554616,0,0,129854088310,50554862575,0,0,0,[],[]⟩
 else ⟨5530717144921,-1141836991489,-1404040800374,0,108517228859,50554862575,59951721915,0,0,[(5,48565506945)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨5530717144921,-726545552148,0,0,112862441527,50554862575,0,0,0,[],[]⟩
 else ⟨5612355266651,-900913899625,-1302931075224,4867900855,103649328004,50554862575,137921819029,0,0,[],[]⟩)
 else (if j < 480 then ⟨6049283336457,-307743058484,0,0,50554862575,29682039256,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-581100781532,-1201821350074,4071939462,104445289397,50554862575,164196898194,0,0,[(11,104921053405)],[]⟩
 else ⟨0,0,0,0,69747619048,50554862575,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2558640309987,-1909589426126,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5011657164416,-2271442393548,0,3377838688,0,50554862575,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2250897251503,-1808479700975,0,0,0,108517228859,0,0,[],[]⟩
 else (if j < 520 then ⟨5126278244320,-1857744578205,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1943154193019,-1707369975825,0,0,0,108517228859,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5207031891056,-1630317645282,0,5089019604,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1635411134536,-1606260250675,0,0,0,108517228859,0,0,[],[]⟩)
 else (if j < 528 then ⟨5328497694620,-1230972233935,0,0,0,50554862575,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1327668076052,-1505150525525,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5429607419770,-923229175451,0,0,0,50554862575,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1019925017569,-1404040800374,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5530717144921,-946427912749,0,0,0,50554862575,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-712181959085,-1302931075224,0,0,0,108517228859,0,0,[],[]⟩
 else (if j < 540 then ⟨5631826870071,-426700927471,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-404438900601,-1201821350074,0,0,0,108517228859,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨5011657164416,-2271442393548,0,3377838688,0,50554862575,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2149787526353,-1808479700975,0,0,0,108517228859,0,0,[],[]⟩
 else (if j < 580 then ⟨4957762624636,-1857744578205,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1842044467869,-1707369975825,0,0,0,108517228859,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨5227387969470,-1664881710410,0,0,115933308466,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1534301409385,-1606260250675,0,0,0,108517228859,0,0,[],[]⟩)
 else (if j < 588 then ⟨5321725958238,-1261445047654,0,1692934096,37020014581,50554862575,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1226558350902,-1505150525525,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5438636401613,-923229175451,0,0,28904669928,50103413483,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-918815292418,-1404040800374,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5528459899460,-625643721540,0,564311365,77713930466,50554862575,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-611072233935,-1302931075224,0,0,0,108517228859,0,0,[],[]⟩
 else (if j < 600 then ⟨5631826870071,-307743058484,0,0,102984005329,50554862575,0,0,0,[],[]⟩
 else ⟨0,-303329175451,-1201821350074,0,0,0,108517228859,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,103316666667,50554862575,0,0,0,[],[]⟩
 else ⟨6424841990699,-1570278083329,0,0,0,0,0,0,0,[],[⟨1,2,122,47911082479⟩]⟩)
 else (if j < 641 then ⟨0,-1740934742719,-1707369975825,0,0,0,108517228859,0,0,[],[]⟩
 else (if j < 644 then ⟨6595640891297,-1232449818129,0,5089019604,0,0,0,0,0,[],[⟨1,2,122,66311304525⟩]⟩
 else ⟨0,-1433191684235,-1606260250675,0,0,0,108517228859,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨6805201469899,-765365710159,0,0,0,0,0,0,0,[],[⟨1,2,122,77601087296⟩]⟩
 else ⟨0,-1125448625752,-1505150525525,0,0,0,108517228859,0,0,[],[]⟩)
 else (if j < 652 then ⟨6110355962668,-767733974910,0,0,0,24292195457,0,0,0,[],[⟨2,1,286,51831733514⟩]⟩
 else (if j < 653 then ⟨0,-820393551764,-1404040800374,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5639005855652,-575771846386,0,3732376955,0,50554862575,0,0,0,[],[⟨2,1,286,41072739517⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-515338477777,-1302931075224,0,0,0,108517228859,0,0,[],[]⟩
 else ⟨5701078243539,-299759186382,0,0,0,50300935426,0,0,0,[],[⟨2,1,286,51119974233⟩]⟩)
 else (if j < 661 then ⟨0,-210283403789,-1201821350074,0,0,0,108517228859,0,0,[],[]⟩
 else (if j < 701 then ⟨0,68239071593,0,0,0,50554862575,0,0,0,[],[⟨2,1,286,37610321409⟩]⟩
 else ⟨6527643755612,-1485944558152,0,0,0,0,0,0,0,[],[⟨1,1,162,144579267320⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨6734756935660,-1210169985164,0,0,0,0,0,0,0,[],[⟨1,2,156,46309746623⟩,⟨1,1,162,104961501523⟩]⟩
 else ⟨6741855512610,-904844178965,0,0,0,0,0,0,0,[],[⟨1,1,162,150575420668⟩]⟩)
 else (if j < 717 then ⟨5723659684157,-605084992582,0,0,4245115952,50554862575,0,0,0,[],[⟨1,1,162,96471269618⟩]⟩
 else (if j < 721 then ⟨6182572140887,-299759186382,0,0,0,35434809468,0,0,0,[],[⟨1,2,156,7066029916⟩,⟨1,1,162,110040044507⟩]⟩
 else ⟨0,-178567607002,0,0,53225496284,40507861318,0,0,0,[],[⟨1,1,162,75959324499⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6416229824835,-1611894435986,0,0,0,0,0,0,0,[],[⟨1,2,186,161189443599⟩]⟩
 else (if j < 769 then ⟨6458390068176,-1584262957839,0,0,0,0,0,0,0,[],[⟨1,2,186,190664184504⟩]⟩
 else ⟨6474001274907,-1497352503727,0,0,0,0,0,0,0,[],[⟨1,2,186,211582145796⟩]⟩))
 else (if j < 777 then ⟨6614288826667,-1142897591405,0,0,0,0,0,0,0,[],[⟨1,2,186,205052508028⟩]⟩
 else (if j < 781 then ⟨6676220725208,-872885501266,0,0,0,0,0,0,0,[],[⟨1,2,186,211582145796⟩]⟩
 else ⟨0,-381236149315,0,0,0,0,0,0,0,[],[⟨1,2,186,183686458168⟩]⟩))))))))

def p36_small34 : Book := ⟨36,true,false,39104202959319,-54130423567190,4071635564535,-830435573554,2259725314607,266328353269405,50554862575,50554862575,⟨98,17,10,1,0,0,0,0⟩,p36_small34Rates⟩
def p36_small34Root : AcrossRates := ⟨8000000000,29278363883,1272248010854,332865444679,-1334593184627,2382123673487,1,34⟩

theorem p36_small34_upper : weightedUpper p36_small34 = -7659729193236 := by decide +kernel

theorem p36_small34_private : PrivOK p36_small34 := by
  have a : groups.all (fun p => (p36_small34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_small34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_small34Test0 : p36_small34Keys0.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_small34Test2 : p36_small34Keys2.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_small34Test4 : p36_small34Keys4.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_small34Test6 : p36_small34Keys6.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_small34Test8 : p36_small34Keys8.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_small34Test10 : p36_small34Keys10.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_small34Test12 : p36_small34Keys12.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_small34Test14 : p36_small34Keys14.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_small34Test16 : p36_small34Keys16.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_small34Test18 : p36_small34Keys18.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_small34Test20 : p36_small34Keys20.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_small34Test22 : p36_small34Keys22.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_small34Test24 : p36_small34Keys24.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_small34Test26 : p36_small34Keys26.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_small34Test28 : p36_small34Keys28.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_small34Test30 : p36_small34Keys30.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_small34Test32 : p36_small34Keys32.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_small34Test34 : p36_small34Keys34.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_small34Test36 : p36_small34Keys36.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_small34Test38 : p36_small34Keys38.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_small34Test40 : p36_small34Keys40.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_small34Test42 : p36_small34Keys42.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_small34Test44 : p36_small34Keys44.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_small34Test46 : p36_small34Keys46.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_small34Test48 : p36_small34Keys48.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_small34Test50 : p36_small34Keys50.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_small34Test52 : p36_small34Keys52.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_small34Test54 : p36_small34Keys54.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_small34Test56 : p36_small34Keys56.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_small34Test58 : p36_small34Keys58.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_small34Test60 : p36_small34Keys60.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_small34Test62 : p36_small34Keys62.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_small34Test64 : p36_small34Keys64.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_small34Test66 : p36_small34Keys66.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_small34Test68 : p36_small34Keys68.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_small34Test70 : p36_small34Keys70.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_small34Test72 : p36_small34Keys72.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_small34Test74 : p36_small34Keys74.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_small34Test76 : p36_small34Keys76.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_small34Test78 : p36_small34Keys78.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_small34Test80 : p36_small34Keys80.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_small34Test82 : p36_small34Keys82.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_small34Test84 : p36_small34Keys84.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_small34Test86 : p36_small34Keys86.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_small34Test88 : p36_small34Keys88.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_small34Test90 : p36_small34Keys90.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_small34Test92 : p36_small34Keys92.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_small34Test94 : p36_small34Keys94.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_small34Test96 : p36_small34Keys96.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_small34Test98 : p36_small34Keys98.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_small34Test100 : p36_small34Keys100.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_small34Test102 : p36_small34Keys102.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_small34Test104 : p36_small34Keys104.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_small34Test106 : p36_small34Keys106.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_small34Test108 : p36_small34Keys108.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_small34Test110 : p36_small34Keys110.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_small34Test112 : p36_small34Keys112.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_small34Test114 : p36_small34Keys114.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_small34Test116 : p36_small34Keys116.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_small34Test118 : p36_small34Keys118.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_small34Test120 : p36_small34Keys120.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_small34Test122 : p36_small34Keys122.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_small34Test124 : p36_small34Keys124.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_small34Test126 : p36_small34Keys126.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_small34Test128 : p36_small34Keys128.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_small34Test130 : p36_small34Keys130.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_small34Test132 : p36_small34Keys132.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_small34Test134 : p36_small34Keys134.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_small34Test136 : p36_small34Keys136.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_small34Test138 : p36_small34Keys138.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_small34Test140 : p36_small34Keys140.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_small34Test142 : p36_small34Keys142.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_small34Test144 : p36_small34Keys144.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_small34Test146 : p36_small34Keys146.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_small34Test148 : p36_small34Keys148.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_small34Test150 : p36_small34Keys150.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_small34Test152 : p36_small34Keys152.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_small34Test154 : p36_small34Keys154.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_small34Test156 : p36_small34Keys156.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_small34Test158 : p36_small34Keys158.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel
private def p36_small34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_small34Test160 : p36_small34Keys160.all (sevenTest true p36_small34 p36_small34Root) = true := by decide +kernel

theorem p36_small34_checked : SevenChecked true p36_small34 p36_small34Root := by
  apply seven_of_test
  rw [show groups = p36_small34Keys0 ++ p36_small34Keys2 ++ p36_small34Keys4 ++ p36_small34Keys6 ++ p36_small34Keys8 ++ p36_small34Keys10 ++ p36_small34Keys12 ++ p36_small34Keys14 ++ p36_small34Keys16 ++ p36_small34Keys18 ++ p36_small34Keys20 ++ p36_small34Keys22 ++ p36_small34Keys24 ++ p36_small34Keys26 ++ p36_small34Keys28 ++ p36_small34Keys30 ++ p36_small34Keys32 ++ p36_small34Keys34 ++ p36_small34Keys36 ++ p36_small34Keys38 ++ p36_small34Keys40 ++ p36_small34Keys42 ++ p36_small34Keys44 ++ p36_small34Keys46 ++ p36_small34Keys48 ++ p36_small34Keys50 ++ p36_small34Keys52 ++ p36_small34Keys54 ++ p36_small34Keys56 ++ p36_small34Keys58 ++ p36_small34Keys60 ++ p36_small34Keys62 ++ p36_small34Keys64 ++ p36_small34Keys66 ++ p36_small34Keys68 ++ p36_small34Keys70 ++ p36_small34Keys72 ++ p36_small34Keys74 ++ p36_small34Keys76 ++ p36_small34Keys78 ++ p36_small34Keys80 ++ p36_small34Keys82 ++ p36_small34Keys84 ++ p36_small34Keys86 ++ p36_small34Keys88 ++ p36_small34Keys90 ++ p36_small34Keys92 ++ p36_small34Keys94 ++ p36_small34Keys96 ++ p36_small34Keys98 ++ p36_small34Keys100 ++ p36_small34Keys102 ++ p36_small34Keys104 ++ p36_small34Keys106 ++ p36_small34Keys108 ++ p36_small34Keys110 ++ p36_small34Keys112 ++ p36_small34Keys114 ++ p36_small34Keys116 ++ p36_small34Keys118 ++ p36_small34Keys120 ++ p36_small34Keys122 ++ p36_small34Keys124 ++ p36_small34Keys126 ++ p36_small34Keys128 ++ p36_small34Keys130 ++ p36_small34Keys132 ++ p36_small34Keys134 ++ p36_small34Keys136 ++ p36_small34Keys138 ++ p36_small34Keys140 ++ p36_small34Keys142 ++ p36_small34Keys144 ++ p36_small34Keys146 ++ p36_small34Keys148 ++ p36_small34Keys150 ++ p36_small34Keys152 ++ p36_small34Keys154 ++ p36_small34Keys156 ++ p36_small34Keys158 ++ p36_small34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_small34Test0, p36_small34Test2, p36_small34Test4, p36_small34Test6, p36_small34Test8, p36_small34Test10, p36_small34Test12, p36_small34Test14, p36_small34Test16, p36_small34Test18, p36_small34Test20, p36_small34Test22, p36_small34Test24, p36_small34Test26, p36_small34Test28, p36_small34Test30, p36_small34Test32, p36_small34Test34, p36_small34Test36, p36_small34Test38, p36_small34Test40, p36_small34Test42, p36_small34Test44, p36_small34Test46, p36_small34Test48, p36_small34Test50, p36_small34Test52, p36_small34Test54, p36_small34Test56, p36_small34Test58, p36_small34Test60, p36_small34Test62, p36_small34Test64, p36_small34Test66, p36_small34Test68, p36_small34Test70, p36_small34Test72, p36_small34Test74, p36_small34Test76, p36_small34Test78, p36_small34Test80, p36_small34Test82, p36_small34Test84, p36_small34Test86, p36_small34Test88, p36_small34Test90, p36_small34Test92, p36_small34Test94, p36_small34Test96, p36_small34Test98, p36_small34Test100, p36_small34Test102, p36_small34Test104, p36_small34Test106, p36_small34Test108, p36_small34Test110, p36_small34Test112, p36_small34Test114, p36_small34Test116, p36_small34Test118, p36_small34Test120, p36_small34Test122, p36_small34Test124, p36_small34Test126, p36_small34Test128, p36_small34Test130, p36_small34Test132, p36_small34Test134, p36_small34Test136, p36_small34Test138, p36_small34Test140, p36_small34Test142, p36_small34Test144, p36_small34Test146, p36_small34Test148, p36_small34Test150, p36_small34Test152, p36_small34Test154, p36_small34Test156, p36_small34Test158, p36_small34Test160]

end Erdos151.Order67.Master
