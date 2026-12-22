import order67_lean.master.CleanCheck

/-! Integer prices for H = 37 at 54 ≤ E ≤ 84. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p37_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-9574069042570,0,2080778957,0,28417200132,0,0,[],[]⟩
 else ⟨0,0,0,10000000000000,5634924988,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-4205809724,7009682873,2080778957,0,9090461830,2505485528,0,[(10,3853961336)],[]⟩
 else (if j < 57 then ⟨-6514614145,-10000000000000,-9592249966230,1628653536,2080778957,0,33135966858,0,0,[],[]⟩
 else ⟨-508058567879,-10000000000000,0,0,2080778957,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-49562848837,-10000000000000,-22386733384,7009682873,2080778957,0,9090461830,0,0,[(9,4472127391)],[]⟩
 else ⟨-10000000000000,-1200041376069,-9588088408316,0,2080778957,0,17906882029,0,0,[],[]⟩)
 else (if j < 62 then ⟨-10000000000000,-516936728289,0,0,2080778957,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨-10000000000000,-298940100669,-16823238895,7009682873,2080778957,0,9090461830,0,2269565217,[(9,3853961336)],[]⟩
 else ⟨-10676172060,-10000000000000,-9610430889891,1628653536,2080778957,0,35779907399,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-245051761650,-10000000000000,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-53724406752,-10000000000000,-40567657044,7009682873,2080778957,0,9090461830,0,0,[(8,2999194760),(10,854766577)],[]⟩)
 else (if j < 117 then ⟨-6514614145,-1288953266212,-9606269331976,1628653536,2080778957,0,9090461830,0,0,[(9,3853961336)],[]⟩
 else (if j < 118 then ⟨0,-498981683709,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-49562848837,-284541493209,-35004162555,7009682873,2080778957,0,9090461830,0,0,[(8,4703819682)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨-10000000000000,-583636126219,-9602107774061,0,2080778957,0,18260292600,0,0,[],[]⟩
 else ⟨-10000000000000,-253929922059,0,0,2080778957,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨-10000000000000,-254500419437,-29440668066,7009682873,2080778957,0,9090461830,0,2269565217,[(8,4167147027)],[]⟩
 else (if j < 169 then ⟨-14837729975,-10000000000000,-9628611813551,1628653536,2080778957,0,39205980268,0,0,[],[]⟩
 else ⟨-157197811380,-10000000000000,0,0,2080778957,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-57885964667,-10000000000000,-58748580705,7009682873,2080778957,0,9090461830,183559325181,0,[(7,29770375193)],[]⟩
 else ⟨-38094718342,-1216688725027,-9624450255636,5055971822,2080778957,0,29903149387,0,0,[],[]⟩)
 else (if j < 174 then ⟨-4161557915,-472703523300,0,0,2080778957,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-53724406752,-305272339791,-53185086215,7009682873,2080778957,0,9090461830,98226904215,0,[(7,18307077000)],[]⟩
 else ⟨-33933160427,-642512218967,-9620288697721,5055971822,2080778957,0,30347057408,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-244952399770,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-49562848837,-284541493209,-47621591726,7009682873,2080778957,0,9090461830,30598554524,2269565217,[(7,9372931846)],[]⟩)
 else (if j < 181 then ⟨-10000000000000,-377932102555,-9616127139807,0,2080778957,0,18684385285,0,0,[],[]⟩
 else (if j < 182 then ⟨-10000000000000,-166260986650,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-250338861522,-42058097236,7009682873,2080778957,0,9090461830,0,2269565217,[(7,4214285324)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-46417834172,-10000000000000,-9646792737212,5055971822,2080778957,0,9090461830,0,0,[(9,3853961336)],[]⟩
 else ⟨-113270836245,-10000000000000,0,0,2080778957,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-62047522581,-10000000000000,-76929504365,7009682873,2080778957,0,9090461830,511442633251,0,[(6,88094668625)],[]⟩
 else (if j < 229 then ⟨-52278218368,-1505979592235,-9645136664825,6308714585,2080778957,0,9090461830,0,0,[(9,3853961336)],[]⟩
 else ⟨-11580422902,-427775281263,0,0,2080778957,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-57885964667,-326003186372,-71366009876,7009682873,2080778957,0,9090461830,322529043789,0,[(6,57457292650)],[]⟩
 else ⟨-48116660453,-670350659165,-9640975106910,6308714585,2080778957,0,34730274326,0,0,[],[]⟩)
 else (if j < 234 then ⟨-7418864987,-228556012492,0,0,2080778957,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-53724406752,-305272339791,-65802515386,7009682873,2080778957,0,9090461830,166754031659,0,[(6,32343012898)],[]⟩
 else ⟨-33933160427,-452996954702,-9634308063467,5055971822,2080778957,0,32161245370,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-3257307073,-159190202765,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-49562848837,-284541493209,-60239020897,7009682873,2080778957,0,9090461830,46387162080,2269565217,[(6,12263822628)],[]⟩)
 else (if j < 241 then ⟨-10000000000000,-274844483675,-9630146505552,0,2080778957,0,19202720790,0,0,[],[]⟩
 else (if j < 242 then ⟨-10000000000000,-122426518945,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-250010503283,-55987910735,6994757498,2080778957,0,9090461830,0,2269565217,[(6,3853961336)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-67115948343,-10000000000000,-9667479146400,6308714585,2080778957,0,68675994414,0,0,[],[]⟩
 else ⟨-86914651164,-10000000000000,0,0,2080778957,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-62954390428,-1502374778615,-9663317588485,6308714585,2080778957,0,9090461830,0,0,[(9,3853961336)],[]⟩
 else (if j < 288 then ⟨-18999287890,-368009309251,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-58792832514,-665935985753,-9659156030570,6308714585,2080778957,0,36764252873,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-14837729975,-204463237937,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-54631274599,-474652528816,-9654994472655,6308714585,2080778957,0,37319137898,0,0,[],[]⟩)
 else (if j < 294 then ⟨-22492070363,-139296243354,0,0,2080778957,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-60239020897,-305272339791,-78419944557,7009682873,2080778957,0,12618525506,10000000000000,0,[(5,2003897570203)],[]⟩
 else ⟨-50469716684,-376930021389,-9650832914740,6308714585,2080778957,0,37874022924,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-6514614145,-116309104263,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-56077462982,-284541493209,-74258386642,7009682873,2080778957,0,9175465561,10000000000000,2269565217,[(9,3768957605)],[]⟩)
 else (if j < 301 then ⟨-10000000000000,-212732744595,-9644165871298,0,2080778957,0,19850640170,0,0,[],[]⟩
 else (if j < 302 then ⟨-10000000000000,-96125838322,0,0,2080778957,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-237721432351,-65891019004,6308714585,2781747245,0,9090461830,10000000000000,2269565217,[(9,3853961336)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-28237336586,-10000000000000,-9752054902076,12944423167,0,2080778957,90540985838,0,0,[],[]⟩
 else ⟨338481821,-10000000000000,0,378260870,0,2080778957,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-24075778671,-1210888567025,-9747893344161,12944423167,0,2080778957,43807060974,0,0,[],[]⟩
 else (if j < 344 then ⟨76453519706,-390780001754,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-19914220756,-638409174068,-9743731786247,12944423167,0,2080778957,44421392269,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨80615077620,-170758003928,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-15752662841,-444808337806,-9739570228332,12944423167,0,2080778957,45035723563,0,0,[],[]⟩)
 else (if j < 352 then ⟨84776635535,-94457951183,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-41238827264,-331152837100,-9735408670417,12944423167,0,2080778957,45630231836,0,0,[],[]⟩
 else ⟨88938193450,-54227145854,0,378260870,0,2080778957,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨14391342781,-251932156193,-9709477746068,10216811943,25761679,2080778957,38227011360,0,0,[(2,2581815722)],[]⟩
 else ⟨93099751365,-28424039490,0,378260870,0,2080778957,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨-10000000000000,-170289427018,-9688401734577,6982952490,0,2080778957,27564811785,0,0,[(2,6188924907)],[]⟩
 else (if j < 392 then ⟨-10000000000000,-9834782609,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-32398894500,-10000000000000,-9770235825737,12944423167,0,0,115312148607,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-192450683512,-10000000000000,0,32950896793,0,2080778957,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-28237336586,-530921492672,-10000000000000,12944423167,0,2080778957,9090461830,0,0,[(9,3853961336)],[]⟩
 else ⟨72291961791,-423399140690,0,378260870,0,2080778957,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-24075778671,-369414353201,-9761912709907,12944423167,0,2080778957,89120616169,0,0,[],[]⟩
 else (if j < 404 then ⟨76453519706,-191229131312,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-19914220756,-483028787542,-9757751151992,12944423167,0,2080778957,49511523547,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨80615077620,-111064756242,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-15752662841,-376475102748,-9753589594077,12944423167,0,2080778957,50205116532,0,0,[],[]⟩)
 else (if j < 412 then ⟨84776635535,-68763028605,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-10972824625,-326285477705,-9748964325937,12867138129,77285038,2080778957,42592281725,0,0,[],[]⟩
 else ⟨88938193450,-41717368857,0,378260870,0,2080778957,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨35181765405,-201404334242,-9713307993935,7618009115,2727611224,2080778957,35614050879,0,0,[(3,3206811401536)],[]⟩
 else ⟨93099751365,-22299743053,0,378260870,0,2080778957,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨-10000000000000,-103281296696,-9702421100323,3491476245,3491476245,2080778957,24949838971,0,0,[(2,15044976864),(3,3214737256645)],[]⟩
 else (if j < 452 then ⟨-10000000000000,-7240993789,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-32398894500,-1834722632830,-9784255191482,12944423167,0,2080778957,9090461830,0,0,[(2,4778510246552)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨68130403876,-447695163797,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨-28237336586,-961859740417,-9780093633567,12944423167,0,2080778957,9090461830,0,0,[(2,4779920943839)],[]⟩)
 else (if j < 460 then ⟨72291961791,-207538700780,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-23457498370,-364546993806,-9775468365427,12867138129,77285038,2080778957,99686517756,0,0,[(2,4781795351352)],[]⟩
 else ⟨76453519706,-124712174498,0,378260870,0,2080778957,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-12772833421,-332798914573,-9766414477236,12051749750,892673417,2080778957,77725882156,0,0,[(2,4788098378915)],[]⟩
 else ⟨80615077620,-81218132399,0,378260870,0,2080778957,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-14722195673,-335794410143,-9766836109447,12815614771,128808396,2080778957,54313226515,0,0,[(2,4784925886077)],[]⟩
 else (if j < 472 then ⟨84776635535,-53346075058,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨10229784866,-264811213038,-9747081734564,10216811943,2727611224,2080778957,49583725718,0,0,[(2,4793369126828)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨88938193450,-33377517526,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else ⟨35181765405,-207637987639,-9732524965337,7618009115,5326414052,2080778957,43873727474,0,0,[(2,4797071419178)],[]⟩)
 else (if j < 480 then ⟨93099751365,-17925245598,0,378260870,0,2080778957,0,0,0,[],[]⟩
 else (if j < 481 then ⟨-10000000000000,-180650577277,-9728363407422,6696196011,6248227156,2080778957,36178552149,0,0,[(2,4797756079532)],[]⟩
 else ⟨-10000000000000,0,0,0,378260870,2080778957,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨71156490832,-210243501501,0,0,0,2015283826,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 520 then ⟨75318048747,-130289568636,0,0,0,2080778957,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨79479606662,-86725435221,0,0,0,2080778957,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 528 then ⟨83641164577,-58922332006,0,0,0,2080778957,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨87802722492,-38907236461,0,0,0,2080778957,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨91964280407,-23421723096,0,0,0,2080778957,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 540 then ⟨96125838322,-10767198594,0,0,0,2080778957,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨-10000000000000,0,0,0,0,2080778957,0,0,0,[],[]⟩
 else ⟨-171414104813,-798062282750,0,30321324456,0,1226694503,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 580 then ⟨41732518115,-155187689676,0,4198191329,0,1314315539,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨79479606662,-52683500519,0,0,0,1401936575,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 588 then ⟨70064316919,-37450711567,0,0,0,2080778957,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨74225874834,-25301839399,0,0,0,2080778957,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨78387432749,-15149795795,0,0,0,2080778957,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 600 then ⟨77082270803,-5721557915,0,0,0,2080778957,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨-10000000000000,0,0,0,780000000,2080778957,0,0,0,[],[]⟩
 else ⟨104015769013,-74840811504,0,0,0,525726215,0,0,0,[],[⟨1,2,122,4782953378⟩]⟩)
 else (if j < 641 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 644 then ⟨92581382572,-39635806252,0,0,0,591148542,0,0,0,[],[⟨1,2,122,2183629318⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨89249012302,-21307226994,0,0,0,700968287,0,0,0,[],[⟨1,2,122,934641287⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 652 then ⟨66439725669,-18717890325,0,0,0,2080778957,0,0,0,[],[⟨1,2,122,1038869430⟩]⟩
 else (if j < 653 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨73207543835,-13007114941,0,0,0,2080778957,0,0,0,[],[⟨1,2,122,1473246139⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨43117103255,-5488686379,0,0,0,2080778957,0,0,0,[],[⟨2,1,286,663564232⟩]⟩)
 else (if j < 661 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 701 then ⟨-10000000000000,-4479116701,0,0,0,2080778957,0,0,0,[],[⟨2,1,286,921747485⟩]⟩
 else ⟨96444655048,-65513391616,0,0,1609108778,0,0,0,0,[],[⟨1,2,156,4942230384⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨103824430519,-45974278182,0,0,0,0,0,0,0,[],[⟨1,2,156,5746784773⟩]⟩
 else ⟨99296292037,-34480708636,0,0,0,0,0,0,0,[],[⟨1,1,162,5746784773⟩]⟩)
 else (if j < 717 then ⟨54504178978,-16634071270,0,0,0,2080778957,0,0,0,[],[⟨1,1,162,2077738860⟩]⟩
 else (if j < 721 then ⟨54242409780,-12553478632,0,0,0,2080778957,0,0,0,[],[⟨1,1,162,2210227496⟩]⟩
 else ⟨-10000000000000,-11071454730,0,0,0,2080778957,0,0,0,[],[⟨1,1,162,2667537224⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨81860588473,-89011420654,0,0,0,0,0,0,0,[],[⟨1,2,186,8901142065⟩]⟩
 else (if j < 769 then ⟨83093583937,-92013704731,0,0,0,0,0,0,0,[],[⟨1,2,186,10365423291⟩]⟩
 else ⟨87077279630,-77020835179,0,0,0,0,0,0,0,[],[⟨1,2,186,10000797427⟩]⟩))
 else (if j < 777 then ⟨71359420291,-48445457443,0,0,0,0,0,0,0,[],[⟨1,2,186,8134941089⟩]⟩
 else (if j < 781 then ⟨46720185994,-33463566563,0,0,0,1583544284,0,0,0,[],[⟨1,2,186,5321223161⟩]⟩
 else ⟨-10000000000000,-28116971405,0,0,0,1506259246,0,0,0,[],[⟨1,2,186,5372746519⟩]⟩))))))))

def p37_clean54 : Book := ⟨37,true,false,93093474893,-833968898161,16096292815,-9580780337822,4371428571,9999999999927,2080778957,378260870,⟨121,16,17,1,0,0,0,0⟩,p37_clean54Rates⟩
def p37_clean54Root : AcrossRates := ⟨0,138761145,555044580,1110089160,-9761732297682,9764785042871,1,84⟩

theorem p37_clean54_upper : weightedUpper p37_clean54 = -48591593224 := by decide +kernel

theorem p37_clean54_private : PrivOK p37_clean54 := by
  have a : groups.all (fun p => (p37_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_clean54Test0 : p37_clean54Keys0.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_clean54Test2 : p37_clean54Keys2.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_clean54Test4 : p37_clean54Keys4.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_clean54Test6 : p37_clean54Keys6.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_clean54Test8 : p37_clean54Keys8.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_clean54Test10 : p37_clean54Keys10.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_clean54Test12 : p37_clean54Keys12.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_clean54Test14 : p37_clean54Keys14.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_clean54Test16 : p37_clean54Keys16.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_clean54Test18 : p37_clean54Keys18.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_clean54Test20 : p37_clean54Keys20.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_clean54Test22 : p37_clean54Keys22.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_clean54Test24 : p37_clean54Keys24.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_clean54Test26 : p37_clean54Keys26.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_clean54Test28 : p37_clean54Keys28.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_clean54Test30 : p37_clean54Keys30.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_clean54Test32 : p37_clean54Keys32.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_clean54Test34 : p37_clean54Keys34.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_clean54Test36 : p37_clean54Keys36.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_clean54Test38 : p37_clean54Keys38.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_clean54Test40 : p37_clean54Keys40.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_clean54Test42 : p37_clean54Keys42.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_clean54Test44 : p37_clean54Keys44.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_clean54Test46 : p37_clean54Keys46.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_clean54Test48 : p37_clean54Keys48.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_clean54Test50 : p37_clean54Keys50.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_clean54Test52 : p37_clean54Keys52.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_clean54Test54 : p37_clean54Keys54.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_clean54Test56 : p37_clean54Keys56.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_clean54Test58 : p37_clean54Keys58.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_clean54Test60 : p37_clean54Keys60.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_clean54Test62 : p37_clean54Keys62.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_clean54Test64 : p37_clean54Keys64.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_clean54Test66 : p37_clean54Keys66.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_clean54Test68 : p37_clean54Keys68.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_clean54Test70 : p37_clean54Keys70.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_clean54Test72 : p37_clean54Keys72.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_clean54Test74 : p37_clean54Keys74.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_clean54Test76 : p37_clean54Keys76.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_clean54Test78 : p37_clean54Keys78.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_clean54Test80 : p37_clean54Keys80.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_clean54Test82 : p37_clean54Keys82.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_clean54Test84 : p37_clean54Keys84.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_clean54Test86 : p37_clean54Keys86.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_clean54Test88 : p37_clean54Keys88.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_clean54Test90 : p37_clean54Keys90.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_clean54Test92 : p37_clean54Keys92.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_clean54Test94 : p37_clean54Keys94.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_clean54Test96 : p37_clean54Keys96.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_clean54Test98 : p37_clean54Keys98.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_clean54Test100 : p37_clean54Keys100.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_clean54Test102 : p37_clean54Keys102.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_clean54Test104 : p37_clean54Keys104.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_clean54Test106 : p37_clean54Keys106.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_clean54Test108 : p37_clean54Keys108.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_clean54Test110 : p37_clean54Keys110.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_clean54Test112 : p37_clean54Keys112.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_clean54Test114 : p37_clean54Keys114.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_clean54Test116 : p37_clean54Keys116.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_clean54Test118 : p37_clean54Keys118.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_clean54Test120 : p37_clean54Keys120.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_clean54Test122 : p37_clean54Keys122.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_clean54Test124 : p37_clean54Keys124.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_clean54Test126 : p37_clean54Keys126.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_clean54Test128 : p37_clean54Keys128.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_clean54Test130 : p37_clean54Keys130.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_clean54Test132 : p37_clean54Keys132.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_clean54Test134 : p37_clean54Keys134.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_clean54Test136 : p37_clean54Keys136.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_clean54Test138 : p37_clean54Keys138.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_clean54Test140 : p37_clean54Keys140.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_clean54Test142 : p37_clean54Keys142.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_clean54Test144 : p37_clean54Keys144.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_clean54Test146 : p37_clean54Keys146.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_clean54Test148 : p37_clean54Keys148.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_clean54Test150 : p37_clean54Keys150.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_clean54Test152 : p37_clean54Keys152.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_clean54Test154 : p37_clean54Keys154.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_clean54Test156 : p37_clean54Keys156.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_clean54Test158 : p37_clean54Keys158.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel
private def p37_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_clean54Test160 : p37_clean54Keys160.all (cleanTest p37_clean54 p37_clean54Root) = true := by decide +kernel

theorem p37_clean54_checked : CleanChecked p37_clean54 p37_clean54Root := by
  apply clean_of_test
  rw [show groups = p37_clean54Keys0 ++ p37_clean54Keys2 ++ p37_clean54Keys4 ++ p37_clean54Keys6 ++ p37_clean54Keys8 ++ p37_clean54Keys10 ++ p37_clean54Keys12 ++ p37_clean54Keys14 ++ p37_clean54Keys16 ++ p37_clean54Keys18 ++ p37_clean54Keys20 ++ p37_clean54Keys22 ++ p37_clean54Keys24 ++ p37_clean54Keys26 ++ p37_clean54Keys28 ++ p37_clean54Keys30 ++ p37_clean54Keys32 ++ p37_clean54Keys34 ++ p37_clean54Keys36 ++ p37_clean54Keys38 ++ p37_clean54Keys40 ++ p37_clean54Keys42 ++ p37_clean54Keys44 ++ p37_clean54Keys46 ++ p37_clean54Keys48 ++ p37_clean54Keys50 ++ p37_clean54Keys52 ++ p37_clean54Keys54 ++ p37_clean54Keys56 ++ p37_clean54Keys58 ++ p37_clean54Keys60 ++ p37_clean54Keys62 ++ p37_clean54Keys64 ++ p37_clean54Keys66 ++ p37_clean54Keys68 ++ p37_clean54Keys70 ++ p37_clean54Keys72 ++ p37_clean54Keys74 ++ p37_clean54Keys76 ++ p37_clean54Keys78 ++ p37_clean54Keys80 ++ p37_clean54Keys82 ++ p37_clean54Keys84 ++ p37_clean54Keys86 ++ p37_clean54Keys88 ++ p37_clean54Keys90 ++ p37_clean54Keys92 ++ p37_clean54Keys94 ++ p37_clean54Keys96 ++ p37_clean54Keys98 ++ p37_clean54Keys100 ++ p37_clean54Keys102 ++ p37_clean54Keys104 ++ p37_clean54Keys106 ++ p37_clean54Keys108 ++ p37_clean54Keys110 ++ p37_clean54Keys112 ++ p37_clean54Keys114 ++ p37_clean54Keys116 ++ p37_clean54Keys118 ++ p37_clean54Keys120 ++ p37_clean54Keys122 ++ p37_clean54Keys124 ++ p37_clean54Keys126 ++ p37_clean54Keys128 ++ p37_clean54Keys130 ++ p37_clean54Keys132 ++ p37_clean54Keys134 ++ p37_clean54Keys136 ++ p37_clean54Keys138 ++ p37_clean54Keys140 ++ p37_clean54Keys142 ++ p37_clean54Keys144 ++ p37_clean54Keys146 ++ p37_clean54Keys148 ++ p37_clean54Keys150 ++ p37_clean54Keys152 ++ p37_clean54Keys154 ++ p37_clean54Keys156 ++ p37_clean54Keys158 ++ p37_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_clean54Test0, p37_clean54Test2, p37_clean54Test4, p37_clean54Test6, p37_clean54Test8, p37_clean54Test10, p37_clean54Test12, p37_clean54Test14, p37_clean54Test16, p37_clean54Test18, p37_clean54Test20, p37_clean54Test22, p37_clean54Test24, p37_clean54Test26, p37_clean54Test28, p37_clean54Test30, p37_clean54Test32, p37_clean54Test34, p37_clean54Test36, p37_clean54Test38, p37_clean54Test40, p37_clean54Test42, p37_clean54Test44, p37_clean54Test46, p37_clean54Test48, p37_clean54Test50, p37_clean54Test52, p37_clean54Test54, p37_clean54Test56, p37_clean54Test58, p37_clean54Test60, p37_clean54Test62, p37_clean54Test64, p37_clean54Test66, p37_clean54Test68, p37_clean54Test70, p37_clean54Test72, p37_clean54Test74, p37_clean54Test76, p37_clean54Test78, p37_clean54Test80, p37_clean54Test82, p37_clean54Test84, p37_clean54Test86, p37_clean54Test88, p37_clean54Test90, p37_clean54Test92, p37_clean54Test94, p37_clean54Test96, p37_clean54Test98, p37_clean54Test100, p37_clean54Test102, p37_clean54Test104, p37_clean54Test106, p37_clean54Test108, p37_clean54Test110, p37_clean54Test112, p37_clean54Test114, p37_clean54Test116, p37_clean54Test118, p37_clean54Test120, p37_clean54Test122, p37_clean54Test124, p37_clean54Test126, p37_clean54Test128, p37_clean54Test130, p37_clean54Test132, p37_clean54Test134, p37_clean54Test136, p37_clean54Test138, p37_clean54Test140, p37_clean54Test142, p37_clean54Test144, p37_clean54Test146, p37_clean54Test148, p37_clean54Test150, p37_clean54Test152, p37_clean54Test154, p37_clean54Test156, p37_clean54Test158, p37_clean54Test160]

end Erdos151.Order67.Master
