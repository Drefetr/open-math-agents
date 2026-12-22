import order67_lean.master.AcrossCheck

/-! Integer prices for H = 36 at 48 ≤ E ≤ 84. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_e48Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,195105033,394523858,0,1284143844,0,0,[],[]⟩
 else ⟨0,0,0,0,1915665061,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1107332717,176811127,0,1284143844,4075708615,1100694723,[],[]⟩
 else (if j < 57 then ⟨0,0,-2476328895,274377097,544447100,0,1284143844,0,0,[],[]⟩
 else ⟨-232994966550,0,0,6637994,176811127,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-5928373018,0,-2568287688,1107332717,176811127,0,1284143844,4075708615,0,[],[]⟩
 else ⟨0,-28196771023,-479773060,239886530,544447100,0,1284143844,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-233702211057,0,6637994,176811127,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-42714233298,-2214665434,1107332717,176811127,0,1284143844,2717139077,1100694723,[],[]⟩
 else ⟨-1869662006,0,-5343734116,349794305,585036698,0,1284143844,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-107797483275,0,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨-7355259986,0,-5136575375,1107332717,176811127,0,1284143844,4075708615,0,[],[]⟩)
 else (if j < 117 then ⟨-646067733,-32318175328,-3439939813,323033867,585036698,0,1284143844,0,0,[],[]⟩
 else (if j < 118 then ⟨-548754193,-215753456864,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨-4849617805,-44120310811,-4782953122,970828817,176811127,0,1284143844,806084475,964190823,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-28423379986,-1280270979,260493184,541664599,0,1284143844,0,0,[],[]⟩
 else ⟨0,-108504727782,0,6637994,176811127,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-42360611044,-4429330868,1107332717,176811127,0,1284143844,1358569538,1100694723,[],[]⟩
 else (if j < 169 then ⟨-4666160988,0,-8729723970,442036842,546456120,0,1284143844,0,0,[],[]⟩
 else ⟨-66064988850,0,0,6637994,176811127,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-6474170685,0,-7704863063,756107240,176811127,0,1284143844,0,0,[(8,105181008)],[]⟩
 else ⟨-3716166489,-41340895071,-7860871718,506798220,562286057,0,1284143844,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2186402586,-194529405884,0,6637994,176811127,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-6240100841,-47756582059,-7351240809,903549882,176811127,0,1284143844,0,0,[(9,15091180)],[]⟩
 else ⟨-1234987438,-30451383795,-2668580881,227109816,625626295,0,1284143844,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-1097508386,-99255973589,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨-5768128898,-45229681589,-6997618556,1021254761,176811127,0,1284143844,153478159,1014616768,[],[]⟩)
 else (if j < 181 then ⟨0,-26879878095,-1170630200,105542040,239743378,0,1284143844,0,161836297,[],[]⟩
 else (if j < 182 then ⟨0,-66772233357,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨0,-42006988791,-6643996303,1107332717,176811127,0,1284143844,0,1100694723,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-9610401418,0,-16767064607,811573313,472570531,0,1284143844,0,0,[],[]⟩
 else ⟨-45198741638,0,0,6637994,176811127,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-7769592687,0,-10273150750,655412073,176811127,0,1284143844,0,0,[(8,281397551)],[]⟩
 else (if j < 229 then ⟨-4611713670,-40836331438,-7598107998,329751662,650385957,0,1284143844,0,0,[],[]⟩
 else ⟨-3824050980,-170030058117,0,6637994,176811127,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-7404376703,-48279367363,-9919528497,797228248,176811127,0,1284143844,0,0,[(8,203040436)],[]⟩
 else ⟨-3431197618,-38510387976,-6103193471,349794305,666215893,0,1284143844,0,0,[],[]⟩)
 else (if j < 234 then ⟨-2735156780,-88369571002,0,6637994,176811127,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-7118311272,-48755126018,-9565906244,948938244,176811127,0,1284143844,0,0,[(8,107369136)],[]⟩
 else ⟨-1961085848,-30093558029,-2930632729,199775118,666215893,0,1284143844,0,0,[(5,42067709)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-1646262579,-60423479164,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨-6476053356,-45759939122,-9212283990,1045357377,176811127,0,1284143844,0,1038719383,[(6,144609128)],[]⟩)
 else (if j < 241 then ⟨0,-28876597912,-2881266816,301706492,536099598,0,1284143844,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-45905986144,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨0,-41940891173,-8858661737,1104027836,176811127,0,1284143844,0,1097389842,[(6,234139645)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-11302482155,0,-18004434976,737633462,546510382,0,1284143844,0,0,[],[]⟩
 else ⟨-32678993310,0,0,6637994,176811127,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-7276408979,-45178763268,-10703781854,382929565,702162076,0,1284143844,0,0,[],[]⟩
 else (if j < 288 then ⟨-5461699373,-142255413564,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨-5329437550,-40277007996,-7285728439,275983368,754315793,0,1284143844,0,846850040,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-4372805173,-75845520022,0,47227591,176811127,0,0,0,0,[],[]⟩
 else ⟨-4234485676,-38312573041,-6179363041,317987226,749872696,0,1380509834,0,884410801,[],[]⟩)
 else (if j < 294 then ⟨-3283910973,-52982959375,0,6637994,176811127,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-9212283990,-52239804436,-11780571678,1107332717,176811127,0,1581817942,0,1100694723,[],[]⟩
 else ⟨-3432116269,-31608181930,-3989128668,257551769,706805490,0,1284143844,0,780908138,[(3,65261666)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-2930288719,-40823413965,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨-8858661737,-47123396613,-11426949425,1107332717,176811127,0,1284143844,0,1100694723,[],[]⟩)
 else (if j < 301 then ⟨0,-29237023058,-3414132368,322313146,600225189,0,1284143844,0,739089215,[],[]⟩
 else (if j < 302 then ⟨0,-33386237817,0,6637994,176811127,0,0,0,0,[],[]⟩
 else ⟨0,-42006988791,-11073327171,1107332717,176811127,0,1284143844,0,1100694723,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨14017373714,0,-11213412168,452670618,762810188,148306315,1284143844,0,0,[],[]⟩
 else ⟨-8543102855,0,0,183449121,0,176811127,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨14456945036,-23718267512,-10007637067,490770878,741052112,176811127,1284143844,0,0,[],[]⟩
 else (if j < 344 then ⟨16915519092,-136543457096,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨16151585198,-20079580234,-7902996123,428997155,744262532,176811127,1284143844,0,0,[(4,121306162)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨18115969470,-62568492012,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨17587096346,-16952368120,-6101415207,399614558,697190545,176811127,1284143844,0,0,[(6,103150654)],[]⟩)
 else (if j < 352 then ⟨19376650281,-36848871524,0,175920316,7528804,176811127,0,0,0,[],[]⟩
 else (if j < 353 then ⟨20465544481,-10421943133,-2778594978,189864839,791334518,176811127,1284143844,0,0,[(4,254793368)],[]⟩
 else ⟨20465544481,-23754671030,0,183449121,0,176811127,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨21152990132,-8664556728,-1817951959,253990430,697190545,176811127,1284143844,0,0,[(8,108961550)],[]⟩
 else ⟨21554438682,-15269855669,0,183449121,0,176811127,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7136654188,-763164967,271044034,791334518,176811127,1284143844,0,0,[(4,204588825)],[]⟩
 else (if j < 392 then ⟨0,-9250347362,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨8442716585,0,-28105508502,1215480806,0,0,4826300958,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5364878788,0,0,183449121,0,176811127,0,0,0,[],[]⟩
 else (if j < 397 then ⟨16289865481,-23356334944,-11636065829,384643491,781382119,0,1284143844,0,0,[],[]⟩
 else ⟨17899420449,-127976806044,0,183449121,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨14005755005,-22894397195,-10463517847,466591345,756477526,176811127,1284143844,0,0,[],[]⟩
 else (if j < 404 then ⟨16270892800,-60161552263,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨15102489669,-20806814089,-9013122828,479555809,736403958,176811127,1284143844,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨17471343178,-36520419249,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨16272913363,-18558841707,-7512872078,483309145,726894280,176811127,1284143844,0,0,[],[]⟩)
 else (if j < 412 then ⟨18671793556,-24099627553,0,183449121,0,176811127,0,0,0,[],[]⟩
 else (if j < 413 then ⟨19578330693,-11121121494,-4106456084,220188276,887755768,176811127,1284143844,0,0,[],[]⟩
 else ⟨19985771421,-15871800917,0,169258185,14190936,176811127,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨20377733718,-8759686323,-3331452655,270319195,758278817,176811127,1689142060,0,0,[],[]⟩
 else ⟨21074665621,-10150560923,0,166475684,16973437,176811127,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-10311678483,-2977830402,428047948,856095896,176811127,1284143844,0,0,[(4,55055473)],[]⟩
 else (if j < 452 then ⟨0,-6072123295,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨7667352826,-43916692931,-29190394965,1231822990,0,0,4489729838,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨16054343778,-119963468691,0,183449121,0,0,0,0,0,[],[]⟩
 else ⟨15645239189,-23416902376,-12463225421,384643491,788616195,0,5082588749,0,0,[],[]⟩)
 else (if j < 460 then ⟨17254794156,-55555913591,0,183449121,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨16588580219,-20786588346,-11280669684,416782160,768692521,0,3826085588,0,0,[],[]⟩
 else ⟨18455244534,-33286428306,0,183449121,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨15170103257,-18777571736,-9041837001,390525824,807163851,176811127,3057770257,0,0,[(2,59063798)],[]⟩
 else ⟨16826716885,-23496382868,0,183449121,0,176811127,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨18151423749,-12232404795,-6253362596,167917060,968347082,176811127,2541095877,0,0,[(2,118556446)],[]⟩
 else (if j < 472 then ⟨18027167264,-16293482045,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨19505998361,-9702956800,-5899740343,148651531,1015072256,176811127,1894908530,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨19227617642,-11091398038,0,183449121,0,176811127,0,0,0,[],[]⟩
 else ⟨18602014868,-11918751039,-5546118089,411705765,872438079,176811127,1823439018,0,0,[(2,211458351)],[]⟩)
 else (if j < 480 then ⟨5635804287,-4919457391,0,183449121,0,176811127,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-3965384958,-5192495836,0,1284143844,176811127,1284143844,0,0,[(2,858058753)],[]⟩
 else ⟨0,-1211892117,0,0,183449121,176811127,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-17902473642,-12800969007,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨-21664088877,-130008770290,0,4817674916,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-14980563701,-11088777215,0,0,0,1284143844,0,0,[],[]⟩
 else (if j < 520 then ⟨18077760828,-28847328419,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-12058653760,-9376585423,0,0,0,1284143844,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨19278211206,-18616619080,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9136743819,-8821650284,0,0,0,1284143844,0,0,[],[]⟩)
 else (if j < 528 then ⟨20478661585,-11998013326,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-6861881385,-8468028030,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨17937331101,-8615043297,0,0,0,176811127,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-4866729649,-8114405777,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨13470156174,-3646546191,0,0,0,176811127,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-3031862235,-7760783523,0,0,0,1284143844,0,0,[],[]⟩
 else (if j < 540 then ⟨13646230276,-1617373221,0,0,0,176811127,0,0,0,[],[]⟩
 else ⟨0,-1414489014,-7407161270,0,0,0,1284143844,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,176811127,0,0,0,[],[]⟩
 else ⟨-49478514015,-211549797954,0,8213899772,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-14626941448,-11944873111,0,0,0,1284143844,0,0,[],[]⟩
 else (if j < 580 then ⟨9539014315,-35517092399,0,986765028,0,0,0,0,0,[],[]⟩
 else ⟨0,-11705031507,-11389937971,0,0,0,1284143844,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨16395889248,-13716403237,0,185964300,0,46873829,0,0,0,[],[]⟩
 else ⟨0,-8783121566,-11036315718,0,0,0,1284143844,0,0,[],[]⟩)
 else (if j < 588 then ⟨19834035292,-7722254806,0,0,565245922,0,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-6508259131,-10682693464,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨19701406848,-5633519129,0,0,710286776,83317426,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-4513107396,-10329071211,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨18139608395,-4203943525,0,11386675,811102879,176811127,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2678239981,-9975448958,0,0,0,1284143844,0,0,[],[]⟩
 else (if j < 600 then ⟨18473462288,-2317073136,0,16328765,834766554,176811127,0,0,0,[],[]⟩
 else ⟨0,-1060866760,-9621826704,0,0,0,1284143844,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-217494194,0,0,740622581,176811127,0,0,0,[],[]⟩
 else ⟨18332516130,-20476727138,0,294608404,0,0,0,0,0,[],[⟨1,2,122,650145852⟩]⟩)
 else (if j < 641 then ⟨0,-11351409254,-13604603405,0,0,0,1284143844,0,0,[],[]⟩
 else (if j < 644 then ⟨20375425205,-9058585659,0,8581488,0,0,0,0,0,[],[⟨1,2,122,524345076⟩]⟩
 else ⟨0,-8429499313,-13250981152,0,0,0,1284143844,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨21229664472,-5292058022,0,0,0,0,0,0,0,[],[⟨1,2,122,405032797⟩]⟩
 else ⟨0,-6154636878,-12897358899,0,0,0,1284143844,0,0,[],[]⟩)
 else (if j < 652 then ⟨16718385282,-5466938257,0,0,0,176811127,0,0,0,[],[⟨2,1,286,367172625⟩]⟩
 else (if j < 653 then ⟨0,-4159485143,-12543736645,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨17305996894,-4213410314,0,0,0,176811127,0,0,0,[],[⟨2,1,286,445169078⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2324617728,-12190114392,0,0,0,1284143844,0,0,[],[]⟩
 else ⟨14376907343,-1787768674,0,0,0,176811127,0,0,0,[],[⟨2,1,286,397767720⟩]⟩)
 else (if j < 661 then ⟨0,-707244507,-11836492138,0,0,0,1284143844,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1377194933,0,0,0,176811127,0,0,0,[],[⟨2,1,286,480310045⟩]⟩
 else ⟨18748638417,-14309306188,0,0,0,0,0,0,0,[],[⟨1,1,162,1430930619⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨21093895424,-11447444951,0,0,0,0,0,0,0,[],[⟨1,2,156,823615966⟩,⟨1,1,162,607314653⟩]⟩
 else ⟨19800285745,-8585583713,0,0,0,0,0,0,0,[],[⟨1,1,162,1430930619⟩]⟩)
 else (if j < 717 then ⟨15694709023,-4688035772,0,0,0,176811127,0,0,0,[],[⟨1,1,162,969442398⟩]⟩
 else (if j < 721 then ⟨12324664112,-2146906293,0,0,915541023,89879171,0,0,0,[],[⟨1,2,156,25708545⟩]⟩
 else ⟨0,-3248341862,0,0,1110541924,176811127,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨16242917017,-14450026862,0,0,0,0,0,0,0,[],[⟨1,2,186,1445002686⟩]⟩
 else (if j < 769 then ⟨16314250893,-12999607511,0,0,0,0,0,0,0,[],[⟨1,2,186,1586146875⟩]⟩
 else ⟨15972824158,-13458524440,0,8581488,0,0,0,0,0,[],[⟨1,2,186,1899345419⟩]⟩))
 else (if j < 777 then ⟨13071775708,-9122108359,0,15815564,0,0,0,0,0,[],[⟨1,2,186,1660973689⟩]⟩
 else (if j < 781 then ⟨8640147015,-5341802250,0,15815564,0,0,0,0,0,[],[⟨1,2,186,1390951824⟩]⟩
 else ⟨0,-3938778589,0,15815564,0,0,0,0,0,[],[⟨1,2,186,1290735849⟩]⟩))))))))

def p36_e48 : Book := ⟨36,true,false,-134675420289,-275855768795,-2431525568,7741874516,35353183126,1787910939216,176811127,183449121,⟨81,24,10,0,0,0,1,0⟩,p36_e48Rates⟩
def p36_e48Root : AcrossRates := ⟨0,0,-9146473230,9146473230,0,0,3,84⟩

theorem p36_e48_upper : weightedUpper p36_e48 = -11266780879 := by decide +kernel

theorem p36_e48_private : PrivOK p36_e48 := by
  have a : groups.all (fun p => (p36_e48.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_e48Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_e48Test0 : p36_e48Keys0.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_e48Test2 : p36_e48Keys2.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_e48Test4 : p36_e48Keys4.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_e48Test6 : p36_e48Keys6.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_e48Test8 : p36_e48Keys8.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_e48Test10 : p36_e48Keys10.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_e48Test12 : p36_e48Keys12.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_e48Test14 : p36_e48Keys14.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_e48Test16 : p36_e48Keys16.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_e48Test18 : p36_e48Keys18.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_e48Test20 : p36_e48Keys20.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_e48Test22 : p36_e48Keys22.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_e48Test24 : p36_e48Keys24.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_e48Test26 : p36_e48Keys26.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_e48Test28 : p36_e48Keys28.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_e48Test30 : p36_e48Keys30.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_e48Test32 : p36_e48Keys32.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_e48Test34 : p36_e48Keys34.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_e48Test36 : p36_e48Keys36.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_e48Test38 : p36_e48Keys38.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_e48Test40 : p36_e48Keys40.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_e48Test42 : p36_e48Keys42.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_e48Test44 : p36_e48Keys44.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_e48Test46 : p36_e48Keys46.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_e48Test48 : p36_e48Keys48.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_e48Test50 : p36_e48Keys50.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_e48Test52 : p36_e48Keys52.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_e48Test54 : p36_e48Keys54.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_e48Test56 : p36_e48Keys56.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_e48Test58 : p36_e48Keys58.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_e48Test60 : p36_e48Keys60.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_e48Test62 : p36_e48Keys62.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_e48Test64 : p36_e48Keys64.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_e48Test66 : p36_e48Keys66.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_e48Test68 : p36_e48Keys68.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_e48Test70 : p36_e48Keys70.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_e48Test72 : p36_e48Keys72.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_e48Test74 : p36_e48Keys74.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_e48Test76 : p36_e48Keys76.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_e48Test78 : p36_e48Keys78.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_e48Test80 : p36_e48Keys80.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_e48Test82 : p36_e48Keys82.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_e48Test84 : p36_e48Keys84.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_e48Test86 : p36_e48Keys86.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_e48Test88 : p36_e48Keys88.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_e48Test90 : p36_e48Keys90.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_e48Test92 : p36_e48Keys92.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_e48Test94 : p36_e48Keys94.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_e48Test96 : p36_e48Keys96.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_e48Test98 : p36_e48Keys98.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_e48Test100 : p36_e48Keys100.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_e48Test102 : p36_e48Keys102.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_e48Test104 : p36_e48Keys104.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_e48Test106 : p36_e48Keys106.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_e48Test108 : p36_e48Keys108.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_e48Test110 : p36_e48Keys110.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_e48Test112 : p36_e48Keys112.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_e48Test114 : p36_e48Keys114.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_e48Test116 : p36_e48Keys116.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_e48Test118 : p36_e48Keys118.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_e48Test120 : p36_e48Keys120.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_e48Test122 : p36_e48Keys122.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_e48Test124 : p36_e48Keys124.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_e48Test126 : p36_e48Keys126.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_e48Test128 : p36_e48Keys128.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_e48Test130 : p36_e48Keys130.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_e48Test132 : p36_e48Keys132.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_e48Test134 : p36_e48Keys134.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_e48Test136 : p36_e48Keys136.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_e48Test138 : p36_e48Keys138.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_e48Test140 : p36_e48Keys140.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_e48Test142 : p36_e48Keys142.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_e48Test144 : p36_e48Keys144.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_e48Test146 : p36_e48Keys146.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_e48Test148 : p36_e48Keys148.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_e48Test150 : p36_e48Keys150.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_e48Test152 : p36_e48Keys152.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_e48Test154 : p36_e48Keys154.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_e48Test156 : p36_e48Keys156.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_e48Test158 : p36_e48Keys158.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel
private def p36_e48Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_e48Test160 : p36_e48Keys160.all (acrossTest p36_e48 p36_e48Root) = true := by decide +kernel

theorem p36_e48_checked : AcrossChecked p36_e48 p36_e48Root := by
  apply across_of_test
  rw [show groups = p36_e48Keys0 ++ p36_e48Keys2 ++ p36_e48Keys4 ++ p36_e48Keys6 ++ p36_e48Keys8 ++ p36_e48Keys10 ++ p36_e48Keys12 ++ p36_e48Keys14 ++ p36_e48Keys16 ++ p36_e48Keys18 ++ p36_e48Keys20 ++ p36_e48Keys22 ++ p36_e48Keys24 ++ p36_e48Keys26 ++ p36_e48Keys28 ++ p36_e48Keys30 ++ p36_e48Keys32 ++ p36_e48Keys34 ++ p36_e48Keys36 ++ p36_e48Keys38 ++ p36_e48Keys40 ++ p36_e48Keys42 ++ p36_e48Keys44 ++ p36_e48Keys46 ++ p36_e48Keys48 ++ p36_e48Keys50 ++ p36_e48Keys52 ++ p36_e48Keys54 ++ p36_e48Keys56 ++ p36_e48Keys58 ++ p36_e48Keys60 ++ p36_e48Keys62 ++ p36_e48Keys64 ++ p36_e48Keys66 ++ p36_e48Keys68 ++ p36_e48Keys70 ++ p36_e48Keys72 ++ p36_e48Keys74 ++ p36_e48Keys76 ++ p36_e48Keys78 ++ p36_e48Keys80 ++ p36_e48Keys82 ++ p36_e48Keys84 ++ p36_e48Keys86 ++ p36_e48Keys88 ++ p36_e48Keys90 ++ p36_e48Keys92 ++ p36_e48Keys94 ++ p36_e48Keys96 ++ p36_e48Keys98 ++ p36_e48Keys100 ++ p36_e48Keys102 ++ p36_e48Keys104 ++ p36_e48Keys106 ++ p36_e48Keys108 ++ p36_e48Keys110 ++ p36_e48Keys112 ++ p36_e48Keys114 ++ p36_e48Keys116 ++ p36_e48Keys118 ++ p36_e48Keys120 ++ p36_e48Keys122 ++ p36_e48Keys124 ++ p36_e48Keys126 ++ p36_e48Keys128 ++ p36_e48Keys130 ++ p36_e48Keys132 ++ p36_e48Keys134 ++ p36_e48Keys136 ++ p36_e48Keys138 ++ p36_e48Keys140 ++ p36_e48Keys142 ++ p36_e48Keys144 ++ p36_e48Keys146 ++ p36_e48Keys148 ++ p36_e48Keys150 ++ p36_e48Keys152 ++ p36_e48Keys154 ++ p36_e48Keys156 ++ p36_e48Keys158 ++ p36_e48Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_e48Test0, p36_e48Test2, p36_e48Test4, p36_e48Test6, p36_e48Test8, p36_e48Test10, p36_e48Test12, p36_e48Test14, p36_e48Test16, p36_e48Test18, p36_e48Test20, p36_e48Test22, p36_e48Test24, p36_e48Test26, p36_e48Test28, p36_e48Test30, p36_e48Test32, p36_e48Test34, p36_e48Test36, p36_e48Test38, p36_e48Test40, p36_e48Test42, p36_e48Test44, p36_e48Test46, p36_e48Test48, p36_e48Test50, p36_e48Test52, p36_e48Test54, p36_e48Test56, p36_e48Test58, p36_e48Test60, p36_e48Test62, p36_e48Test64, p36_e48Test66, p36_e48Test68, p36_e48Test70, p36_e48Test72, p36_e48Test74, p36_e48Test76, p36_e48Test78, p36_e48Test80, p36_e48Test82, p36_e48Test84, p36_e48Test86, p36_e48Test88, p36_e48Test90, p36_e48Test92, p36_e48Test94, p36_e48Test96, p36_e48Test98, p36_e48Test100, p36_e48Test102, p36_e48Test104, p36_e48Test106, p36_e48Test108, p36_e48Test110, p36_e48Test112, p36_e48Test114, p36_e48Test116, p36_e48Test118, p36_e48Test120, p36_e48Test122, p36_e48Test124, p36_e48Test126, p36_e48Test128, p36_e48Test130, p36_e48Test132, p36_e48Test134, p36_e48Test136, p36_e48Test138, p36_e48Test140, p36_e48Test142, p36_e48Test144, p36_e48Test146, p36_e48Test148, p36_e48Test150, p36_e48Test152, p36_e48Test154, p36_e48Test156, p36_e48Test158, p36_e48Test160]

end Erdos151.Order67.Master
