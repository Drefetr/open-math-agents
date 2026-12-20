import order67_lean.master.CleanCheck

/-! Integer prices for H = 35 at 54 ≤ E ≤ 82. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-36351970390,0,3975164108,0,29961945845,0,0,[(10,16016773445)],[]⟩
 else ⟨0,0,0,0,11446218215,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,7447098374,4450510813,0,11897609187,7672485932,9787500000,[],[]⟩
 else (if j < 57 then ⟨-6875005211,0,-60147188764,3437502605,3975164108,0,36263276971,0,0,[],[]⟩
 else ⟨-931106775623,0,0,0,3975164108,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-42754544996,0,-28548685421,7922445079,3975164108,0,11897609187,11365414842,9787500000,[],[]⟩
 else ⟨0,-1496981611356,-51246167137,0,3975164108,0,17160002380,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-1044448231417,0,0,3975164108,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-391546663529,-15052645649,7526322825,4371286362,0,11897609187,4639643917,9787500000,[],[]⟩
 else ⟨-14825333428,0,-83942407138,3437502605,3975164108,0,38260119787,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-408132988132,0,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-50704873213,0,-52343903795,7922445079,3975164108,0,11897609187,11255570113,9787500000,[],[]⟩)
 else (if j < 117 then ⟨-26820403297,-1472022443022,-75041385511,5930677366,3975164108,0,28041428559,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-929607432057,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-42754544996,-448658337524,-42809086563,7922445079,3975164108,0,11897609187,7540328318,9787500000,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-757177699676,-66140363885,0,3975164108,0,17365984710,0,0,[],[]⟩
 else ⟨0,-521474443925,0,0,3975164108,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-386243812836,-31293658060,7724383952,4042850109,0,11897609187,2841322466,9787500000,[],[]⟩
 else (if j < 169 then ⟨-33518248687,0,-107737625512,4404398063,3975164108,0,43101579112,0,0,[],[]⟩
 else ⟨-233808392301,0,0,0,3975164108,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-58655201430,0,-76139122169,7922445079,3975164108,0,17141872768,11145725385,0,[],[]⟩
 else ⟨-28575343849,-365540880208,-98836603885,5156253908,3975164108,0,43729053850,0,0,[],[]⟩)
 else (if j < 174 then ⟨-14825333428,-785115965842,0,0,3975164108,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-46902099575,-553490412273,-62484633496,7447098374,3975164108,0,11897609187,4895301165,9787500000,[],[]⟩
 else ⟨-20625015632,-796999031450,-89935582259,5156253908,3975164108,0,27529197323,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-6875005211,-460616541640,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-42754544996,-400414888160,-57069487704,7922445079,3975164108,0,12479122488,3715241795,9787500000,[],[]⟩)
 else (if j < 181 then ⟨0,-510439074229,-81034560633,0,3975164108,0,17613163506,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-347149848095,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨0,-381983963158,-47534670471,7922445079,3975164108,0,11897609187,0,9787500000,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-50277373031,0,-131532843886,3652542219,4727019953,0,43418647524,0,0,[],[]⟩
 else ⟨-146646094386,0,0,0,3975164108,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-71540998273,0,-95180873496,7447098374,3975164108,0,21969670338,9134493838,0,[],[]⟩
 else (if j < 229 then ⟨-51217551785,-392427467077,-122631822259,5384911995,4727019953,0,47577270761,0,0,[],[]⟩
 else ⟨-29650666855,-610973832772,0,0,3975164108,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-62086958366,-713786484846,-86279851870,7447098374,3975164108,0,11897609187,4785456436,0,[],[]⟩
 else ⟨-40391563355,-728710851348,-113730800633,5156253908,4727019953,0,29737953577,0,0,[],[]⟩)
 else (if j < 234 then ⟨-21700338638,-384933305927,0,0,3975164108,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-55155464503,-425188793947,-80315482436,7867522714,3975164108,0,15731218012,3385707610,9787500000,[],[]⟩
 else ⟨-32441235138,-554059649876,-104829779007,5156253908,4727019953,0,30990804998,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-13750010421,-304286244834,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-47205136286,-399206596147,-71000354660,7867522714,3975164108,0,13216215602,0,9787500000,[(9,61024849)],[]⟩)
 else (if j < 241 then ⟨0,-386932439952,-95928757380,0,3975164108,0,17915270924,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-259987550180,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨0,-374387966188,-60895335628,7508407578,4353371116,0,11897609187,0,9787500000,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-83595769198,0,-155328062260,6009901817,3975164108,0,54377646738,0,0,[],[]⟩
 else ⟨-94348715637,0,0,0,3975164108,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-75170094276,-1328103799261,-146427040633,5930677366,3975164108,0,11897609187,0,0,[],[]⟩
 else (if j < 288 then ⟨-44476000283,-407181032847,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-66744419354,-705411091998,-137526019007,5851452915,3975164108,0,30310824965,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-36525672066,-294424736787,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-58318744433,-550690611053,-128624997381,5772228465,3975164108,0,31185779316,0,0,[],[]⟩)
 else (if j < 294 then ⟨-28575343849,-251539085956,0,0,3975164108,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-70890509932,-425188793947,-94795573034,7867522714,3975164108,0,15889853271,0,9787500000,[],[]⟩
 else ⟨-49893069511,-465753458133,-119723975754,5693004014,3975164108,0,32456507195,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-20625015632,-226121096432,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨-62940181715,-399316440876,-86845244817,7867522714,3975164108,0,12983557221,2834737343,9787500000,[],[]⟩)
 else (if j < 301 then ⟨0,-406988902335,-110822954128,5613779563,3975164108,0,35134243885,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-207690171430,0,0,3975164108,0,0,0,0,[],[]⟩
 else ⟨0,-367723562017,-74470983738,7130200571,4767408616,0,11897609187,9065047156,9787500000,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨72757656850,0,-203237854062,11897609187,0,3975164108,72647336511,0,0,[],[]⟩
 else ⟨52778812895,0,0,1631250000,0,3975164108,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨80707985067,-1153638642404,-194531111829,11897609187,0,3975164108,30070062702,0,0,[],[]⟩
 else (if j < 344 then ⟨162838858563,-583775859629,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨88658313284,-357222062611,-185824369597,11897609187,0,3975164108,52831883880,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨170789186780,-269496379061,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨98251085804,-333793613831,-175475183060,11692303649,205305538,3975164108,44299316159,0,0,[],[]⟩)
 else (if j < 352 then ⟨178739514997,-153573517747,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else (if j < 353 then ⟨104558969717,-325153312040,-168410885132,11897609187,0,3975164108,34866850141,0,0,[(3,534775236)],[]⟩
 else ⟨186689843213,-91636922982,0,1631250000,0,3975164108,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨131348054738,-258656318416,-140865386096,9542764587,0,3975164108,17724365730,0,0,[],[]⟩
 else ⟨194640171430,-51294834836,0,1631250000,0,3975164108,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-152299421730,-107915107623,5376106211,0,3975164108,11897609187,0,0,[(10,5930248953)],[]⟩
 else (if j < 392 then ⟨0,-21750000000,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨64807328633,0,-226961411451,11897609187,0,3975164108,99350646713,0,0,[(10,98887715)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨54453903080,0,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else (if j < 397 then ⟨72757656850,-1230543315200,-218254669218,11897609187,0,3975164108,31127813587,0,0,[(10,553219395)],[]⟩
 else ⟨154888530346,-634408304702,0,1631250000,0,3975164108,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨87687831706,-349810105231,-202568080346,11025128357,0,3975164108,66109256630,0,0,[],[]⟩
 else (if j < 404 then ⟨162838858563,-302762929814,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨88658313284,-349682345470,-200841184754,11897609187,0,3975164108,55762928145,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨170789186780,-186914252707,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨96608641501,-330360007450,-192134442521,11897609187,0,3975164108,43343839118,0,0,[(10,1916214433)],[]⟩)
 else (if j < 412 then ⟨178739514997,-120617638310,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else (if j < 413 then ⟨123111082582,-276310999337,-164875587424,9578595079,2264091744,3975164108,31911802235,0,0,[(10,4667591275)],[]⟩
 else ⟨186689843213,-77659538386,0,1631250000,0,3975164108,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨147185085526,-225342318788,-144832503162,7563135738,4279551085,3975164108,21937681297,0,0,[(10,5937744275)],[]⟩
 else ⟨194640171430,-46370695697,0,1631250000,0,3975164108,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-180930292565,-122809304371,5217657309,6625029514,3975164108,13549901130,0,0,[(10,7471912545)],[]⟩
 else (if j < 452 then ⟨0,-21750000000,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨64807328633,-408323234984,-241978226608,11897609187,0,3168978031,114058485514,0,0,[(10,234563338)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨146938202129,-588521485638,0,1631250000,0,3168978031,0,0,0,[],[]⟩
 else ⟨72757656850,-387255935304,-233271484375,11897609187,0,3268008595,90096706203,0,0,[],[]⟩)
 else (if j < 460 then ⟨143574042129,-294135687701,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else (if j < 461 then ⟨80707985067,-366188635624,-224564742143,11897609187,0,3367039158,68837545635,0,0,[],[]⟩
 else ⟨153084770744,-192901383877,0,1634261077,0,3975164108,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨80512803098,-345121335944,-215857999910,11897609187,0,3975164108,50827045746,0,0,[(10,1920032808)],[]⟩
 else ⟨167381607246,-133548011187,0,1631250000,0,3665607008,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨108313089257,-282382333065,-188885788752,9614425571,2283183616,3975164108,43599839184,0,0,[(10,4638926881)],[]⟩
 else (if j < 472 then ⟨169140793456,-95084877724,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨145635734763,-204545541905,-160094589330,6140947037,4949883941,3975164108,37758099996,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨177091121673,-65141708141,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else ⟨150578639602,-184555292565,-146604522745,5217657309,6625029514,3975164108,30470815166,0,0,[],[]⟩)
 else (if j < 480 then ⟨149748884149,-36440412414,0,1631250000,0,3975164108,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-144316109155,-137703501118,3373959097,7993381021,3975164108,23561276027,0,0,[(9,8660707080)],[]⟩
 else ⟨0,-7612500000,0,543750000,1087500000,3975164108,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-128358856678,-214904849250,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨12091154323,-547121965841,0,18487130976,0,2277702960,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-109447129734,-206003827624,0,0,0,11897609187,0,0,[],[]⟩
 else (if j < 520 then ⟨167938530346,-147719674625,0,0,0,2376733524,0,0,0,[],[]⟩
 else ⟨0,-90535402790,-197102805998,0,0,0,11897609187,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨171784314054,-107795390124,0,513068064,0,2475764087,0,0,0,[],[]⟩
 else ⟨0,-73390125735,-188201784371,0,0,0,11897609187,0,0,[],[]⟩)
 else (if j < 528 then ⟨163754242700,-72548388628,0,0,0,3380980728,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-63264797518,-179300762745,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨158236414283,-52941458517,0,0,0,3975164108,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-53139469301,-170399741119,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨166978987008,-35950745646,0,67686000,0,3975164108,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-44101641085,-161498719492,0,0,0,11897609187,0,0,[],[]⟩
 else (if j < 540 then ⟨118131122985,-12300328217,0,0,0,3975164108,0,0,0,[],[]⟩
 else ⟨0,-36151312868,-152597697866,0,0,0,11897609187,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-5437500000,0,0,0,3975164108,0,0,0,[],[]⟩
 else ⟨37933660576,-466139191525,0,15256817694,0,1386427889,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-101496801517,-220898024372,0,0,0,11897609187,0,0,[],[]⟩
 else (if j < 580 then ⟨160959689194,-100291351850,0,872355144,0,1485458452,0,0,0,[],[]⟩
 else ⟨0,-82585074573,-211997002745,0,0,0,11897609187,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨175888858563,-58734089922,0,0,0,1584489016,0,0,0,[],[]⟩
 else ⟨0,-66527297518,-203095981119,0,0,0,11897609187,0,0,[],[]⟩)
 else (if j < 588 then ⟨134441195909,-57460868270,0,396122254,0,3975164108,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-56401969301,-194194959493,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨143183768634,-40150610235,0,198061127,0,3975164108,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-47364141085,-185293937866,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨151404840851,-26840119086,0,130375127,0,3975164108,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-39413812868,-176392916240,0,0,0,11897609187,0,0,[],[]⟩
 else (if j < 600 then ⟨159625913068,-16315097739,0,62689127,620432932,3975164108,0,0,0,[],[]⟩
 else ⟨0,-31463484651,-167491894614,0,0,0,11897609187,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-7612500000,0,0,1528125000,3975164108,0,0,0,[],[]⟩
 else ⟨196622583534,-81158331886,0,0,0,335901985,0,0,0,[],[⟨1,2,122,5462466078⟩]⟩)
 else (if j < 641 then ⟨0,-74634746356,-226891199493,0,0,0,11897609187,0,0,[],[]⟩
 else (if j < 644 then ⟨201780962529,-60731625307,0,0,0,758285604,0,0,0,[],[⟨1,2,122,4488875087⟩]⟩
 else ⟨0,-59664469301,-217990177867,0,0,0,11897609187,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨189626202058,-40188811494,0,0,0,792244508,0,0,0,[],[⟨2,1,286,1929005093⟩]⟩
 else ⟨0,-50626641085,-209089156240,0,0,0,11897609187,0,0,[],[]⟩)
 else (if j < 652 then ⟨130306122985,-32550984651,0,0,0,3975164108,0,0,0,[],[⟨2,1,286,725000000⟩]⟩
 else (if j < 653 then ⟨0,-42676312868,-200188134614,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨140651130379,-32656137336,0,0,0,3975164108,0,0,0,[],[⟨2,1,286,1523226393⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-34725984651,-191287112988,0,0,0,11897609187,0,0,[],[]⟩
 else ⟨149924792581,-28484404110,0,0,0,3975164108,0,0,0,[],[⟨2,1,286,1964337721⟩]⟩)
 else (if j < 661 then ⟨0,-26775656434,-182386091361,0,0,0,11897609187,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-8637500000,0,0,0,3975164108,0,0,0,[],[⟨2,1,286,745833333⟩]⟩
 else ⟨187773144573,-82319296802,0,35263017,0,35263017,0,0,0,[],[⟨1,2,156,2255567534⟩,⟨1,1,162,5629800543⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨192716049411,-70926363590,0,35263017,0,35263017,0,0,0,[],[⟨1,1,162,8637223922⟩]⟩
 else ⟨204076798331,-36861850002,0,0,0,0,0,0,0,[],[⟨1,1,162,6143641667⟩]⟩)
 else (if j < 717 then ⟨136142845627,-24831461024,0,0,0,3440184650,0,0,0,[],[⟨1,1,162,2603347705⟩]⟩
 else (if j < 721 then ⟨135067832972,-42543039788,0,0,2225064470,3769858570,0,0,0,[],[⟨1,1,162,3666245970⟩]⟩
 else ⟨0,-35824544798,0,0,5146948085,3975164108,0,0,0,[],[⟨1,2,156,333751278⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨154860863237,-118289840306,0,54922364,0,0,0,0,0,[],[⟨1,2,186,11697170357⟩]⟩
 else (if j < 769 then ⟨164133611211,-98758585636,0,54922364,0,0,0,0,0,[],[⟨1,2,186,11035960478⟩]⟩
 else ⟨173537532107,-78440293440,0,54922364,0,0,0,0,0,[],[⟨1,2,186,10309164139⟩]⟩))
 else (if j < 777 then ⟨176456280354,-86108104976,0,54922364,0,0,0,0,0,[],[⟨1,2,186,12824954124⟩]⟩
 else (if j < 781 then ⟨131274299585,-48528886100,0,0,0,0,0,0,0,[],[⟨1,2,186,10409399799⟩]⟩
 else ⟨0,-47495530895,0,0,0,2280504763,0,0,0,[],[⟨1,2,186,8253145077⟩]⟩))))))))

def p35_clean54 : Book := ⟨35,true,false,303283505882,-1602470550167,545241855093,-44024456322,4371428571,29080006488297,3975164108,1631250000,⟨128,15,14,0,0,0,0,0⟩,p35_clean54Rates⟩
def p35_clean54Root : AcrossRates := ⟨0,4397111735,97440799360,-44675458544,-170462257095,267198715257,1,82⟩

theorem p35_clean54_upper : weightedUpper p35_clean54 = -39071567632 := by decide +kernel

theorem p35_clean54_private : PrivOK p35_clean54 := by
  have a : groups.all (fun p => (p35_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_clean54Test0 : p35_clean54Keys0.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_clean54Test2 : p35_clean54Keys2.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_clean54Test4 : p35_clean54Keys4.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_clean54Test6 : p35_clean54Keys6.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_clean54Test8 : p35_clean54Keys8.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_clean54Test10 : p35_clean54Keys10.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_clean54Test12 : p35_clean54Keys12.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_clean54Test14 : p35_clean54Keys14.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_clean54Test16 : p35_clean54Keys16.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_clean54Test18 : p35_clean54Keys18.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_clean54Test20 : p35_clean54Keys20.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_clean54Test22 : p35_clean54Keys22.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_clean54Test24 : p35_clean54Keys24.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_clean54Test26 : p35_clean54Keys26.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_clean54Test28 : p35_clean54Keys28.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_clean54Test30 : p35_clean54Keys30.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_clean54Test32 : p35_clean54Keys32.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_clean54Test34 : p35_clean54Keys34.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_clean54Test36 : p35_clean54Keys36.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_clean54Test38 : p35_clean54Keys38.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_clean54Test40 : p35_clean54Keys40.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_clean54Test42 : p35_clean54Keys42.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_clean54Test44 : p35_clean54Keys44.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_clean54Test46 : p35_clean54Keys46.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_clean54Test48 : p35_clean54Keys48.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_clean54Test50 : p35_clean54Keys50.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_clean54Test52 : p35_clean54Keys52.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_clean54Test54 : p35_clean54Keys54.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_clean54Test56 : p35_clean54Keys56.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_clean54Test58 : p35_clean54Keys58.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_clean54Test60 : p35_clean54Keys60.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_clean54Test62 : p35_clean54Keys62.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_clean54Test64 : p35_clean54Keys64.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_clean54Test66 : p35_clean54Keys66.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_clean54Test68 : p35_clean54Keys68.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_clean54Test70 : p35_clean54Keys70.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_clean54Test72 : p35_clean54Keys72.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_clean54Test74 : p35_clean54Keys74.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_clean54Test76 : p35_clean54Keys76.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_clean54Test78 : p35_clean54Keys78.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_clean54Test80 : p35_clean54Keys80.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_clean54Test82 : p35_clean54Keys82.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_clean54Test84 : p35_clean54Keys84.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_clean54Test86 : p35_clean54Keys86.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_clean54Test88 : p35_clean54Keys88.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_clean54Test90 : p35_clean54Keys90.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_clean54Test92 : p35_clean54Keys92.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_clean54Test94 : p35_clean54Keys94.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_clean54Test96 : p35_clean54Keys96.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_clean54Test98 : p35_clean54Keys98.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_clean54Test100 : p35_clean54Keys100.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_clean54Test102 : p35_clean54Keys102.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_clean54Test104 : p35_clean54Keys104.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_clean54Test106 : p35_clean54Keys106.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_clean54Test108 : p35_clean54Keys108.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_clean54Test110 : p35_clean54Keys110.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_clean54Test112 : p35_clean54Keys112.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_clean54Test114 : p35_clean54Keys114.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_clean54Test116 : p35_clean54Keys116.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_clean54Test118 : p35_clean54Keys118.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_clean54Test120 : p35_clean54Keys120.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_clean54Test122 : p35_clean54Keys122.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_clean54Test124 : p35_clean54Keys124.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_clean54Test126 : p35_clean54Keys126.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_clean54Test128 : p35_clean54Keys128.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_clean54Test130 : p35_clean54Keys130.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_clean54Test132 : p35_clean54Keys132.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_clean54Test134 : p35_clean54Keys134.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_clean54Test136 : p35_clean54Keys136.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_clean54Test138 : p35_clean54Keys138.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_clean54Test140 : p35_clean54Keys140.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_clean54Test142 : p35_clean54Keys142.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_clean54Test144 : p35_clean54Keys144.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_clean54Test146 : p35_clean54Keys146.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_clean54Test148 : p35_clean54Keys148.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_clean54Test150 : p35_clean54Keys150.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_clean54Test152 : p35_clean54Keys152.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_clean54Test154 : p35_clean54Keys154.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_clean54Test156 : p35_clean54Keys156.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_clean54Test158 : p35_clean54Keys158.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel
private def p35_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_clean54Test160 : p35_clean54Keys160.all (cleanTest p35_clean54 p35_clean54Root) = true := by decide +kernel

theorem p35_clean54_checked : CleanChecked p35_clean54 p35_clean54Root := by
  apply clean_of_test
  rw [show groups = p35_clean54Keys0 ++ p35_clean54Keys2 ++ p35_clean54Keys4 ++ p35_clean54Keys6 ++ p35_clean54Keys8 ++ p35_clean54Keys10 ++ p35_clean54Keys12 ++ p35_clean54Keys14 ++ p35_clean54Keys16 ++ p35_clean54Keys18 ++ p35_clean54Keys20 ++ p35_clean54Keys22 ++ p35_clean54Keys24 ++ p35_clean54Keys26 ++ p35_clean54Keys28 ++ p35_clean54Keys30 ++ p35_clean54Keys32 ++ p35_clean54Keys34 ++ p35_clean54Keys36 ++ p35_clean54Keys38 ++ p35_clean54Keys40 ++ p35_clean54Keys42 ++ p35_clean54Keys44 ++ p35_clean54Keys46 ++ p35_clean54Keys48 ++ p35_clean54Keys50 ++ p35_clean54Keys52 ++ p35_clean54Keys54 ++ p35_clean54Keys56 ++ p35_clean54Keys58 ++ p35_clean54Keys60 ++ p35_clean54Keys62 ++ p35_clean54Keys64 ++ p35_clean54Keys66 ++ p35_clean54Keys68 ++ p35_clean54Keys70 ++ p35_clean54Keys72 ++ p35_clean54Keys74 ++ p35_clean54Keys76 ++ p35_clean54Keys78 ++ p35_clean54Keys80 ++ p35_clean54Keys82 ++ p35_clean54Keys84 ++ p35_clean54Keys86 ++ p35_clean54Keys88 ++ p35_clean54Keys90 ++ p35_clean54Keys92 ++ p35_clean54Keys94 ++ p35_clean54Keys96 ++ p35_clean54Keys98 ++ p35_clean54Keys100 ++ p35_clean54Keys102 ++ p35_clean54Keys104 ++ p35_clean54Keys106 ++ p35_clean54Keys108 ++ p35_clean54Keys110 ++ p35_clean54Keys112 ++ p35_clean54Keys114 ++ p35_clean54Keys116 ++ p35_clean54Keys118 ++ p35_clean54Keys120 ++ p35_clean54Keys122 ++ p35_clean54Keys124 ++ p35_clean54Keys126 ++ p35_clean54Keys128 ++ p35_clean54Keys130 ++ p35_clean54Keys132 ++ p35_clean54Keys134 ++ p35_clean54Keys136 ++ p35_clean54Keys138 ++ p35_clean54Keys140 ++ p35_clean54Keys142 ++ p35_clean54Keys144 ++ p35_clean54Keys146 ++ p35_clean54Keys148 ++ p35_clean54Keys150 ++ p35_clean54Keys152 ++ p35_clean54Keys154 ++ p35_clean54Keys156 ++ p35_clean54Keys158 ++ p35_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_clean54Test0, p35_clean54Test2, p35_clean54Test4, p35_clean54Test6, p35_clean54Test8, p35_clean54Test10, p35_clean54Test12, p35_clean54Test14, p35_clean54Test16, p35_clean54Test18, p35_clean54Test20, p35_clean54Test22, p35_clean54Test24, p35_clean54Test26, p35_clean54Test28, p35_clean54Test30, p35_clean54Test32, p35_clean54Test34, p35_clean54Test36, p35_clean54Test38, p35_clean54Test40, p35_clean54Test42, p35_clean54Test44, p35_clean54Test46, p35_clean54Test48, p35_clean54Test50, p35_clean54Test52, p35_clean54Test54, p35_clean54Test56, p35_clean54Test58, p35_clean54Test60, p35_clean54Test62, p35_clean54Test64, p35_clean54Test66, p35_clean54Test68, p35_clean54Test70, p35_clean54Test72, p35_clean54Test74, p35_clean54Test76, p35_clean54Test78, p35_clean54Test80, p35_clean54Test82, p35_clean54Test84, p35_clean54Test86, p35_clean54Test88, p35_clean54Test90, p35_clean54Test92, p35_clean54Test94, p35_clean54Test96, p35_clean54Test98, p35_clean54Test100, p35_clean54Test102, p35_clean54Test104, p35_clean54Test106, p35_clean54Test108, p35_clean54Test110, p35_clean54Test112, p35_clean54Test114, p35_clean54Test116, p35_clean54Test118, p35_clean54Test120, p35_clean54Test122, p35_clean54Test124, p35_clean54Test126, p35_clean54Test128, p35_clean54Test130, p35_clean54Test132, p35_clean54Test134, p35_clean54Test136, p35_clean54Test138, p35_clean54Test140, p35_clean54Test142, p35_clean54Test144, p35_clean54Test146, p35_clean54Test148, p35_clean54Test150, p35_clean54Test152, p35_clean54Test154, p35_clean54Test156, p35_clean54Test158, p35_clean54Test160]

end Erdos151.Order67.Master
