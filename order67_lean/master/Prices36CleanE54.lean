import order67_lean.master.CleanCheck

/-! Integer prices for H = 36 at 54 ≤ E ≤ 84. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-48753702382,0,13447104070,0,113170680349,0,0,[(11,40597487344)],[]⟩
 else ⟨0,0,0,0,37215039923,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,29721110386,15344196222,0,45065306608,33819504269,7829112034,[],[]⟩
 else (if j < 57 then ⟨-21078801692,0,-138884315598,10539400846,13447104070,0,132690618132,0,0,[],[]⟩
 else ⟨-3076788645264,0,0,0,13447104070,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-189709215231,0,-109101534740,31618202539,13447104070,0,45065306608,50893333640,7829112034,[],[]⟩
 else ⟨0,-5420847666517,-108195923154,0,13447104070,0,66669622049,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-3458971179187,0,0,13447104070,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1446009919247,-60074584823,30037292412,15028014197,0,45065306608,23178700230,7829112034,[(9,281050689)],[]⟩
 else ⟨-47973009832,0,-229014928815,10539400846,13447104070,0,45065306608,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-1365497263810,0,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-216603423371,0,-199232147956,31618202539,13447104070,0,45065306608,48996241488,0,[],[]⟩)
 else (if j < 117 then ⟨-131969261857,-5380860904442,-198326536371,24400708367,13447104070,0,112582678606,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-3113177061543,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-189709215231,-1681707097937,-166014299309,31618202539,13447104070,0,45065306608,32664160992,7829112034,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-2738092555905,-167638143927,0,13447104070,0,67326658529,0,0,[],[]⟩
 else ⟨0,-1747679797733,0,0,13447104070,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1425684872990,-122170450226,30542612556,14270033979,0,45065306608,17130889147,7829112034,[(8,954541968)],[]⟩
 else (if j < 169 then ⟨-203463871558,0,-322939726336,26613982544,13447104070,0,45065306608,0,0,[],[]⟩
 else ⟨-795066803325,0,0,0,13447104070,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-228320894292,0,-270391839650,29721110386,13447104070,0,45065306608,41407872878,0,[],[]⟩
 else ⟨-170246022910,-5276412839544,-291302787816,25823527481,13447104070,0,117568703741,0,0,[],[]⟩)
 else (if j < 174 then ⟨-47973009832,-2671436924235,0,0,13447104070,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-216603423371,-2209329420411,-256144912526,31618202539,13447104070,0,45065306608,32664160992,7829112034,[],[]⟩
 else ⟨-63236405077,-2841175924638,-257768757143,15809101269,13447104070,0,97354744046,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-21078801692,-1564243338065,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-189709215231,-1482730601206,-222927063879,31618202539,13447104070,0,45065306608,91342981248,7829112034,[(7,10715842965)],[]⟩)
 else (if j < 181 then ⟨0,-1843402828049,-227080364699,0,13447104070,0,68115102304,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-1177249337248,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨0,-1416505424709,-189709215231,31618202539,13447104070,0,45065306608,0,7829112034,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-240366519685,0,-413070339553,26613982544,13447104070,0,210380363725,0,0,[],[]⟩
 else ⟨-509851573083,0,0,0,13447104070,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-259009286736,0,-360522452867,29721110386,13447104070,0,45065306608,1886811070120,0,[(6,307567199540)],[]⟩
 else (if j < 229 then ⟨-208729581165,-1516102637543,-381433401032,25823527481,13447104070,0,197338434564,0,0,[],[]⟩
 else ⟨-95946019664,-2133750767264,0,0,13447104070,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-234012170749,-2828738704828,-330466424473,30037292412,13447104070,0,45065306608,26340520484,0,[],[]⟩
 else ⟨-177092642645,-2916716862456,-349796462512,25033072418,13447104070,0,122024715687,0,0,[],[]⟩)
 else (if j < 234 then ⟨-69051811524,-1332833868565,0,0,13447104070,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-209489327800,-1556148288762,-301200851143,30432519943,13447104070,0,45065306608,668385401872,7829112034,[],[]⟩
 else ⟨-145455704124,-2176156571715,-318159523992,24242617354,13447104070,0,124081023335,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-42157603385,-1047932096905,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-189709215231,-1482730601206,-279839828448,31618202539,13447104070,0,45065306608,272359087641,7829112034,[],[]⟩)
 else (if j < 241 then ⟨0,-1395619939800,-286522585472,0,13447104070,0,69078755808,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-892034107006,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨0,-1412934324937,-251895296846,31443148628,13517125634,0,45065306608,0,7829112034,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-360522452867,0,-533226272734,31618202539,13447104070,0,243754803855,0,0,[],[]⟩
 else ⟨-338722434938,0,0,0,13447104070,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-290323279696,-1568177097660,-468718376021,24400708367,13447104070,0,205223629197,0,0,[],[]⟩
 else (if j < 288 then ⟨-143919029496,-1500118590628,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-261531979404,-2678331249489,-438029983576,24084526341,13447104070,0,123402976787,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-117024821356,-1053451389233,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-235586317341,-2079359542480,-408290137208,24242617354,13447104070,0,127594730621,0,0,[],[]⟩)
 else (if j < 294 then ⟨-90130613217,-886632850008,0,0,13447104070,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-270354367686,-1547453283064,-360484980903,30037292412,13447104070,0,59172739726,0,7829112034,[],[]⟩
 else ⟨-203949378821,-1741908334923,-376653198688,23452162291,13447104070,0,130151441384,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-63236405077,-789776476326,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨-252945620308,-1482730601206,-343076233525,31618202539,13447104070,0,50745649932,1890582232,7829112034,[],[]⟩)
 else (if j < 301 then ⟨0,-1126468380100,-345964806244,0,13447104070,0,70283322687,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-720904968861,0,0,13447104070,0,0,0,0,[],[]⟩
 else ⟨0,-1359592660139,-297211103862,28456382285,16608924324,0,45065306608,33918064289,7829112034,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨225911475296,0,-676655151280,45065306608,0,13447104070,280037619089,0,0,[],[]⟩
 else ⟨238261824280,0,0,1304852006,0,13447104070,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨252805683436,-1408341247826,-649620900013,45065306608,0,13447104070,240382519215,0,0,[],[]⟩
 else (if j < 344 then ⟨602889320257,-1882688960133,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨279699891575,-1335110295663,-622586648745,45065306608,0,13447104070,203317851718,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨629783528396,-842594888482,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨306594099715,-1529400308119,-595552397477,45065306608,0,13447104070,136674458978,0,0,[],[]⟩)
 else (if j < 352 then ⟨656677736536,-457631985152,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else (if j < 353 then ⟨333488307854,-1223644706960,-568518146209,45065306608,0,13447104070,124054556373,0,0,[],[]⟩
 else ⟨683571944675,-251703429417,0,1304852006,0,13447104070,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨463197882190,-883389384625,-438668528746,32213385834,0,13447104070,68789505991,0,0,[],[]⟩
 else ⟨710466152815,-117388612720,0,1304852006,0,13447104070,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-577481364907,-344030242128,20922706088,0,13447104070,45065306608,0,0,[(10,14674618536)],[]⟩
 else (if j < 392 then ⟨0,-18880665542,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨199017267157,0,-766575699805,45065306608,0,13447104070,381860448770,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨244781114582,0,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else (if j < 397 then ⟨225911475296,-1463750134889,-739541448537,45065306608,0,13447104070,320586878832,0,0,[],[]⟩
 else ⟨575995112117,-2040316175160,0,1304852006,0,13447104070,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨252805683436,-1390519182726,-712507197269,45065306608,0,13447104070,263198957458,0,0,[(10,13538132103)],[]⟩
 else (if j < 404 then ⟨602889320257,-948302704135,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨279699891575,-1317288230563,-685472946001,45065306608,0,13447104070,211603129086,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨629783528396,-566368741701,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨306594099715,-1244057278400,-658438694733,45065306608,0,13447104070,163892949278,0,0,[],[]⟩)
 else (if j < 412 then ⟨656677736536,-346703100898,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else (if j < 413 then ⟨333488307854,-1196750498821,-631404443466,45065306608,0,13447104070,90110776979,0,0,[(10,5427856723)],[]⟩
 else ⟨683571944675,-204146033161,0,1304852006,0,13447104070,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨502016843797,-820560195965,-472790712617,27361015633,17704290975,13447104070,83372352181,0,0,[(10,3729916418)],[]⟩
 else ⟨710466152815,-100143251956,0,1304852006,0,13447104070,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-684103897719,-403472462901,20290342037,24774964572,13447104070,45065306608,0,0,[(10,2454630324)],[]⟩
 else (if j < 452 then ⟨0,-18171491627,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨186220098288,-5594578116019,-829461997061,45065306608,0,13447104070,45065306608,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨541616910753,-2076726952221,0,2240351159,0,12647281015,0,0,0,[],[]⟩
 else ⟨225911475296,-3038813154939,-802427745793,45065306608,0,13042508547,45065306608,0,0,[],[]⟩)
 else (if j < 460 then ⟨552477185843,-1026870674215,0,3435401745,0,13447104070,0,0,0,[],[]⟩
 else (if j < 461 then ⟨252805683436,-1372697117626,-775393494525,45065306608,0,13437736079,281381599096,0,0,[],[]⟩
 else ⟨602889320257,-607437354551,0,1304852006,0,12598932986,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨279699891575,-1299466165462,-748359243258,45065306608,0,13447104070,202258530321,0,0,[],[]⟩
 else ⟨629783528396,-408912096823,0,1304852006,0,12730675496,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨306594099715,-1226235213299,-721324991990,45065306608,0,13447104070,132324119228,0,0,[],[]⟩
 else (if j < 472 then ⟨642562167736,-271676429066,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨526028251089,-723875399740,-524291468562,20922706088,21289080129,13447104070,152613189720,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨671102235694,-168284532663,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else ⟨460397019623,-887310592217,-567241985825,32563493655,12501812954,13447104070,74969642281,0,0,[],[]⟩)
 else (if j < 480 then ⟨699642303653,-86278872959,0,1304852006,0,13447104070,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-511374711433,-462914683673,10280077630,33836682902,13447104070,85934362184,0,0,[(9,8847922500)],[]⟩
 else ⟨0,-675055174,0,48218227,1256633779,13447104070,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-464940260503,-737175651555,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨5238122748,-2025614320819,0,69287699659,0,9090233230,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-394989790474,-706487259111,0,0,0,45065306608,0,0,[],[]⟩
 else (if j < 520 then ⟨585352151329,-540953428250,0,135222104,0,9485460762,0,0,0,[],[]⟩
 else ⟨0,-325039320446,-675798866666,0,0,0,45065306608,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨597519035033,-396773836610,0,1976137659,0,9880688293,0,0,0,[],[]⟩
 else ⟨0,-255088850418,-645110474222,0,0,0,45065306608,0,0,[],[]⟩)
 else (if j < 528 then ⟨588897708235,-256447086658,0,0,0,11931143635,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-196276461192,-614422081778,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨582570686200,-190517614649,0,757980217,0,13447104070,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-166488220407,-583733689334,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨612626714593,-112747988771,0,0,0,13447104070,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-137177181162,-553045296890,0,0,0,45065306608,0,0,[],[]⟩
 else (if j < 540 then ⟨641166782552,-55244544654,0,0,0,13447104070,0,0,0,[],[]⟩
 else ⟨0,-110282973023,-522356904446,0,0,0,45065306608,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4177406350,0,0,0,13447104070,0,0,0,[],[]⟩
 else ⟨-26312784477,-2106038851352,0,73231563063,0,5533185444,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-368095582335,-765929479883,0,0,0,45065306608,0,0,[],[]⟩
 else (if j < 580 then ⟨528484074136,-449099947769,0,7243731753,0,5928412976,0,0,0,[],[]⟩
 else ⟨0,-298145112307,-735241087439,0,0,0,45065306608,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨520669810115,-302399286894,0,3860763591,0,10184404099,0,0,0,[],[]⟩
 else ⟨0,-228194642279,-704552694995,0,0,0,45065306608,0,0,[],[]⟩)
 else (if j < 588 then ⟨530670269588,-169949424190,0,0,0,11801244250,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-169382253053,-673864302551,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨521355561702,-139434220547,0,822929910,0,13447104070,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-139786885174,-643175910107,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨551541489480,-81433183897,0,0,0,13447104070,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-112892677034,-612487517662,0,0,0,45065306608,0,0,[],[]⟩
 else (if j < 600 then ⟨504700898863,-32210052616,0,0,0,13447104070,0,0,0,[],[]⟩
 else ⟨0,-85998468895,-581799125218,0,0,0,45065306608,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-5315844476,0,0,1298407817,13447104070,0,0,0,[],[]⟩
 else ⟨654767766892,-365254307212,0,3482415862,0,2371365190,0,0,0,[],[⟨1,2,122,16032194271⟩]⟩)
 else (if j < 641 then ⟨0,-271250904167,-794683308211,0,0,0,45065306608,0,0,[],[]⟩
 else (if j < 644 then ⟨681178599142,-187587550190,0,0,0,2766592722,0,0,0,[],[⟨1,2,122,11308410473⟩]⟩
 else ⟨0,-201300434139,-763994915767,0,0,0,45065306608,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨691672178402,-114570873148,0,0,0,3161820254,0,0,0,[],[⟨1,2,122,8574972327⟩]⟩
 else ⟨0,-142488044913,-733306523323,0,0,0,45065306608,0,0,[],[]⟩)
 else (if j < 652 then ⟨467754472120,-106057007845,0,0,0,13447104070,0,0,0,[],[⟨2,1,286,2114531952⟩]⟩
 else (if j < 653 then ⟨0,-115502381046,-702618130879,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨503511440947,-104041182696,0,0,0,13447104070,0,0,0,[],[⟨2,1,286,5068785515⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-88608172906,-671929738435,0,0,0,45065306608,0,0,[],[]⟩
 else ⟨404246889295,-56126421960,0,0,8396255557,13447104070,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-61713964767,-641241345991,0,0,0,45065306608,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-23910896958,0,0,0,13447104070,0,0,0,[],[⟨3,1,432,1773772287⟩]⟩
 else ⟨670696340342,-270899192770,0,0,0,0,0,0,0,[],[⟨1,2,156,27089919277⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨696766147151,-218780357542,0,0,0,0,0,0,0,[],[⟨1,2,156,17614645822⟩,⟨1,1,162,9681373788⟩]⟩
 else ⟨711266670246,-132450352994,0,0,0,0,0,0,0,[],[⟨1,1,162,22075058832⟩]⟩)
 else (if j < 717 then ⟨445481250765,-104453470835,0,0,0,13447104070,0,0,0,[],[⟨1,1,162,10206285720⟩]⟩
 else (if j < 721 then ⟨421947457485,-118747227720,0,0,0,13447104070,0,0,0,[],[⟨1,1,162,17070946557⟩]⟩
 else ⟨0,-132289862252,0,0,21528130944,13447104070,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨546443451372,-349367281753,0,0,0,0,0,0,0,[],[⟨1,2,186,34936728175⟩]⟩
 else (if j < 769 then ⟨562943103590,-347160222806,0,0,0,0,0,0,0,[],[⟨1,2,186,40134006136⟩]⟩
 else ⟨595727052830,-275014657279,0,0,0,0,0,0,0,[],[⟨1,2,186,37189135586⟩]⟩))
 else (if j < 777 then ⟨610777413282,-277206235940,0,0,0,0,0,0,0,[],[⟨1,2,186,43111059430⟩]⟩
 else (if j < 781 then ⟨559075377539,-180734883625,0,0,0,0,0,0,0,[],[⟨1,2,186,37010703613⟩]⟩
 else ⟨0,-164135327292,0,0,0,8911032550,0,0,0,[],[⟨1,2,186,27704443531⟩]⟩))))))))

def p36_clean54 : Book := ⟨36,true,false,1473244247502,-5358965748953,1830186661886,-82573206651,4371428571,102063386518445,13447104070,1304852006,⟨91,18,16,1,0,0,0,0⟩,p36_clean54Rates⟩
def p36_clean54Root : AcrossRates := ⟨0,15251555516,328394117644,-145375451455,-594200890067,929735111413,1,84⟩

theorem p36_clean54_upper : weightedUpper p36_clean54 = -595441179635 := by decide +kernel

theorem p36_clean54_private : PrivOK p36_clean54 := by
  have a : groups.all (fun p => (p36_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_clean54Test0 : p36_clean54Keys0.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_clean54Test2 : p36_clean54Keys2.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_clean54Test4 : p36_clean54Keys4.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_clean54Test6 : p36_clean54Keys6.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_clean54Test8 : p36_clean54Keys8.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_clean54Test10 : p36_clean54Keys10.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_clean54Test12 : p36_clean54Keys12.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_clean54Test14 : p36_clean54Keys14.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_clean54Test16 : p36_clean54Keys16.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_clean54Test18 : p36_clean54Keys18.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_clean54Test20 : p36_clean54Keys20.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_clean54Test22 : p36_clean54Keys22.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_clean54Test24 : p36_clean54Keys24.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_clean54Test26 : p36_clean54Keys26.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_clean54Test28 : p36_clean54Keys28.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_clean54Test30 : p36_clean54Keys30.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_clean54Test32 : p36_clean54Keys32.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_clean54Test34 : p36_clean54Keys34.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_clean54Test36 : p36_clean54Keys36.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_clean54Test38 : p36_clean54Keys38.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_clean54Test40 : p36_clean54Keys40.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_clean54Test42 : p36_clean54Keys42.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_clean54Test44 : p36_clean54Keys44.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_clean54Test46 : p36_clean54Keys46.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_clean54Test48 : p36_clean54Keys48.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_clean54Test50 : p36_clean54Keys50.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_clean54Test52 : p36_clean54Keys52.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_clean54Test54 : p36_clean54Keys54.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_clean54Test56 : p36_clean54Keys56.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_clean54Test58 : p36_clean54Keys58.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_clean54Test60 : p36_clean54Keys60.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_clean54Test62 : p36_clean54Keys62.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_clean54Test64 : p36_clean54Keys64.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_clean54Test66 : p36_clean54Keys66.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_clean54Test68 : p36_clean54Keys68.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_clean54Test70 : p36_clean54Keys70.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_clean54Test72 : p36_clean54Keys72.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_clean54Test74 : p36_clean54Keys74.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_clean54Test76 : p36_clean54Keys76.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_clean54Test78 : p36_clean54Keys78.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_clean54Test80 : p36_clean54Keys80.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_clean54Test82 : p36_clean54Keys82.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_clean54Test84 : p36_clean54Keys84.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_clean54Test86 : p36_clean54Keys86.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_clean54Test88 : p36_clean54Keys88.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_clean54Test90 : p36_clean54Keys90.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_clean54Test92 : p36_clean54Keys92.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_clean54Test94 : p36_clean54Keys94.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_clean54Test96 : p36_clean54Keys96.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_clean54Test98 : p36_clean54Keys98.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_clean54Test100 : p36_clean54Keys100.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_clean54Test102 : p36_clean54Keys102.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_clean54Test104 : p36_clean54Keys104.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_clean54Test106 : p36_clean54Keys106.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_clean54Test108 : p36_clean54Keys108.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_clean54Test110 : p36_clean54Keys110.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_clean54Test112 : p36_clean54Keys112.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_clean54Test114 : p36_clean54Keys114.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_clean54Test116 : p36_clean54Keys116.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_clean54Test118 : p36_clean54Keys118.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_clean54Test120 : p36_clean54Keys120.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_clean54Test122 : p36_clean54Keys122.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_clean54Test124 : p36_clean54Keys124.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_clean54Test126 : p36_clean54Keys126.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_clean54Test128 : p36_clean54Keys128.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_clean54Test130 : p36_clean54Keys130.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_clean54Test132 : p36_clean54Keys132.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_clean54Test134 : p36_clean54Keys134.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_clean54Test136 : p36_clean54Keys136.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_clean54Test138 : p36_clean54Keys138.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_clean54Test140 : p36_clean54Keys140.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_clean54Test142 : p36_clean54Keys142.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_clean54Test144 : p36_clean54Keys144.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_clean54Test146 : p36_clean54Keys146.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_clean54Test148 : p36_clean54Keys148.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_clean54Test150 : p36_clean54Keys150.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_clean54Test152 : p36_clean54Keys152.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_clean54Test154 : p36_clean54Keys154.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_clean54Test156 : p36_clean54Keys156.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_clean54Test158 : p36_clean54Keys158.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel
private def p36_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_clean54Test160 : p36_clean54Keys160.all (cleanTest p36_clean54 p36_clean54Root) = true := by decide +kernel

theorem p36_clean54_checked : CleanChecked p36_clean54 p36_clean54Root := by
  apply clean_of_test
  rw [show groups = p36_clean54Keys0 ++ p36_clean54Keys2 ++ p36_clean54Keys4 ++ p36_clean54Keys6 ++ p36_clean54Keys8 ++ p36_clean54Keys10 ++ p36_clean54Keys12 ++ p36_clean54Keys14 ++ p36_clean54Keys16 ++ p36_clean54Keys18 ++ p36_clean54Keys20 ++ p36_clean54Keys22 ++ p36_clean54Keys24 ++ p36_clean54Keys26 ++ p36_clean54Keys28 ++ p36_clean54Keys30 ++ p36_clean54Keys32 ++ p36_clean54Keys34 ++ p36_clean54Keys36 ++ p36_clean54Keys38 ++ p36_clean54Keys40 ++ p36_clean54Keys42 ++ p36_clean54Keys44 ++ p36_clean54Keys46 ++ p36_clean54Keys48 ++ p36_clean54Keys50 ++ p36_clean54Keys52 ++ p36_clean54Keys54 ++ p36_clean54Keys56 ++ p36_clean54Keys58 ++ p36_clean54Keys60 ++ p36_clean54Keys62 ++ p36_clean54Keys64 ++ p36_clean54Keys66 ++ p36_clean54Keys68 ++ p36_clean54Keys70 ++ p36_clean54Keys72 ++ p36_clean54Keys74 ++ p36_clean54Keys76 ++ p36_clean54Keys78 ++ p36_clean54Keys80 ++ p36_clean54Keys82 ++ p36_clean54Keys84 ++ p36_clean54Keys86 ++ p36_clean54Keys88 ++ p36_clean54Keys90 ++ p36_clean54Keys92 ++ p36_clean54Keys94 ++ p36_clean54Keys96 ++ p36_clean54Keys98 ++ p36_clean54Keys100 ++ p36_clean54Keys102 ++ p36_clean54Keys104 ++ p36_clean54Keys106 ++ p36_clean54Keys108 ++ p36_clean54Keys110 ++ p36_clean54Keys112 ++ p36_clean54Keys114 ++ p36_clean54Keys116 ++ p36_clean54Keys118 ++ p36_clean54Keys120 ++ p36_clean54Keys122 ++ p36_clean54Keys124 ++ p36_clean54Keys126 ++ p36_clean54Keys128 ++ p36_clean54Keys130 ++ p36_clean54Keys132 ++ p36_clean54Keys134 ++ p36_clean54Keys136 ++ p36_clean54Keys138 ++ p36_clean54Keys140 ++ p36_clean54Keys142 ++ p36_clean54Keys144 ++ p36_clean54Keys146 ++ p36_clean54Keys148 ++ p36_clean54Keys150 ++ p36_clean54Keys152 ++ p36_clean54Keys154 ++ p36_clean54Keys156 ++ p36_clean54Keys158 ++ p36_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_clean54Test0, p36_clean54Test2, p36_clean54Test4, p36_clean54Test6, p36_clean54Test8, p36_clean54Test10, p36_clean54Test12, p36_clean54Test14, p36_clean54Test16, p36_clean54Test18, p36_clean54Test20, p36_clean54Test22, p36_clean54Test24, p36_clean54Test26, p36_clean54Test28, p36_clean54Test30, p36_clean54Test32, p36_clean54Test34, p36_clean54Test36, p36_clean54Test38, p36_clean54Test40, p36_clean54Test42, p36_clean54Test44, p36_clean54Test46, p36_clean54Test48, p36_clean54Test50, p36_clean54Test52, p36_clean54Test54, p36_clean54Test56, p36_clean54Test58, p36_clean54Test60, p36_clean54Test62, p36_clean54Test64, p36_clean54Test66, p36_clean54Test68, p36_clean54Test70, p36_clean54Test72, p36_clean54Test74, p36_clean54Test76, p36_clean54Test78, p36_clean54Test80, p36_clean54Test82, p36_clean54Test84, p36_clean54Test86, p36_clean54Test88, p36_clean54Test90, p36_clean54Test92, p36_clean54Test94, p36_clean54Test96, p36_clean54Test98, p36_clean54Test100, p36_clean54Test102, p36_clean54Test104, p36_clean54Test106, p36_clean54Test108, p36_clean54Test110, p36_clean54Test112, p36_clean54Test114, p36_clean54Test116, p36_clean54Test118, p36_clean54Test120, p36_clean54Test122, p36_clean54Test124, p36_clean54Test126, p36_clean54Test128, p36_clean54Test130, p36_clean54Test132, p36_clean54Test134, p36_clean54Test136, p36_clean54Test138, p36_clean54Test140, p36_clean54Test142, p36_clean54Test144, p36_clean54Test146, p36_clean54Test148, p36_clean54Test150, p36_clean54Test152, p36_clean54Test154, p36_clean54Test156, p36_clean54Test158, p36_clean54Test160]

end Erdos151.Order67.Master
