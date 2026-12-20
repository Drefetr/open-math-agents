import order67_lean.master.AcrossCheck

/-! Integer prices for H = 32, with 22 ≤ E ≤ 24. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p32_e22Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,12184102072,0,12184102072,0,0,[(10,10162900640)],[]⟩
 else ⟨0,0,0,0,57011550401,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,12184102072,0,12184102072,0,0,[(10,13293021458)],[]⟩
 else (if j < 57 then ⟨0,0,-24368204144,0,12184102072,0,12184102072,0,0,[(11,10162900640)],[]⟩
 else ⟨-5005979806110,0,0,0,12184102072,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-24368204144,0,12184102072,0,13045662852,0,0,[(9,12511601478)],[]⟩
 else ⟨0,-844958598709,0,0,12184102072,0,29426959374,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5289249794403,0,0,12184102072,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-844958598709,0,0,12184102072,0,12297435025,0,0,[(9,13071602870)],[]⟩
 else ⟨-24368204144,0,-48736408289,0,12184102072,0,12184102072,0,0,[(7,4878323753),(11,5284576887)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2137023113053,0,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨-24368204144,0,-48736408289,0,12184102072,0,14981979210,0,0,[(8,11534826503)],[]⟩)
 else (if j < 117 then ⟨0,-885237526952,-24368204144,0,12184102072,0,12184102072,0,0,[(7,3618320622),(11,6544580017)],[]⟩
 else (if j < 118 then ⟨0,-4589316214398,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-885237526952,-24368204144,0,12184102072,0,12776808733,0,0,[(8,12164828068)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-836264431706,0,0,12184102072,0,29402635851,0,0,[],[]⟩
 else ⟨0,-2452293101346,0,0,12184102072,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-836264431706,0,0,12184102072,0,12371580357,0,0,[(8,12530680748)],[]⟩
 else (if j < 169 then ⟨-48736408289,0,-73104612433,0,12184102072,0,12184102072,0,0,[(4,4946032608),(10,5216868031)],[]⟩
 else ⟨-1180704215367,0,0,0,12184102072,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-48736408289,0,-73104612433,0,12184102072,0,16952199012,0,0,[(7,10278972964)],[]⟩
 else ⟨-24368204144,-935276554268,-48736408289,0,12184102072,0,12184102072,0,0,[(5,4927236626),(10,5235664014)],[]⟩)
 else (if j < 174 then ⟨-1472395442364,-944591749666,0,423417973,12184102072,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-24368204144,-935276554268,-48736408289,0,12184102072,0,14071308371,0,0,[(7,10998974752)],[]⟩
 else ⟨0,-881097819889,-24368204144,0,12184102072,0,28166965448,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2118326311343,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-881097819889,-24368204144,0,12184102072,0,12184102072,0,0,[(7,11517720247)],[]⟩)
 else (if j < 181 then ⟨0,-828361547931,0,0,12184102072,0,28634682543,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-1527974203660,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-828361547931,0,0,12184102072,0,12184102072,0,0,[(7,11484815278)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-73104612433,0,-97472816577,0,12184102072,0,17184301765,0,0,[(10,5162700947)],[]⟩
 else ⟨-702544766524,0,0,0,12184102072,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-73104612433,0,-97472816577,0,12184102072,0,21036304998,0,0,[(6,8604501578)],[]⟩
 else (if j < 229 then ⟨-48736408289,-987761616755,-73104612433,0,12184102072,0,24727819267,0,0,[(6,9444503665)],[]⟩
 else ⟨-48736408289,-3043239829524,0,0,12184102072,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-48736408289,-987761616755,-73104612433,0,12184102072,0,16832434617,0,0,[(6,9444503665)],[]⟩
 else ⟨-24368204144,-935276554268,-48736408289,0,12184102072,0,23798800797,0,0,[(6,10167106247)],[]⟩)
 else (if j < 234 then ⟨-24368204144,-1759991317197,0,0,12184102072,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-24368204144,-935276554268,-48736408289,0,12184102072,0,13906603251,0,0,[(6,10167106247)],[]⟩
 else ⟨0,-881097819889,-24368204144,0,12184102072,0,24202711292,0,0,[(6,10128717115)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1315996343658,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-881097819889,-24368204144,0,12184102072,0,12374288530,0,0,[(6,9036696580),(7,936017602)],[]⟩)
 else (if j < 241 then ⟨0,-830004978271,0,0,12184102072,0,25634393296,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-1081814754817,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-830004978271,0,0,12184102072,0,12631824746,415524452,0,[(6,9715177965)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-97472816577,0,-121841020721,0,12184102072,0,17348365017,0,0,[(4,7825302047)],[]⟩
 else ⟨-415649097219,0,0,0,12184102072,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-73104612433,-1041093515188,-97472816577,0,12184102072,0,15437175361,0,0,[(5,7268244142)],[]⟩
 else (if j < 288 then ⟨-73104612433,-2197097024654,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨-48736408289,-987761616755,-73104612433,0,12184102072,0,12184102072,0,0,[(4,9433269967),(5,729630672)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-308420743056,-987761616755,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨-24368204144,-935276554268,-48736408289,0,12184102072,0,12184102072,0,0,[(4,9663604756),(5,499295884)],[]⟩)
 else (if j < 294 then ⟨-24368204144,-1087773014227,0,0,12184102072,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-24368204144,-935276554268,-48736408289,0,12184102072,0,12859455744,53724571238,0,[(10,9487546968)],[]⟩
 else ⟨0,-881097819889,-24368204144,0,12184102072,0,14258077521,0,0,[(4,8642812710),(5,595698244)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-198934159706,-881097819889,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-881097819889,-24368204144,0,12184102072,0,12184102072,64079264336,0,[(10,10162900640)],[]⟩)
 else (if j < 301 then ⟨0,-831648408612,0,0,12184102072,0,12184102072,0,0,[(2,9738354121),(3,3953877106)],[]⟩
 else (if j < 302 then ⟨0,-826919085511,0,0,12184102072,0,0,0,0,[],[]⟩
 else ⟨0,-831648408612,0,0,12184102072,0,12815582549,63975862061,0,[(10,9531420162)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨378354796824,0,-299444853529,17063369739,5283632973,12184102072,43915297558,0,0,[],[]⟩
 else ⟨-75439196235,0,0,0,0,12184102072,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨413543140960,-577105865262,-261551474396,15710852240,6636150472,12184102072,21017518692,0,0,[(10,1329484020)],[]⟩
 else (if j < 344 then ⟨455067332401,-3085240097232,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨448552132791,-511793384122,-223882285643,14380753779,4109417379,12184102072,19612461761,0,0,[(4,2734540951)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨479435536545,-1536285451799,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨481817552058,-450839834392,-188392562595,13268601889,9078400823,12184102072,27580906492,0,0,[],[]⟩)
 else (if j < 352 then ⟨503803740689,-982971624001,0,0,0,12184102072,0,0,0,[],[]⟩
 else (if j < 353 then ⟨514459436409,-382219240847,-150580299903,11462966484,10884036228,12184102072,23967983420,0,0,[(4,14577142174)],[]⟩
 else ⟨528171944833,-683645986972,0,0,0,12184102072,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨539643179281,-331674320527,-123579993610,11259081802,10735722396,12184102072,20049548912,0,0,[(3,2092501508),(8,204952291)],[]⟩
 else ⟨552540148978,-494303323098,0,0,0,12184102072,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-269836124206,-91212515772,9925869520,12068934678,12184102072,12184102072,0,0,[(2,16530441061)],[]⟩
 else (if j < 392 then ⟨0,-359952145800,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨544202902734,0,-391692936466,17063369739,5283632973,295582694,40987092542,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨293521787499,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨511771225120,-527558431103,-251236608024,11986031013,10009178072,6384244666,38667914943,0,0,[(4,357433403)],[]⟩
 else ⟨696139681878,-2543931531074,0,1117297864,0,295582694,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨450875574015,-529795744177,-237128970884,13268601889,9078400823,11071950182,28719543789,0,0,[(2,5266567189)],[]⟩
 else (if j < 404 then ⟨455067332401,-1181920048616,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨459551625086,-492380424057,-210658489567,13005817242,9341185469,12184102072,22005359565,0,0,[(2,10042144308)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨479435536545,-794390301199,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨490190509598,-425960655910,-174700310716,11438147151,10884036228,12184102072,21188035855,0,0,[(3,12710561139)],[]⟩)
 else (if j < 412 then ⟨503803740689,-572878718000,0,0,0,12184102072,0,0,0,[],[]⟩
 else (if j < 413 then ⟨516355406651,-372962850138,-147637067208,10988973923,11333209455,12184102072,19290916734,0,0,[(2,1728356297),(3,12978789435)],[]⟩
 else ⟨528171944833,-421836789578,0,0,0,12184102072,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨541111509646,-324191426538,-122786292120,10891999211,11455003501,12184102072,13514000407,0,0,[(2,20755340559),(9,36134325)],[]⟩
 else ⟨552540148978,-313019435915,0,0,0,12184102072,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-275265635898,-97429540279,10727241261,11619761451,12184102072,12184102072,0,0,[(2,20726084202)],[]⟩
 else (if j < 452 then ⟨0,-228330410686,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨582007263531,-595285266272,-324484225743,12337824639,10009178072,295582694,33942668076,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-309453557999,-3259726047037,0,123770427331,0,295582694,0,0,0,[],[]⟩
 else ⟨592747002437,-426934176861,-230403031160,7642894379,14704108333,3494826901,28994716243,0,0,[(2,2231581021)],[]⟩)
 else (if j < 460 then ⟨696139681878,-940673339904,0,1117297864,0,295582694,0,0,0,[],[]⟩
 else (if j < 461 then ⟨593185357027,-388223664938,-206034827016,7642894379,14704108333,4990442499,18531946276,0,0,[(2,7742818477)],[]⟩
 else ⟨651859893600,-567494560365,0,0,0,3951441888,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨595594768677,-355256807560,-181666622872,7642894379,14704108333,6362867030,12895580607,0,0,[(2,13007673799)],[]⟩
 else ⟨479435536545,-439442725900,0,0,0,12184102072,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨562378747729,-363400056891,-165673623766,9736695638,12610307074,8914980468,12184102072,0,0,[(2,10162900640)],[]⟩
 else (if j < 472 then ⟨503803740689,-349332201766,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨531477653740,-354151083724,-143470909204,10278068034,12068934678,11570170896,12184102072,0,0,[(2,12007726068)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨528171944833,-273963991315,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨585011118870,-276719063895,-113692635064,8925550535,13421452177,10382411346,14359589254,0,0,[(2,13239334277)],[]⟩)
 else (if j < 480 then ⟨552540148978,-206388087927,0,0,0,12184102072,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-258795913922,-94734500916,10278068034,12068934678,11276616666,18299328269,0,0,[(2,8127275817)],[]⟩
 else ⟨0,-149614109350,0,0,0,12184102072,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-327097130176,-254771235305,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨176624036916,-1801493262291,0,63010727966,0,295582694,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-279489403130,-230403031160,0,0,0,22347002712,0,0,[],[]⟩
 else (if j < 520 then ⟨696139681878,-459587276181,0,1117297864,0,295582694,0,0,0,[],[]⟩
 else ⟨0,-231881676085,-206034827016,0,0,0,22347002712,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨720507886023,-302544336923,0,1117297864,0,295582694,0,0,0,[],[]⟩
 else ⟨0,-184273949039,-181666622872,0,0,0,22347002712,0,0,[],[]⟩)
 else (if j < 528 then ⟨479435536545,-258474180720,0,0,0,12184102072,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-144183231972,-157298418728,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨481712325257,-205073437617,0,0,0,12184102072,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-99235472456,-132930214583,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨486965745299,-156567364117,0,0,0,12184102072,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-60813225383,-108562010439,0,0,0,22347002712,0,0,[],[]⟩
 else (if j < 540 then ⟨405713858428,-108061290617,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨0,-22972850141,-84193806295,0,0,0,22347002712,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-88390319422,0,0,0,12184102072,0,0,0,[],[]⟩
 else ⟨253298575953,-1571469645180,0,53426410587,15032603493,295582694,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-276575681508,-230403031160,0,0,0,22347002712,0,0,[],[]⟩
 else (if j < 580 then ⟨683275692993,-293370781582,0,2725296475,10132829750,295582694,0,0,0,[],[]⟩
 else ⟨0,-228967954463,-206034827016,0,0,0,22347002712,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨729446268934,-185177559091,0,0,14699524485,72123121,0,0,0,[],[]⟩
 else ⟨0,-181360227417,-181666622872,0,0,0,22347002712,0,0,[],[]⟩)
 else (if j < 588 then ⟨657717871958,-181941083843,0,1501377530,12912451036,4576677671,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-133942318747,-157298418728,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨676428474177,-130670628877,0,644321342,12757758370,4991404843,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-87251216060,-132930214583,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨663332378189,-97575517032,0,0,13840053285,6552417349,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-40560113372,-108562010439,0,0,0,22347002712,0,0,[],[]⟩
 else (if j < 600 then ⟨641342995134,-76111369399,0,0,11769416421,8483983482,0,0,0,[],[]⟩
 else ⟨0,-240309236,-84193806295,0,0,0,22347002712,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-67957313476,0,0,7553917169,11366270452,0,0,0,[],[]⟩
 else ⟨744451793135,-255779903264,0,0,0,0,0,0,0,[],[⟨1,2,122,4116085637⟩,⟨2,1,286,8064357423⟩]⟩)
 else (if j < 641 then ⟨0,-226054232841,-206034827016,0,0,0,22347002712,0,0,[],[]⟩
 else (if j < 644 then ⟨808061576235,-157625963509,0,225744790,0,0,0,0,0,[],[⟨1,2,122,13403544270⟩]⟩
 else ⟨0,-178636324171,-181666622872,0,0,0,22347002712,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨780795655586,-144476625008,0,0,0,72123121,0,0,0,[],[⟨2,1,286,8993727503⟩]⟩
 else ⟨0,-131945221483,-157298418728,0,0,0,22347002712,0,0,[],[]⟩)
 else (if j < 652 then ⟨721758506246,-108357468756,0,0,0,3951441888,0,0,0,[],[⟨2,1,286,7054068119⟩]⟩
 else (if j < 653 then ⟨0,-85254118796,-132930214583,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨736606676079,-70755269890,0,0,0,4347083501,0,0,0,[],[⟨2,1,286,6782095182⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-38563016108,-108562010439,0,0,0,22347002712,0,0,[],[]⟩
 else ⟨665094927339,-21697242003,0,1939831,0,4333745276,0,0,0,[],[⟨2,1,286,6495477416⟩]⟩)
 else (if j < 661 then ⟨0,0,-84806481778,0,0,0,22347002712,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-26994389985,0,0,0,6880760774,0,0,0,[],[⟨2,1,286,6237247594⟩]⟩
 else ⟨765565425186,-180595781260,0,0,0,0,0,0,0,[],[⟨1,1,162,18059578126⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨789735890315,-144970972546,0,0,148304261,0,0,0,0,[],[⟨1,1,162,17960708618⟩]⟩
 else ⟨811101876023,-109346163832,0,0,0,0,0,0,0,[],[⟨1,1,162,18158447634⟩]⟩)
 else (if j < 717 then ⟨780773117889,-72238312504,0,0,0,2697244643,0,0,0,[],[⟨1,1,162,15362333483⟩]⟩
 else (if j < 721 then ⟨672622314704,-52874451705,0,0,18345209252,2505662306,0,0,0,[],[]⟩
 else ⟨0,-56005941156,0,0,21580725886,2537624139,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨730293104880,-266659492164,0,0,0,0,0,0,0,[],[⟨1,2,186,26665949216⟩]⟩
 else (if j < 769 then ⟨737179530167,-252392559483,0,0,0,0,0,0,0,[],[⟨1,2,186,28851171573⟩]⟩
 else ⟨740534812446,-243422341315,0,0,0,0,0,0,0,[],[⟨1,2,186,31477786807⟩]⟩))
 else (if j < 777 then ⟨731147418288,-190556475236,0,0,0,0,0,0,0,[],[⟨1,2,186,29891394399⟩]⟩
 else (if j < 781 then ⟨508413135863,-101728623240,0,0,0,0,0,0,0,[],[⟨1,2,186,25736288712⟩]⟩
 else ⟨0,-139669083274,0,0,0,994168383,0,0,0,[],[⟨1,2,186,29641894073⟩]⟩))))))))

def p32_e22 : Book := ⟨32,true,false,6449661415299,-7297478451347,807320833616,0,2640000000,37502910294463,12184102072,0,⟨132,18,12,1,0,0,0,0⟩,p32_e22Rates⟩
def p32_e22Root : AcrossRates := ⟨8000000000,6511807119,202533580004,-112048958948,-229235174455,462943928915,8,24⟩

theorem p32_e22_upper : weightedUpper p32_e22 = -103529754540 := by decide +kernel

theorem p32_e22_private : PrivOK p32_e22 := by
  have a : groups.all (fun p => (p32_e22.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p32_e22Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p32_e22Test0 : p32_e22Keys0.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p32_e22Test2 : p32_e22Keys2.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p32_e22Test4 : p32_e22Keys4.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p32_e22Test6 : p32_e22Keys6.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p32_e22Test8 : p32_e22Keys8.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p32_e22Test10 : p32_e22Keys10.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p32_e22Test12 : p32_e22Keys12.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p32_e22Test14 : p32_e22Keys14.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p32_e22Test16 : p32_e22Keys16.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p32_e22Test18 : p32_e22Keys18.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p32_e22Test20 : p32_e22Keys20.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p32_e22Test22 : p32_e22Keys22.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p32_e22Test24 : p32_e22Keys24.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p32_e22Test26 : p32_e22Keys26.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p32_e22Test28 : p32_e22Keys28.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p32_e22Test30 : p32_e22Keys30.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p32_e22Test32 : p32_e22Keys32.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p32_e22Test34 : p32_e22Keys34.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p32_e22Test36 : p32_e22Keys36.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p32_e22Test38 : p32_e22Keys38.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p32_e22Test40 : p32_e22Keys40.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p32_e22Test42 : p32_e22Keys42.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p32_e22Test44 : p32_e22Keys44.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p32_e22Test46 : p32_e22Keys46.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p32_e22Test48 : p32_e22Keys48.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p32_e22Test50 : p32_e22Keys50.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p32_e22Test52 : p32_e22Keys52.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p32_e22Test54 : p32_e22Keys54.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p32_e22Test56 : p32_e22Keys56.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p32_e22Test58 : p32_e22Keys58.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p32_e22Test60 : p32_e22Keys60.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p32_e22Test62 : p32_e22Keys62.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p32_e22Test64 : p32_e22Keys64.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p32_e22Test66 : p32_e22Keys66.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p32_e22Test68 : p32_e22Keys68.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p32_e22Test70 : p32_e22Keys70.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p32_e22Test72 : p32_e22Keys72.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p32_e22Test74 : p32_e22Keys74.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p32_e22Test76 : p32_e22Keys76.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p32_e22Test78 : p32_e22Keys78.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p32_e22Test80 : p32_e22Keys80.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p32_e22Test82 : p32_e22Keys82.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p32_e22Test84 : p32_e22Keys84.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p32_e22Test86 : p32_e22Keys86.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p32_e22Test88 : p32_e22Keys88.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p32_e22Test90 : p32_e22Keys90.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p32_e22Test92 : p32_e22Keys92.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p32_e22Test94 : p32_e22Keys94.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p32_e22Test96 : p32_e22Keys96.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p32_e22Test98 : p32_e22Keys98.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p32_e22Test100 : p32_e22Keys100.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p32_e22Test102 : p32_e22Keys102.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p32_e22Test104 : p32_e22Keys104.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p32_e22Test106 : p32_e22Keys106.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p32_e22Test108 : p32_e22Keys108.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p32_e22Test110 : p32_e22Keys110.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p32_e22Test112 : p32_e22Keys112.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p32_e22Test114 : p32_e22Keys114.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p32_e22Test116 : p32_e22Keys116.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p32_e22Test118 : p32_e22Keys118.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p32_e22Test120 : p32_e22Keys120.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p32_e22Test122 : p32_e22Keys122.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p32_e22Test124 : p32_e22Keys124.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p32_e22Test126 : p32_e22Keys126.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p32_e22Test128 : p32_e22Keys128.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p32_e22Test130 : p32_e22Keys130.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p32_e22Test132 : p32_e22Keys132.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p32_e22Test134 : p32_e22Keys134.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p32_e22Test136 : p32_e22Keys136.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p32_e22Test138 : p32_e22Keys138.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p32_e22Test140 : p32_e22Keys140.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p32_e22Test142 : p32_e22Keys142.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p32_e22Test144 : p32_e22Keys144.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p32_e22Test146 : p32_e22Keys146.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p32_e22Test148 : p32_e22Keys148.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p32_e22Test150 : p32_e22Keys150.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p32_e22Test152 : p32_e22Keys152.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p32_e22Test154 : p32_e22Keys154.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p32_e22Test156 : p32_e22Keys156.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p32_e22Test158 : p32_e22Keys158.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel
private def p32_e22Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p32_e22Test160 : p32_e22Keys160.all (acrossTest p32_e22 p32_e22Root) = true := by decide +kernel

theorem p32_e22_checked : AcrossChecked p32_e22 p32_e22Root := by
  apply across_of_test
  rw [show groups = p32_e22Keys0 ++ p32_e22Keys2 ++ p32_e22Keys4 ++ p32_e22Keys6 ++ p32_e22Keys8 ++ p32_e22Keys10 ++ p32_e22Keys12 ++ p32_e22Keys14 ++ p32_e22Keys16 ++ p32_e22Keys18 ++ p32_e22Keys20 ++ p32_e22Keys22 ++ p32_e22Keys24 ++ p32_e22Keys26 ++ p32_e22Keys28 ++ p32_e22Keys30 ++ p32_e22Keys32 ++ p32_e22Keys34 ++ p32_e22Keys36 ++ p32_e22Keys38 ++ p32_e22Keys40 ++ p32_e22Keys42 ++ p32_e22Keys44 ++ p32_e22Keys46 ++ p32_e22Keys48 ++ p32_e22Keys50 ++ p32_e22Keys52 ++ p32_e22Keys54 ++ p32_e22Keys56 ++ p32_e22Keys58 ++ p32_e22Keys60 ++ p32_e22Keys62 ++ p32_e22Keys64 ++ p32_e22Keys66 ++ p32_e22Keys68 ++ p32_e22Keys70 ++ p32_e22Keys72 ++ p32_e22Keys74 ++ p32_e22Keys76 ++ p32_e22Keys78 ++ p32_e22Keys80 ++ p32_e22Keys82 ++ p32_e22Keys84 ++ p32_e22Keys86 ++ p32_e22Keys88 ++ p32_e22Keys90 ++ p32_e22Keys92 ++ p32_e22Keys94 ++ p32_e22Keys96 ++ p32_e22Keys98 ++ p32_e22Keys100 ++ p32_e22Keys102 ++ p32_e22Keys104 ++ p32_e22Keys106 ++ p32_e22Keys108 ++ p32_e22Keys110 ++ p32_e22Keys112 ++ p32_e22Keys114 ++ p32_e22Keys116 ++ p32_e22Keys118 ++ p32_e22Keys120 ++ p32_e22Keys122 ++ p32_e22Keys124 ++ p32_e22Keys126 ++ p32_e22Keys128 ++ p32_e22Keys130 ++ p32_e22Keys132 ++ p32_e22Keys134 ++ p32_e22Keys136 ++ p32_e22Keys138 ++ p32_e22Keys140 ++ p32_e22Keys142 ++ p32_e22Keys144 ++ p32_e22Keys146 ++ p32_e22Keys148 ++ p32_e22Keys150 ++ p32_e22Keys152 ++ p32_e22Keys154 ++ p32_e22Keys156 ++ p32_e22Keys158 ++ p32_e22Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p32_e22Test0, p32_e22Test2, p32_e22Test4, p32_e22Test6, p32_e22Test8, p32_e22Test10, p32_e22Test12, p32_e22Test14, p32_e22Test16, p32_e22Test18, p32_e22Test20, p32_e22Test22, p32_e22Test24, p32_e22Test26, p32_e22Test28, p32_e22Test30, p32_e22Test32, p32_e22Test34, p32_e22Test36, p32_e22Test38, p32_e22Test40, p32_e22Test42, p32_e22Test44, p32_e22Test46, p32_e22Test48, p32_e22Test50, p32_e22Test52, p32_e22Test54, p32_e22Test56, p32_e22Test58, p32_e22Test60, p32_e22Test62, p32_e22Test64, p32_e22Test66, p32_e22Test68, p32_e22Test70, p32_e22Test72, p32_e22Test74, p32_e22Test76, p32_e22Test78, p32_e22Test80, p32_e22Test82, p32_e22Test84, p32_e22Test86, p32_e22Test88, p32_e22Test90, p32_e22Test92, p32_e22Test94, p32_e22Test96, p32_e22Test98, p32_e22Test100, p32_e22Test102, p32_e22Test104, p32_e22Test106, p32_e22Test108, p32_e22Test110, p32_e22Test112, p32_e22Test114, p32_e22Test116, p32_e22Test118, p32_e22Test120, p32_e22Test122, p32_e22Test124, p32_e22Test126, p32_e22Test128, p32_e22Test130, p32_e22Test132, p32_e22Test134, p32_e22Test136, p32_e22Test138, p32_e22Test140, p32_e22Test142, p32_e22Test144, p32_e22Test146, p32_e22Test148, p32_e22Test150, p32_e22Test152, p32_e22Test154, p32_e22Test156, p32_e22Test158, p32_e22Test160]

end Erdos151.Order67.Master
