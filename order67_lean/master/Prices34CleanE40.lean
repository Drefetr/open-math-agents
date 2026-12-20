import order67_lean.master.SevenCheck

/-! Integer prices for H = 34 at 40 ≤ E ≤ 48. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_clean40Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-215772017386,0,70155136385,0,466364539064,0,0,[],[]⟩
 else ⟨0,0,0,0,433886026990,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,11641096145,70206562971,0,82692838925,0,0,[(10,89204077431)],[]⟩
 else (if j < 57 then ⟨0,0,-379467335618,0,70155136385,0,466072272547,0,0,[],[]⟩
 else ⟨0,0,0,0,70155136385,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-93540181847,0,-164209584089,11692522731,70155136385,0,101383766046,0,0,[(9,79081839276)],[]⟩
 else ⟨0,-7935006245134,-239054209676,0,70155136385,0,464826276463,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-7468700770006,0,0,70155136385,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-8144864058702,-23299334485,11649667243,70196087185,0,81847659116,0,69898003456,[(6,36733276),(9,94356440032)],[]⟩
 else ⟨-140310272770,0,-543162653849,0,70155136385,0,459305576022,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-202880776195,0,0,0,80583553623,0,0,0,0,[],[]⟩
 else ⟨-233850454617,0,-327904902321,11692522731,70155136385,0,123435971343,0,0,[(8,66454754876)],[]⟩)
 else (if j < 117 then ⟨0,-8101055902911,-402749527908,0,70155136385,0,458274465607,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-8007750662319,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨-93144006668,-8346960904372,-186977510522,11643000833,70202753594,0,100879947681,0,0,[(8,71016968675)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-7794695972364,-262336401966,0,70155136385,0,457539045419,0,0,[],[]⟩
 else ⟨0,-7468700770006,0,0,70155136385,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-8004557595309,-46598668971,11649667243,70197039529,0,81847659116,0,69898003456,[(8,90049257240)],[]⟩
 else (if j < 169 then ⟨-280620545540,0,-706857972081,0,70155136385,0,434173733780,0,0,[],[]⟩
 else ⟨-343191048965,0,0,0,80583553623,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-374160727387,0,-491600220552,11692522731,70155136385,0,146547691957,0,0,[(7,50219932075)],[]⟩
 else ⟨-140310272770,-8546800554632,-566444846140,0,70155136385,0,429508706719,0,0,[],[]⟩)
 else (if j < 174 then ⟨-140310272770,-8546800554632,0,0,70155136385,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-233469516945,-8802988476112,-350672828753,11644905522,70155136385,0,115158833188,0,0,[(7,69898625189)],[]⟩
 else ⟨0,-8073259895998,-426031720198,0,70155136385,0,430790911548,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-1142813016,-8011274335787,0,142851627,70202753594,0,0,0,0,[],[]⟩
 else ⟨-93075437887,-8318957286428,-210259702812,11634429736,70155136385,0,95505782306,0,0,[(7,76391134049)],[]⟩)
 else (if j < 181 then ⟨0,-7701155790517,-285618594257,0,70155136385,0,437718992892,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-7468700770006,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨0,-7864851108749,-70155136385,11692522731,70155136385,0,81847659116,0,70155136385,[(7,25966668770),(8,64082588470)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-420930818310,0,-870553290313,0,70155136385,0,374791181888,0,0,[(10,76616609719)],[]⟩
 else ⟨-483501321735,0,0,5261825828,75321727795,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-420930818310,0,-654781272927,0,70155136385,0,152322980420,0,0,[(7,47803151774)],[]⟩
 else (if j < 229 then ⟨-280620545540,-8929982372818,-730140164371,0,70155136385,0,365685181404,0,0,[],[]⟩
 else ⟨-280620545540,-8906167149508,0,0,70155136385,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-373795027221,-9163181424015,-514368146985,11646810210,70198944217,0,147760341958,0,0,[(6,51526897805)],[]⟩
 else ⟨-140310272770,-8546800554632,-589727038430,0,70155136385,0,360407794671,0,0,[],[]⟩)
 else (if j < 234 then ⟨-140310272770,-8546800554632,0,0,70155136385,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-233492373205,-8803401793487,-373977877304,11647762554,70198944217,0,112722606762,0,0,[(6,74445374648)],[]⟩
 else ⟨0,-8045463889086,-449313912488,0,70155136385,0,372887127753,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-8007750662319,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨-93189719188,-8291646975047,-233587607623,11648714899,70155136385,0,92330982073,0,69892289391,[(6,85794492165)],[]⟩)
 else (if j < 241 then ⟨0,-7696573407114,-308900786547,0,70155136385,0,388154896732,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-7468700770006,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨0,-7836455125003,-93283048918,11649667243,70197991873,0,81847659116,0,69898003456,[(6,76005308670),(9,14043948570)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-582097925555,0,-1034248608544,0,70155136385,0,246260312514,0,0,[],[]⟩
 else ⟨-644668428981,0,0,10428417238,70155136385,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-463025424932,-9413385680423,-893835482603,5261825828,70155136385,0,253805413678,0,0,[],[]⟩
 else (if j < 288 then ⟨-1725599296615,-9287101860556,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨-280811014376,-8906167149508,-753422356661,0,70155136385,0,223076742023,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1213888649584,-8906167149508,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨-140405507188,-8546800554632,-613009230720,0,70155136385,0,224057944145,0,0,[],[]⟩)
 else (if j < 294 then ⟨-547049892313,-8546800554632,0,0,70155136385,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-233850454617,-8804036054711,-397545772848,11692522731,70155136385,0,92046632072,464272482645,0,[(10,79850284283)],[]⟩
 else ⟨0,-8017667882173,-472596104778,0,70155136385,0,258362278200,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-8007750662319,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨-93540181847,-8264986162398,-257235500078,11692522731,70155136385,0,81847659116,498335119681,70155136385,[(10,90049257240)],[]⟩)
 else (if j < 301 then ⟨0,-7691991023711,-332182978837,0,70155136385,0,286083531683,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-7468700770006,0,0,70155136385,0,0,0,0,[],[]⟩
 else ⟨0,-7808059141257,-116410961451,11606811755,70240847361,0,81847659116,451445740848,69640870528,[(10,90049257240)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨6140429837819,0,-2033015867851,78339946042,93556970313,13902071496,692979833712,0,0,[],[]⟩
 else ⟨6627360604953,0,0,17473600150,222696038719,4604097599,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5535223760104,-3754938126655,-1703667678679,50397052908,110036836335,70155136385,492674118482,0,0,[(10,66266090017)],[]⟩
 else (if j < 344 then ⟨5683289588636,-1785076358165,0,3376146089,83024828888,70155136385,0,0,0,[],[]⟩
 else ⟨5606180731632,-3674408048458,-1667387357773,67735378219,89214876972,70155136385,449944929286,0,0,[(10,64301785882)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨5830352153584,-1330749217226,0,0,83024828888,70155136385,0,0,0,[],[]⟩
 else ⟨5746319582449,-3281839668266,-1527334217931,67778233707,85328464836,70155136385,392191971127,0,0,[],[]⟩)
 else (if j < 352 then ⟨5832569072315,-1503533233180,0,0,152071505908,70155136385,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5931685726618,-2903515267987,-1341884267475,56514265857,115382650498,70155136385,380847213302,0,0,[],[]⟩
 else ⟨6010725233140,-954937198030,0,0,133148561881,70155136385,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6026597284084,-2661619482905,-1247227938249,67863944683,90929203540,70155136385,344784557726,0,0,[(11,81394504970)],[]⟩
 else ⟨6180762883137,-486302698215,0,0,118284873267,70155136385,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1849953878380,-966679693552,32883496268,125947877477,70155136385,329877172413,0,0,[(10,119793178772)],[]⟩
 else (if j < 392 then ⟨0,-100973604746,0,0,98381759684,70155136385,0,0,0,[],[]⟩
 else ⟨6594128928208,0,-1972853767432,4088775647,7603747083,12440506155,138548296209,0,0,[(10,33348620147)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨6511528229034,0,0,0,237767629992,3946369371,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5302346562583,-4337573739684,-1971135815846,67692522731,96495494554,70155136385,613984506392,0,0,[(2,158557971776)],[]⟩
 else ⟨5498557737825,-2318515490097,0,6900076550,101711687448,70155136385,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5489255504324,-3802839640457,-1796005107812,61889116854,89222090169,70155136385,437796701061,0,0,[(2,254851930830)],[]⟩
 else (if j < 404 then ⟨5502555703613,-2573531751814,0,7450086648,169317830842,70155136385,0,0,0,[],[]⟩
 else ⟨5586052703267,-3606307040903,-1689317221327,67349678826,104547237530,70155136385,502792687925,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨5680364874480,-1922369453381,0,0,158018468441,70155136385,0,0,0,[],[]⟩
 else ⟨5725848710180,-3238269410293,-1549262176797,67435389802,104461526553,70155136385,458751261310,0,0,[],[]⟩)
 else (if j < 412 then ⟨5857617923444,-1378288977534,0,0,139547080343,70155136385,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5933228524190,-2757805203714,-1363636995011,56128566464,115768349891,70155136385,425119524320,0,0,[],[]⟩
 else ⟨6027953901936,-868793854049,0,0,124534227482,70155136385,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6073538796960,-1997315526655,-1130477864955,21388040041,150508876314,70155136385,370998532871,0,0,[(10,108753092811)],[]⟩
 else ⟨6204449926343,-415241568596,0,0,106441351664,70155136385,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1281208290218,-989961885842,14064566971,117271755903,70155136385,303608888376,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-733409084384,0,0,11692522731,70155136385,0,0,0,[],[]⟩
 else ⟨6399533077532,-3345370415119,-1996135959722,7360764528,138912706932,21515900913,609183185463,0,0,[(11,52300023783)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5343918105276,-2772196466159,0,3170702450,112605741438,70155136385,0,0,0,[],[]⟩
 else ⟨6503807160885,-3449959864879,-1855722833781,32917780659,138979135697,11000368558,705860689931,0,0,[(2,130536937183)],[]⟩)
 else (if j < 460 then ⟨5401592480033,-2730369958681,0,1687803666,155406589228,70155136385,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5418928945986,-3871041518012,-1854724854395,67778233707,104118682648,70155136385,578268089856,0,0,[],[]⟩
 else ⟨5566307558235,-2150471265634,0,0,144891990178,70155136385,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5652607978650,-3283381955255,-1667728296989,56128566464,115768349891,70155136385,520985761834,0,0,[],[]⟩
 else ⟨5719512363405,-1726632008754,0,0,138444723978,70155136385,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5792918251420,-2614392621874,-1434483455957,32894924399,139001991957,70155136385,451457154764,0,0,[],[]⟩
 else (if j < 472 then ⟨5883978133796,-1246487925777,0,0,126366975168,70155136385,0,0,0,[],[]⟩
 else ⟨5933228524190,-2292837251677,-1294173183187,32938732231,138958184125,70155136385,469530222203,0,0,[(2,422460099223)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨6110972699124,-983159995846,0,0,83024828888,70155136385,0,0,0,[],[]⟩
 else ⟨6073538796960,-1727995226004,-1153862910417,15604921815,156291994541,70155136385,501370388158,0,0,[(2,505114818736)],[]⟩)
 else (if j < 480 then ⟨6251282971894,-819099400456,0,0,11692522731,70155136385,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-1384261578337,-1013552637647,14064566971,157832349385,70155136385,555247034156,0,0,[(3,357384160958)],[]⟩
 else ⟨0,-288481778394,0,0,11692522731,70155136385,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-3060864046284,-2019418152013,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨5759929997605,-2570585849388,0,0,0,53798955542,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2603199141158,-1879005026071,0,0,0,171896916356,0,0,[],[]⟩
 else (if j < 520 then ⟨5526346562583,-2441868004514,0,11692522731,0,70155136385,0,0,0,[],[]⟩
 else ⟨0,-2145636447019,-1738591900130,0,0,0,171896916356,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5666656835353,-1985893032975,0,11692522731,0,70155136385,0,0,0,[],[]⟩
 else ⟨0,-1808562654882,-1598178774188,0,0,0,171896916356,0,0,[],[]⟩)
 else (if j < 528 then ⟨5830352153584,-1366222743204,0,0,0,70155136385,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1471488862745,-1457765648247,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨5970662426354,-910247771665,0,0,0,70155136385,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1134415070608,-1317352522305,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨6110972699124,-888086112628,0,0,0,70155136385,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-828526363850,-1176939396364,0,0,0,171896916356,0,0,[],[]⟩
 else (if j < 540 then ⟨6251282971894,-405076458371,0,0,0,70155136385,0,0,0,[],[]⟩
 else ⟨0,-561241091080,-1036526270422,0,0,0,171896916356,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,70155136385,0,0,0,[],[]⟩
 else ⟨5352933000977,-2959985961804,0,14122083574,97146912463,70155136385,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2480629591934,-1902287218361,0,0,0,171896916356,0,0,[],[]⟩
 else (if j < 580 then ⟨6672302937331,-2412717414142,0,0,183820630037,14026569921,0,0,0,[],[]⟩
 else ⟨0,-2022964686807,-1761874092420,0,0,0,171896916356,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6813470319864,-1655256039135,0,0,111423698306,13983714433,0,0,0,[],[]⟩
 else ⟨0,-1668252382112,-1621460966478,0,0,0,171896916356,0,0,[],[]⟩)
 else (if j < 588 then ⟨6635543637406,-1370368693920,0,987470582,132429459143,29698068078,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1331178589975,-1481047840537,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨5970662426354,-938376905607,0,0,30013248748,70155136385,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-994104797838,-1340634714595,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨6091670982130,-621428272013,0,4825429249,38513518891,70155136385,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-688216091080,-1200221588654,0,0,0,171896916356,0,0,[],[]⟩
 else (if j < 600 then ⟨6251282971894,-267285272770,0,0,63487500000,70155136385,0,0,0,[],[]⟩
 else ⟨0,-420930818310,-1059808462713,0,0,0,171896916356,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,63487500000,70155136385,0,0,0,[],[]⟩
 else ⟨7216148375178,-1705395739676,0,2962411746,0,6647814150,0,0,0,[],[⟨1,2,122,78783043831⟩]⟩)
 else (if j < 641 then ⟨0,-1900395137583,-1785156284710,0,0,0,171896916356,0,0,[],[]⟩
 else (if j < 644 then ⟨7122025312920,-1616946893857,0,0,0,6658528022,0,0,0,[],[⟨2,1,286,71521877998⟩]⟩
 else ⟨0,-1527942109342,-1644743158769,0,0,0,171896916356,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨7180787707669,-1437466379501,0,0,0,13898003456,0,0,0,[],[⟨2,1,286,82892646991⟩]⟩
 else ⟨0,-1190868317205,-1504330032827,0,0,0,171896916356,0,0,[],[]⟩)
 else (if j < 652 then ⟨6056392425140,-857390995301,0,0,0,70155136385,0,0,0,[],[⟨2,1,286,36371681416⟩]⟩
 else (if j < 653 then ⟨0,-853794525068,-1363916906886,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨6196702697910,-535222315451,0,0,0,70155136385,0,0,0,[],[⟨2,1,286,36371681416⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-547905818310,-1223503780944,0,0,0,171896916356,0,0,[],[]⟩
 else ⟨6294661433215,-523822114757,0,0,0,70155136385,0,0,0,[],[⟨2,1,286,61335598228⟩]⟩)
 else (if j < 661 then ⟨0,-280620545540,-1083090655003,0,0,0,171896916356,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-84474985202,0,0,82193531676,70155136385,0,0,0,[],[]⟩
 else ⟨7266826273802,-1796832974377,0,0,0,0,0,0,0,[],[⟨1,1,162,179683297438⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨7368182579858,-1381669506963,0,0,10177504600,0,0,0,0,[],[⟨1,1,162,160206314081⟩]⟩
 else ⟨7242784470916,-1078099784626,0,0,69853376264,13812292480,0,0,0,[],[⟨1,1,162,96017628693⟩]⟩)
 else (if j < 717 then ⟨6283742624905,-811727977315,0,0,86815751646,60472531570,0,0,0,[],[⟨1,1,162,41694492979⟩]⟩
 else (if j < 721 then ⟨7003555185359,-495818421239,0,0,159822942324,30203021166,0,0,0,[],[]⟩
 else ⟨0,-633068486497,0,0,167547677951,61284774612,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6988879111212,-2171227072830,0,0,0,0,0,0,0,[],[⟨1,2,186,217122707283⟩]⟩
 else (if j < 769 then ⟨6906695421623,-1733695741913,0,0,0,0,0,0,0,[],[⟨1,2,186,209306233679⟩]⟩
 else ⟨7095194792926,-1745217073236,0,0,0,0,0,0,0,[],[⟨1,2,186,238910815261⟩]⟩))
 else (if j < 777 then ⟨6552637131828,-805803153824,0,0,0,0,0,0,0,[],[⟨1,2,186,187995305612⟩]⟩
 else (if j < 781 then ⟨7480809644794,-280942211964,0,0,39293051384,13898955800,0,0,0,[],[⟨1,2,186,87279098797⟩]⟩
 else ⟨0,-1147527760008,0,0,209452340877,56127202651,0,0,0,[],[]⟩))))))))

def p34_clean40 : Book := ⟨34,true,false,42319878002819,-59008499670691,11424812150200,-215772017386,13200000000,518054068592509,70155136385,11692522731,⟨118,23,14,1,0,0,1,45⟩,p34_clean40Rates⟩
def p34_clean40Root : AcrossRates := ⟨8000000000,89256344923,3879880655214,-1437829895827,-1409187476105,3737701208284,1,48⟩

theorem p34_clean40_upper : weightedUpper p34_clean40 = -21272631345983 := by decide +kernel

theorem p34_clean40_private : PrivOK p34_clean40 := by
  have a : groups.all (fun p => (p34_clean40.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_clean40Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_clean40Test0 : p34_clean40Keys0.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_clean40Test2 : p34_clean40Keys2.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_clean40Test4 : p34_clean40Keys4.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_clean40Test6 : p34_clean40Keys6.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_clean40Test8 : p34_clean40Keys8.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_clean40Test10 : p34_clean40Keys10.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_clean40Test12 : p34_clean40Keys12.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_clean40Test14 : p34_clean40Keys14.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_clean40Test16 : p34_clean40Keys16.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_clean40Test18 : p34_clean40Keys18.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_clean40Test20 : p34_clean40Keys20.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_clean40Test22 : p34_clean40Keys22.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_clean40Test24 : p34_clean40Keys24.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_clean40Test26 : p34_clean40Keys26.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_clean40Test28 : p34_clean40Keys28.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_clean40Test30 : p34_clean40Keys30.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_clean40Test32 : p34_clean40Keys32.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_clean40Test34 : p34_clean40Keys34.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_clean40Test36 : p34_clean40Keys36.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_clean40Test38 : p34_clean40Keys38.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_clean40Test40 : p34_clean40Keys40.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_clean40Test42 : p34_clean40Keys42.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_clean40Test44 : p34_clean40Keys44.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_clean40Test46 : p34_clean40Keys46.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_clean40Test48 : p34_clean40Keys48.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_clean40Test50 : p34_clean40Keys50.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_clean40Test52 : p34_clean40Keys52.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_clean40Test54 : p34_clean40Keys54.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_clean40Test56 : p34_clean40Keys56.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_clean40Test58 : p34_clean40Keys58.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_clean40Test60 : p34_clean40Keys60.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_clean40Test62 : p34_clean40Keys62.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_clean40Test64 : p34_clean40Keys64.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_clean40Test66 : p34_clean40Keys66.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_clean40Test68 : p34_clean40Keys68.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_clean40Test70 : p34_clean40Keys70.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_clean40Test72 : p34_clean40Keys72.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_clean40Test74 : p34_clean40Keys74.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_clean40Test76 : p34_clean40Keys76.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_clean40Test78 : p34_clean40Keys78.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_clean40Test80 : p34_clean40Keys80.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_clean40Test82 : p34_clean40Keys82.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_clean40Test84 : p34_clean40Keys84.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_clean40Test86 : p34_clean40Keys86.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_clean40Test88 : p34_clean40Keys88.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_clean40Test90 : p34_clean40Keys90.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_clean40Test92 : p34_clean40Keys92.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_clean40Test94 : p34_clean40Keys94.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_clean40Test96 : p34_clean40Keys96.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_clean40Test98 : p34_clean40Keys98.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_clean40Test100 : p34_clean40Keys100.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_clean40Test102 : p34_clean40Keys102.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_clean40Test104 : p34_clean40Keys104.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_clean40Test106 : p34_clean40Keys106.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_clean40Test108 : p34_clean40Keys108.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_clean40Test110 : p34_clean40Keys110.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_clean40Test112 : p34_clean40Keys112.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_clean40Test114 : p34_clean40Keys114.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_clean40Test116 : p34_clean40Keys116.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_clean40Test118 : p34_clean40Keys118.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_clean40Test120 : p34_clean40Keys120.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_clean40Test122 : p34_clean40Keys122.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_clean40Test124 : p34_clean40Keys124.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_clean40Test126 : p34_clean40Keys126.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_clean40Test128 : p34_clean40Keys128.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_clean40Test130 : p34_clean40Keys130.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_clean40Test132 : p34_clean40Keys132.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_clean40Test134 : p34_clean40Keys134.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_clean40Test136 : p34_clean40Keys136.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_clean40Test138 : p34_clean40Keys138.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_clean40Test140 : p34_clean40Keys140.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_clean40Test142 : p34_clean40Keys142.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_clean40Test144 : p34_clean40Keys144.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_clean40Test146 : p34_clean40Keys146.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_clean40Test148 : p34_clean40Keys148.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_clean40Test150 : p34_clean40Keys150.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_clean40Test152 : p34_clean40Keys152.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_clean40Test154 : p34_clean40Keys154.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_clean40Test156 : p34_clean40Keys156.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_clean40Test158 : p34_clean40Keys158.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel
private def p34_clean40Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_clean40Test160 : p34_clean40Keys160.all (sevenTest true p34_clean40 p34_clean40Root) = true := by decide +kernel

theorem p34_clean40_checked : SevenChecked true p34_clean40 p34_clean40Root := by
  apply seven_of_test
  rw [show groups = p34_clean40Keys0 ++ p34_clean40Keys2 ++ p34_clean40Keys4 ++ p34_clean40Keys6 ++ p34_clean40Keys8 ++ p34_clean40Keys10 ++ p34_clean40Keys12 ++ p34_clean40Keys14 ++ p34_clean40Keys16 ++ p34_clean40Keys18 ++ p34_clean40Keys20 ++ p34_clean40Keys22 ++ p34_clean40Keys24 ++ p34_clean40Keys26 ++ p34_clean40Keys28 ++ p34_clean40Keys30 ++ p34_clean40Keys32 ++ p34_clean40Keys34 ++ p34_clean40Keys36 ++ p34_clean40Keys38 ++ p34_clean40Keys40 ++ p34_clean40Keys42 ++ p34_clean40Keys44 ++ p34_clean40Keys46 ++ p34_clean40Keys48 ++ p34_clean40Keys50 ++ p34_clean40Keys52 ++ p34_clean40Keys54 ++ p34_clean40Keys56 ++ p34_clean40Keys58 ++ p34_clean40Keys60 ++ p34_clean40Keys62 ++ p34_clean40Keys64 ++ p34_clean40Keys66 ++ p34_clean40Keys68 ++ p34_clean40Keys70 ++ p34_clean40Keys72 ++ p34_clean40Keys74 ++ p34_clean40Keys76 ++ p34_clean40Keys78 ++ p34_clean40Keys80 ++ p34_clean40Keys82 ++ p34_clean40Keys84 ++ p34_clean40Keys86 ++ p34_clean40Keys88 ++ p34_clean40Keys90 ++ p34_clean40Keys92 ++ p34_clean40Keys94 ++ p34_clean40Keys96 ++ p34_clean40Keys98 ++ p34_clean40Keys100 ++ p34_clean40Keys102 ++ p34_clean40Keys104 ++ p34_clean40Keys106 ++ p34_clean40Keys108 ++ p34_clean40Keys110 ++ p34_clean40Keys112 ++ p34_clean40Keys114 ++ p34_clean40Keys116 ++ p34_clean40Keys118 ++ p34_clean40Keys120 ++ p34_clean40Keys122 ++ p34_clean40Keys124 ++ p34_clean40Keys126 ++ p34_clean40Keys128 ++ p34_clean40Keys130 ++ p34_clean40Keys132 ++ p34_clean40Keys134 ++ p34_clean40Keys136 ++ p34_clean40Keys138 ++ p34_clean40Keys140 ++ p34_clean40Keys142 ++ p34_clean40Keys144 ++ p34_clean40Keys146 ++ p34_clean40Keys148 ++ p34_clean40Keys150 ++ p34_clean40Keys152 ++ p34_clean40Keys154 ++ p34_clean40Keys156 ++ p34_clean40Keys158 ++ p34_clean40Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_clean40Test0, p34_clean40Test2, p34_clean40Test4, p34_clean40Test6, p34_clean40Test8, p34_clean40Test10, p34_clean40Test12, p34_clean40Test14, p34_clean40Test16, p34_clean40Test18, p34_clean40Test20, p34_clean40Test22, p34_clean40Test24, p34_clean40Test26, p34_clean40Test28, p34_clean40Test30, p34_clean40Test32, p34_clean40Test34, p34_clean40Test36, p34_clean40Test38, p34_clean40Test40, p34_clean40Test42, p34_clean40Test44, p34_clean40Test46, p34_clean40Test48, p34_clean40Test50, p34_clean40Test52, p34_clean40Test54, p34_clean40Test56, p34_clean40Test58, p34_clean40Test60, p34_clean40Test62, p34_clean40Test64, p34_clean40Test66, p34_clean40Test68, p34_clean40Test70, p34_clean40Test72, p34_clean40Test74, p34_clean40Test76, p34_clean40Test78, p34_clean40Test80, p34_clean40Test82, p34_clean40Test84, p34_clean40Test86, p34_clean40Test88, p34_clean40Test90, p34_clean40Test92, p34_clean40Test94, p34_clean40Test96, p34_clean40Test98, p34_clean40Test100, p34_clean40Test102, p34_clean40Test104, p34_clean40Test106, p34_clean40Test108, p34_clean40Test110, p34_clean40Test112, p34_clean40Test114, p34_clean40Test116, p34_clean40Test118, p34_clean40Test120, p34_clean40Test122, p34_clean40Test124, p34_clean40Test126, p34_clean40Test128, p34_clean40Test130, p34_clean40Test132, p34_clean40Test134, p34_clean40Test136, p34_clean40Test138, p34_clean40Test140, p34_clean40Test142, p34_clean40Test144, p34_clean40Test146, p34_clean40Test148, p34_clean40Test150, p34_clean40Test152, p34_clean40Test154, p34_clean40Test156, p34_clean40Test158, p34_clean40Test160]

end Erdos151.Order67.Master
