import order67_lean.master.CleanCheck

/-! Integer prices for H = 33 at 26 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-570261610422,0,6591387621,0,71897308319,0,0,[(10,157157918157)],[]⟩
 else ⟨0,0,0,0,51541238758,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,6591387621,0,7117885682,0,0,[(10,43105596073)],[]⟩
 else (if j < 57 then ⟨0,0,-583444385665,0,6591387621,0,77385856484,0,0,[],[]⟩
 else ⟨-5249313683399,0,0,0,6591387621,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-13182775243,0,6591387621,0,6591387621,0,0,[(9,41364943636)],[]⟩
 else ⟨0,-847681869015,-570261610422,0,6591387621,0,74189512346,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5446345900551,0,0,6591387621,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-847681869015,0,0,6591387621,0,7069211007,0,0,[(9,43286854318)],[]⟩
 else ⟨-13182775243,0,-596627160907,0,6591387621,0,83582208824,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2282623508366,0,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨-13182775243,0,-26365550485,0,6591387621,0,6591387621,19972540829,0,[(8,39334884338)],[]⟩)
 else (if j < 117 then ⟨0,-893617282202,-583444385665,0,6591387621,0,79408406365,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-4794279233884,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨0,-893617282202,-13182775243,0,6591387621,0,9690133181,0,0,[(8,43362810967)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-834499093772,-570261610422,0,6591387621,0,76443430569,0,0,[],[]⟩
 else ⟨0,-2511655725518,0,0,6591387621,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-834499093772,0,0,6591387621,0,7016628550,0,0,[(8,43513427125)],[]⟩
 else (if j < 169 then ⟨-26365550485,0,-609809936150,0,6591387621,0,90503753863,0,0,[],[]⟩
 else ⟨-1293726783355,0,0,0,6591387621,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-26365550485,0,-39548325728,0,6591387621,0,17637251751,0,0,[(7,31018367862)],[]⟩
 else ⟨-13182775243,-959021930682,-596627160907,0,6591387621,0,84613239527,0,0,[],[]⟩)
 else (if j < 174 then ⟨-13182775243,-4115847016732,0,0,6591387621,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-13182775243,-959021930682,-26365550485,0,6591387621,0,12205051046,0,0,[(7,38318959865)],[]⟩
 else ⟨0,-889462328770,-583444385665,0,6591387621,0,80601952747,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2201622392185,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨-123641416543,-889462328770,-13182775243,0,6591387621,0,6591387621,0,0,[(7,41061847442)],[]⟩)
 else (if j < 181 then ⟨0,-1817388652921,-570261610422,0,6591387621,0,28595597220,0,0,[(9,17330674740)],[]⟩
 else (if j < 182 then ⟨0,-1554759000507,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨0,-827641620498,0,0,6591387621,0,6591387621,0,0,[(7,43804735020)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-39548325728,0,-622992711393,0,6591387621,0,98004404193,0,0,[],[]⟩
 else ⟨-799278420850,0,0,0,6591387621,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-39548325728,0,-52731100970,0,6591387621,0,25220231494,0,0,[(6,23076467726)],[]⟩
 else (if j < 229 then ⟨-26365550485,-1041755110690,-609809936150,0,6591387621,0,89156985391,0,0,[],[]⟩
 else ⟨-26365550485,-3411049249095,0,0,6591387621,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-26365550485,-1041755110690,-39548325728,0,6591387621,0,6591387621,440186683341,0,[(6,104958272287)],[]⟩
 else ⟨-13182775243,-959021930682,-596627160907,0,6591387621,0,83333497231,0,0,[],[]⟩)
 else (if j < 234 then ⟨-13182775243,-1878406283609,0,0,6591387621,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-13182775243,-959021930682,-26365550485,0,6591387621,0,11132411390,0,0,[(6,34793860570)],[]⟩
 else ⟨0,-889462328770,-583444385665,0,6591387621,0,79674793315,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1358736778285,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨0,-889462328770,-13182775243,0,6591387621,0,7932375883,0,0,[(6,37993896077)],[]⟩)
 else (if j < 241 then ⟨0,-1336443537145,-570261610422,0,6591387621,0,33550663578,0,0,[(9,12375608382)],[]⟩
 else (if j < 242 then ⟨0,-1092310638002,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨0,-827641620498,0,0,6591387621,0,6591387621,0,0,[(6,41193931583)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-52731100970,0,-636175486635,0,6591387621,0,45926271960,0,0,[],[]⟩
 else ⟨-502609403346,0,0,0,6591387621,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-39548325728,-1124488290698,-622992711393,0,6591387621,0,91930831893,0,0,[],[]⟩
 else (if j < 288 then ⟨-39548325728,-2679885930972,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨-26365550485,-1041755110690,-609809936150,0,6591387621,0,82476983066,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-26365550485,-1542007399790,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨-13182775243,-959021930682,-596627160907,0,6591387621,0,77114334519,0,0,[],[]⟩)
 else (if j < 294 then ⟨-13182775243,-1153926039234,0,0,6591387621,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-13182775243,-959021930682,-26365550485,0,6591387621,0,8729660609,222672505719,0,[(10,37196611350)],[]⟩
 else ⟨0,-1214131762049,-583444385665,0,6591387621,0,36096649619,0,0,[(9,9829622340)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-255326570259,-889462328770,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨0,-889462328770,-13182775243,0,6591387621,0,6591387621,224855022561,0,[(10,39334884338)],[]⟩)
 else (if j < 301 then ⟨0,-1058198934501,-570261610422,0,6591387621,0,39744496525,0,0,[(9,6181775435)],[]⟩
 else (if j < 302 then ⟨0,-827641620498,0,0,6591387621,0,0,0,0,[],[]⟩
 else ⟨0,-827641620498,0,0,6591387621,0,6767464169,236277032330,0,[(10,39158807791)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨288855366666,0,-1237566476570,45926271960,0,6591387621,199128264299,0,0,[],[]⟩
 else ⟨53164368318,0,0,0,0,6591387621,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨302038141909,-1327096700550,-1224383701328,45926271960,0,6591387621,159077108910,0,0,[],[]⟩
 else (if j < 344 then ⟨636757465133,-3249332150738,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨315220917152,-1255463442829,-1211200926085,45926271960,0,6591387621,123896827062,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨649940240375,-1524918410780,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨328403692394,-1183830185107,-1198018150842,45926271960,0,6591387621,93587418753,0,0,[],[]⟩)
 else (if j < 352 then ⟨663123015618,-894157465133,0,0,0,6591387621,0,0,0,[],[]⟩
 else (if j < 353 then ⟨341586467637,-1124953356432,-1184835375600,45926271960,0,6591387621,64643973814,0,0,[(3,6618425585)],[]⟩
 else ⟨676305790861,-566020120188,0,0,0,6591387621,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨484301196009,-742817257255,-1042120647228,29734777819,16191494141,6591387621,66271844792,0,0,[],[]⟩
 else ⟨689488566103,-363864603124,0,0,0,6591387621,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-468567635615,-974952020663,20737135932,7193852254,6591387621,39864346431,0,0,[(9,6061925528)],[]⟩
 else (if j < 392 then ⟨0,-224700000000,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨381134793365,0,-1250749251813,45926271960,0,0,293818324840,0,0,[(10,38048777387)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨214988177842,0,0,0,0,6591387621,0,0,0,[],[]⟩
 else (if j < 397 then ⟨394317568607,-1392908176708,-1237566476570,45926271960,0,0,223213063424,0,0,[(10,43268372772)],[]⟩
 else ⟨603534441374,-2809658718427,0,6591387621,0,6591387621,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨302038141909,-1321274918986,-1224383701328,45926271960,0,6591387621,164857653033,0,0,[],[]⟩
 else (if j < 404 then ⟨630432163164,-1306568491120,0,3162650984,0,6591387621,0,0,0,[],[]⟩
 else ⟨315220917152,-1249641661265,-1211200926085,45926271960,0,6591387621,117104246763,0,0,[(10,49744970429)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨649940240375,-781478940520,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨328403692394,-1186056269812,-1198018150842,45926271960,0,6591387621,74645184236,0,0,[(10,51664991733)],[]⟩)
 else (if j < 412 then ⟨663123015618,-526268098850,0,0,0,6591387621,0,0,0,[],[]⟩
 else (if j < 413 then ⟨471118420766,-795033763749,-1055303422470,29734777819,16191494141,6591387621,93395717681,0,0,[],[]⟩
 else ⟨676305790861,-343736096150,0,0,0,6591387621,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨484301196009,-729634482012,-1042120647228,29734777819,16191494141,6591387621,70059434572,0,0,[(10,68458229654)],[]⟩
 else ⟨689488566103,-217653835936,0,0,0,6591387621,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-447435265375,-993758511500,12691002493,32689364550,6591387621,52693723695,0,0,[(10,74285005210)],[]⟩
 else (if j < 452 then ⟨0,-123828571429,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨381134793365,-4786504293329,-1250749251813,45926271960,0,0,6591387621,0,0,[(9,39334884338)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨590351666131,-2325176001028,0,6591387621,0,6591387621,0,0,0,[],[]⟩
 else ⟨394317568607,-1387086395143,-1237566476570,45926271960,0,0,234428659806,0,0,[],[]⟩)
 else (if j < 460 then ⟨603534441374,-1131226010669,0,6591387621,0,6591387621,0,0,0,[],[]⟩
 else (if j < 461 then ⟨302038141909,-1315453137422,-1224383701328,45926271960,0,6591387621,151723784634,0,0,[],[]⟩
 else ⟨630432163164,-671880201955,0,3162650984,0,6591387621,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨315220917152,-1243819879700,-1211200926085,45926271960,0,6591387621,83345561006,0,0,[],[]⟩
 else ⟨649940240375,-425759205390,0,0,0,6591387621,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨457935645524,-835514420505,-1068486197713,29734777819,16191494141,6591387621,123750960390,0,0,[],[]⟩
 else (if j < 472 then ⟨663123015618,-305534479080,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨536138199753,-652833491921,-1039048477724,21607305445,24318966515,6591387621,109177870250,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨676305790861,-195546746792,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨588357841109,-493124189889,-1010216716245,13782812327,32143459633,6591387621,106050816304,0,0,[(10,65653761458)],[]⟩)
 else (if j < 480 then ⟨113533866073,-30938330798,0,0,0,6591387621,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-263809360960,-974952020663,3169285911,32807835714,6591387621,73265104873,0,0,[(9,84923370873)],[]⟩
 else ⟨0,-48175000000,0,0,0,6591387621,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-391219441270,-1067231447362,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨146563689455,-2133324056774,0,75247659948,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-312590663324,-1054048672119,0,0,0,45926271960,0,0,[],[]⟩
 else (if j < 520 then ⟨761727744285,-497648280738,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-260657421784,-1040865896876,0,0,0,45926271960,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨706335786790,-326539061208,0,0,0,3428736637,0,0,0,[],[]⟩
 else ⟨0,-208724180243,-1027683121634,0,0,0,45926271960,0,0,[],[]⟩)
 else (if j < 528 then ⟨649940240375,-244327364312,0,0,0,6591387621,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-156790938702,-1014500346391,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨663123015618,-174378732566,0,0,0,6591387621,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-114607762567,-1001317571149,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨676305790861,-103411497250,0,0,0,6591387621,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-83669431769,-988134795906,0,0,0,45926271960,0,0,[],[]⟩
 else (if j < 540 then ⟨561872196871,-30938330798,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨0,-52731100970,-974952020663,0,0,0,45926271960,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,6591387621,0,0,0,[],[]⟩
 else ⟨305789101257,-1655647821368,0,55344483473,8861364078,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-305576791179,-1054048672119,0,0,0,45926271960,0,0,[],[]⟩
 else (if j < 580 then ⟨753502540156,-280422572677,0,1028150516,7850500772,0,0,0,0,[],[]⟩
 else ⟨0,-247474646541,-1040865896876,0,0,0,45926271960,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨774910519528,-207926320813,0,0,18745946589,0,0,0,0,[],[]⟩
 else ⟨0,-195541405000,-1027683121634,0,0,0,45926271960,0,0,[],[]⟩)
 else (if j < 588 then ⟨649940240375,-174345448324,0,0,15201793419,6591387621,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-143608163460,-1014500346391,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨656797713649,-167312857420,0,3162650984,7235420515,6591387621,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-101424987324,-1001317571149,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨676305790861,-68377247895,0,0,7383482229,6591387621,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-70486656526,-988134795906,0,0,0,45926271960,0,0,[],[]⟩
 else (if j < 600 then ⟨593897397005,-40427508195,0,0,13622366476,6591387621,0,0,0,[],[]⟩
 else ⟨0,-39548325728,-974952020663,0,0,0,45926271960,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,8877777778,6591387621,0,0,0,[],[]⟩
 else ⟨824439645451,-348228390607,0,4236076008,0,0,0,0,0,[],[⟨1,2,122,17389900478⟩]⟩)
 else (if j < 641 then ⟨0,-234291871298,-1040865896876,0,0,0,45926271960,0,0,[],[]⟩
 else (if j < 644 then ⟨867641581935,-177857492984,0,0,0,0,0,0,0,[],[⟨1,2,122,15455177068⟩]⟩
 else ⟨0,-182358629758,-1027683121634,0,0,0,45926271960,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨814082407181,-138608599524,0,0,0,0,0,0,0,[],[⟨2,1,286,8663037470⟩]⟩
 else ⟨0,-130425388217,-1014500346391,0,0,0,45926271960,0,0,[],[]⟩)
 else (if j < 652 then ⟨679399910020,-104889054566,0,0,0,6591387621,0,0,0,[],[⟨2,1,286,5425631467⟩]⟩
 else (if j < 653 then ⟨0,-88242212082,-1001317571149,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨697056341453,-85433366897,0,0,0,6591387621,0,0,0,[],[⟨2,1,286,6916850197⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-57303881283,-988134795906,0,0,0,45926271960,0,0,[],[]⟩
 else ⟨716465411960,-75325087621,0,0,0,6591387621,0,0,0,[],[⟨2,1,286,8992281952⟩]⟩)
 else (if j < 661 then ⟨0,-26365550485,-974952020663,0,0,0,45926271960,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-51739886890,0,0,0,6591387621,0,0,0,[],[⟨2,1,286,9687616575⟩]⟩
 else ⟨814792766261,-219384615385,0,0,0,0,0,0,0,[],[⟨1,1,162,21938461538⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨831719758801,-175507692308,0,0,0,0,0,0,0,[],[⟨1,2,156,3744217297⟩,⟨1,1,162,18194244242⟩]⟩
 else ⟨842489875528,-130203072177,0,0,0,0,0,0,0,[],[⟨1,1,162,20606902757⟩]⟩)
 else (if j < 717 then ⟨693496397031,-136686390761,0,0,8504478639,6591387621,0,0,0,[],[⟨1,1,162,11735849739⟩]⟩
 else (if j < 721 then ⟨578243017720,-98434332795,0,0,15763024155,6591387621,0,0,0,[],[⟨1,1,162,4532464267⟩]⟩
 else ⟨0,-95457710732,0,0,809084508,6591387621,0,0,0,[],[⟨1,1,162,22037942209⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨767171625887,-347798009562,0,0,0,0,0,0,0,[],[⟨1,2,186,34779800956⟩]⟩
 else (if j < 769 then ⟨780354401130,-309914248878,0,0,0,0,0,0,0,[],[⟨1,2,186,34779800956⟩]⟩
 else ⟨793537176372,-276970685282,0,0,0,0,0,0,0,[],[⟨1,2,186,34779800956⟩]⟩))
 else (if j < 777 then ⟨749398590138,-310428152320,0,1290591887,0,1290591887,0,0,0,[],[⟨1,2,186,40075998117⟩]⟩
 else (if j < 781 then ⟨610896302646,-177623227914,0,0,0,0,0,0,0,[],[⟨1,2,186,34805765555⟩]⟩
 else ⟨0,-174052586040,0,0,0,2910890782,0,0,0,[],[⟨1,2,186,32905738079⟩]⟩))))))))

def p33_clean26 : Book := ⟨33,true,false,6035828716498,-6803443516079,298666666667,-570261610422,1885714286,22505524639544,6591387621,0,⟨83,9,24,1,0,0,0,0⟩,p33_clean26Rates⟩
def p33_clean26Root : AcrossRates := ⟨8000000000,2666666667,138666666667,27498817833,-922724279709,1050724279709,6,30⟩

theorem p33_clean26_upper : weightedUpper p33_clean26 = -1993992706924 := by decide +kernel

theorem p33_clean26_private : PrivOK p33_clean26 := by
  have a : groups.all (fun p => (p33_clean26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean26Test0 : p33_clean26Keys0.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean26Test2 : p33_clean26Keys2.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean26Test4 : p33_clean26Keys4.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean26Test6 : p33_clean26Keys6.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean26Test8 : p33_clean26Keys8.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean26Test10 : p33_clean26Keys10.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean26Test12 : p33_clean26Keys12.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean26Test14 : p33_clean26Keys14.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean26Test16 : p33_clean26Keys16.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean26Test18 : p33_clean26Keys18.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean26Test20 : p33_clean26Keys20.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean26Test22 : p33_clean26Keys22.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean26Test24 : p33_clean26Keys24.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean26Test26 : p33_clean26Keys26.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean26Test28 : p33_clean26Keys28.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean26Test30 : p33_clean26Keys30.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean26Test32 : p33_clean26Keys32.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean26Test34 : p33_clean26Keys34.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean26Test36 : p33_clean26Keys36.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean26Test38 : p33_clean26Keys38.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean26Test40 : p33_clean26Keys40.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean26Test42 : p33_clean26Keys42.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean26Test44 : p33_clean26Keys44.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean26Test46 : p33_clean26Keys46.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean26Test48 : p33_clean26Keys48.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean26Test50 : p33_clean26Keys50.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean26Test52 : p33_clean26Keys52.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean26Test54 : p33_clean26Keys54.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean26Test56 : p33_clean26Keys56.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean26Test58 : p33_clean26Keys58.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean26Test60 : p33_clean26Keys60.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean26Test62 : p33_clean26Keys62.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean26Test64 : p33_clean26Keys64.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean26Test66 : p33_clean26Keys66.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean26Test68 : p33_clean26Keys68.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean26Test70 : p33_clean26Keys70.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean26Test72 : p33_clean26Keys72.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean26Test74 : p33_clean26Keys74.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean26Test76 : p33_clean26Keys76.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean26Test78 : p33_clean26Keys78.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean26Test80 : p33_clean26Keys80.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean26Test82 : p33_clean26Keys82.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean26Test84 : p33_clean26Keys84.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean26Test86 : p33_clean26Keys86.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean26Test88 : p33_clean26Keys88.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean26Test90 : p33_clean26Keys90.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean26Test92 : p33_clean26Keys92.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean26Test94 : p33_clean26Keys94.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean26Test96 : p33_clean26Keys96.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean26Test98 : p33_clean26Keys98.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean26Test100 : p33_clean26Keys100.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean26Test102 : p33_clean26Keys102.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean26Test104 : p33_clean26Keys104.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean26Test106 : p33_clean26Keys106.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean26Test108 : p33_clean26Keys108.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean26Test110 : p33_clean26Keys110.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean26Test112 : p33_clean26Keys112.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean26Test114 : p33_clean26Keys114.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean26Test116 : p33_clean26Keys116.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean26Test118 : p33_clean26Keys118.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean26Test120 : p33_clean26Keys120.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean26Test122 : p33_clean26Keys122.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean26Test124 : p33_clean26Keys124.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean26Test126 : p33_clean26Keys126.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean26Test128 : p33_clean26Keys128.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean26Test130 : p33_clean26Keys130.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean26Test132 : p33_clean26Keys132.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean26Test134 : p33_clean26Keys134.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean26Test136 : p33_clean26Keys136.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean26Test138 : p33_clean26Keys138.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean26Test140 : p33_clean26Keys140.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean26Test142 : p33_clean26Keys142.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean26Test144 : p33_clean26Keys144.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean26Test146 : p33_clean26Keys146.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean26Test148 : p33_clean26Keys148.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean26Test150 : p33_clean26Keys150.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean26Test152 : p33_clean26Keys152.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean26Test154 : p33_clean26Keys154.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean26Test156 : p33_clean26Keys156.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean26Test158 : p33_clean26Keys158.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel
private def p33_clean26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean26Test160 : p33_clean26Keys160.all (cleanTest p33_clean26 p33_clean26Root) = true := by decide +kernel

theorem p33_clean26_checked : CleanChecked p33_clean26 p33_clean26Root := by
  apply clean_of_test
  rw [show groups = p33_clean26Keys0 ++ p33_clean26Keys2 ++ p33_clean26Keys4 ++ p33_clean26Keys6 ++ p33_clean26Keys8 ++ p33_clean26Keys10 ++ p33_clean26Keys12 ++ p33_clean26Keys14 ++ p33_clean26Keys16 ++ p33_clean26Keys18 ++ p33_clean26Keys20 ++ p33_clean26Keys22 ++ p33_clean26Keys24 ++ p33_clean26Keys26 ++ p33_clean26Keys28 ++ p33_clean26Keys30 ++ p33_clean26Keys32 ++ p33_clean26Keys34 ++ p33_clean26Keys36 ++ p33_clean26Keys38 ++ p33_clean26Keys40 ++ p33_clean26Keys42 ++ p33_clean26Keys44 ++ p33_clean26Keys46 ++ p33_clean26Keys48 ++ p33_clean26Keys50 ++ p33_clean26Keys52 ++ p33_clean26Keys54 ++ p33_clean26Keys56 ++ p33_clean26Keys58 ++ p33_clean26Keys60 ++ p33_clean26Keys62 ++ p33_clean26Keys64 ++ p33_clean26Keys66 ++ p33_clean26Keys68 ++ p33_clean26Keys70 ++ p33_clean26Keys72 ++ p33_clean26Keys74 ++ p33_clean26Keys76 ++ p33_clean26Keys78 ++ p33_clean26Keys80 ++ p33_clean26Keys82 ++ p33_clean26Keys84 ++ p33_clean26Keys86 ++ p33_clean26Keys88 ++ p33_clean26Keys90 ++ p33_clean26Keys92 ++ p33_clean26Keys94 ++ p33_clean26Keys96 ++ p33_clean26Keys98 ++ p33_clean26Keys100 ++ p33_clean26Keys102 ++ p33_clean26Keys104 ++ p33_clean26Keys106 ++ p33_clean26Keys108 ++ p33_clean26Keys110 ++ p33_clean26Keys112 ++ p33_clean26Keys114 ++ p33_clean26Keys116 ++ p33_clean26Keys118 ++ p33_clean26Keys120 ++ p33_clean26Keys122 ++ p33_clean26Keys124 ++ p33_clean26Keys126 ++ p33_clean26Keys128 ++ p33_clean26Keys130 ++ p33_clean26Keys132 ++ p33_clean26Keys134 ++ p33_clean26Keys136 ++ p33_clean26Keys138 ++ p33_clean26Keys140 ++ p33_clean26Keys142 ++ p33_clean26Keys144 ++ p33_clean26Keys146 ++ p33_clean26Keys148 ++ p33_clean26Keys150 ++ p33_clean26Keys152 ++ p33_clean26Keys154 ++ p33_clean26Keys156 ++ p33_clean26Keys158 ++ p33_clean26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean26Test0, p33_clean26Test2, p33_clean26Test4, p33_clean26Test6, p33_clean26Test8, p33_clean26Test10, p33_clean26Test12, p33_clean26Test14, p33_clean26Test16, p33_clean26Test18, p33_clean26Test20, p33_clean26Test22, p33_clean26Test24, p33_clean26Test26, p33_clean26Test28, p33_clean26Test30, p33_clean26Test32, p33_clean26Test34, p33_clean26Test36, p33_clean26Test38, p33_clean26Test40, p33_clean26Test42, p33_clean26Test44, p33_clean26Test46, p33_clean26Test48, p33_clean26Test50, p33_clean26Test52, p33_clean26Test54, p33_clean26Test56, p33_clean26Test58, p33_clean26Test60, p33_clean26Test62, p33_clean26Test64, p33_clean26Test66, p33_clean26Test68, p33_clean26Test70, p33_clean26Test72, p33_clean26Test74, p33_clean26Test76, p33_clean26Test78, p33_clean26Test80, p33_clean26Test82, p33_clean26Test84, p33_clean26Test86, p33_clean26Test88, p33_clean26Test90, p33_clean26Test92, p33_clean26Test94, p33_clean26Test96, p33_clean26Test98, p33_clean26Test100, p33_clean26Test102, p33_clean26Test104, p33_clean26Test106, p33_clean26Test108, p33_clean26Test110, p33_clean26Test112, p33_clean26Test114, p33_clean26Test116, p33_clean26Test118, p33_clean26Test120, p33_clean26Test122, p33_clean26Test124, p33_clean26Test126, p33_clean26Test128, p33_clean26Test130, p33_clean26Test132, p33_clean26Test134, p33_clean26Test136, p33_clean26Test138, p33_clean26Test140, p33_clean26Test142, p33_clean26Test144, p33_clean26Test146, p33_clean26Test148, p33_clean26Test150, p33_clean26Test152, p33_clean26Test154, p33_clean26Test156, p33_clean26Test158, p33_clean26Test160]

end Erdos151.Order67.Master
