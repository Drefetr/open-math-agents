import order67_lean.master.CleanCheck

/-! Integer prices for H = 33 at 54 ≤ E ≤ 80. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,3641635145,0,31515235787,0,0,[(10,12094675837)],[]⟩
 else ⟨0,0,0,0,11526981811,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-8283339972,10078896531,3641635145,0,13720531676,6312809339,11760455723,[],[]⟩
 else (if j < 57 then ⟨-27876313864,0,-27441063353,4646052311,3641635145,0,39447919312,0,0,[],[]⟩
 else ⟨-927481453338,0,0,0,3641635145,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-71339067629,0,-35724403325,10078896531,3641635145,0,13720531676,861095631,11760455723,[],[]⟩
 else ⟨0,-1546655309774,-20157793062,336311838,3641635145,0,18316298760,0,2017871030,[(9,13530711047)],[]⟩)
 else (if j < 62 then ⟨0,-1038032300524,0,0,3641635145,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-420397452660,-25000825264,10010977087,3709554590,0,13720531676,3801022891,11760455723,[],[]⟩
 else ⟨-35159584154,0,-54882126705,4646052311,3641635145,0,41232529440,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-407048573366,0,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-78622337919,0,-63165466677,10078896531,3641635145,0,13720531676,0,0,[(9,95677292)],[]⟩)
 else (if j < 117 then ⟨-27876313864,-1476601992722,-47598856415,4646052311,3641635145,0,25123019486,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-924647993918,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-71339067629,-435608791644,-53121083063,10078896531,3641635145,0,14051833230,0,11760455723,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-770067010755,-40315586125,336311838,3641635145,0,18153257873,0,2017871030,[],[]⟩
 else ⟨0,-517599420552,0,0,3641635145,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-406837924620,-38474843909,9618710977,4101820699,0,13720531676,0,11760455723,[],[]⟩
 else (if j < 169 then ⟨-85905608209,0,-98760081584,10078896531,3641635145,0,55255124903,0,0,[],[]⟩
 else ⟨-233570946709,0,0,0,3641635145,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-85905608209,0,-90606530030,10078896531,3641635145,0,18238033905,0,0,[(9,287031877)],[]⟩
 else ⟨-35159584154,-1477465830134,-75039919768,4646052311,3641635145,0,13720531676,0,0,[],[]⟩)
 else (if j < 174 then ⟨-7283270290,-796697146732,0,0,3641635145,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-78622337919,-470028669796,-80562146416,10078896531,3641635145,0,15627047874,0,11760455723,[(9,191354585)],[]⟩
 else ⟨-27876313864,-783457145258,-67756649478,4646052311,3641635145,0,25619997127,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-460907267249,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-67657583197,-427325451672,-65915907262,9618710977,4101820699,0,13720531676,0,11760455723,[(7,648940009)],[]⟩)
 else (if j < 181 then ⟨0,-511306532400,-60473379187,336311838,3641635145,0,17959530591,0,2017871030,[],[]⟩
 else (if j < 182 then ⟨0,-344121793895,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨0,-406917623194,-60473379187,10078896531,3641635145,0,13720531676,0,11760455723,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-93188878499,0,-126201144937,10078896531,3641635145,0,60749578833,0,0,[],[]⟩
 else ⟨-146832133380,0,0,0,3641635145,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-93188878499,0,-118047593383,10078896531,3641635145,0,24142785342,0,0,[(9,478386461)],[]⟩
 else (if j < 229 then ⟨-42442854444,-379295195839,-102480983120,4646052311,3641635145,0,43332722196,0,0,[],[]⟩
 else ⟨-14566540580,-654179758966,0,0,3641635145,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-79769800822,-709488104004,-100333450535,9311920608,3641635145,0,13720531676,0,0,[(9,723587357)],[]⟩
 else ⟨-35159584154,-727903494997,-95197712830,4646052311,3641635145,0,25414623111,0,0,[],[]⟩)
 else (if j < 234 then ⟨-7283270290,-396931843656,0,0,3641635145,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-78622337919,-470160416141,-97958826154,10078896531,3641635145,0,13720531676,118266381429,11760455723,[],[]⟩
 else ⟨-27876313864,-552039888594,-87914442540,4646052311,3641635145,0,26227667021,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-306327025026,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-71339067629,-435608791644,-87914442540,10078896531,3641635145,0,14159410897,0,11760455723,[(6,287031877)],[]⟩)
 else (if j < 241 then ⟨0,-382024577495,-80631172250,336311838,3641635145,0,17726489600,0,2017871030,[],[]⟩
 else (if j < 242 then ⟨0,-257382980566,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨0,-405732113645,-80275519385,10019621054,3641635145,0,13720531676,0,11701180245,[(6,682735462)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-117127222275,0,-153642208290,10078896531,3641635145,0,65608646387,0,0,[],[]⟩
 else ⟨-94788845383,0,0,0,3641635145,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-108003209768,-1515824426760,-145438566892,10078896531,3641635145,0,13720531676,0,0,[],[]⟩
 else (if j < 288 then ⟨-33903028816,-448882958838,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-40690505769,-590555329660,-122638776183,2805310095,3641635145,0,19639091433,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-43499395973,-282273866685,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-86073700324,-605337245782,-127190541879,9618710977,3641635145,0,39510323368,0,0,[],[]⟩)
 else (if j < 294 then ⟨-21057575903,-254493872222,0,0,3641635145,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-89755184756,-470292162487,-115355505893,10078896531,3641635145,0,16205651595,0,11760455723,[],[]⟩
 else ⟨-55120358061,-476262875046,-108072235603,6890044758,3641635145,0,33719800477,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-9292104621,-226713877760,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨-73268203386,-420892051037,-102550008955,9158525423,4562006253,0,13720531676,3681484432,11760455723,[],[]⟩)
 else (if j < 301 then ⟨0,-418691537073,-100788965312,7120137535,3641635145,0,37710995287,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-205339692569,0,0,3641635145,0,0,0,0,[],[]⟩
 else ⟨0,-387589829926,-92505625340,8698339869,5022191807,0,13720531676,6442597756,11760455723,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨59159087707,0,-197549829916,13720531676,0,3641635145,79200605754,0,0,[],[]⟩
 else ⟨53816258287,0,0,1960075954,0,3641635145,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨66442357998,-408593110999,-190266559626,13720531676,0,3641635145,67953163770,0,0,[],[]⟩
 else (if j < 344 then ⟨160526003778,-570977255359,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨73725628288,-391515329257,-182983289336,13720531676,0,3641635145,57122565210,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨167809274068,-265414559465,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨81008898578,-374437547515,-175700019046,13720531676,0,3641635145,47108175938,0,0,[],[]⟩)
 else (if j < 352 then ⟨175092544359,-152314960173,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else (if j < 353 then ⟨88292168868,-357359765773,-168416748755,13720531676,0,3641635145,35758653662,0,0,[(2,4204743431),(10,992742236)],[]⟩
 else ⟨182375814649,-92123525382,0,1960075954,0,3641635145,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨139671559957,-214813246829,-117037357667,8208516577,346425360,3641635145,27392300644,0,0,[(3,2797370243),(10,2470958860)],[]⟩
 else ⟨189659084939,-53095356391,0,1960075954,0,3641635145,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-189354292847,-106380217794,7646204979,0,3641635145,14790020931,0,0,[(4,7298074655)],[]⟩
 else (if j < 392 then ⟨0,-24648820301,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨51875817417,0,-224872342314,13720531676,0,3641635145,107718901363,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨54928644717,0,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else (if j < 397 then ⟨59159087707,-418387622451,-217589072024,13720531676,0,3641635145,90690785814,0,0,[(10,1424049645)],[]⟩
 else ⟨153242733488,-626200674098,0,1960075954,0,3641635145,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨66442357998,-401309840709,-210305801734,13720531676,0,3641635145,74287935402,0,0,[],[]⟩
 else (if j < 404 then ⟨160526003778,-300309539125,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨73725628288,-384232058967,-203022531443,13720531676,0,3641635145,59109398921,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨167809274068,-186823647274,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨81008898578,-382704267279,-195739261153,13720531676,0,3641635145,40668630065,0,0,[],[]⟩)
 else (if j < 412 then ⟨175092544359,-121646675852,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else (if j < 413 then ⟨124788218893,-263957808713,-151959940838,9158525423,4562006253,3641635145,38479419993,0,0,[(1,11382916149)],[]⟩
 else ⟨182375814649,-79627184884,0,1960075954,0,3641635145,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨139197356137,-231425684555,-137550803594,8267792054,4131458438,3641635145,27483255358,0,0,[],[]⟩
 else ⟨189659084939,-49186434141,0,1960075954,0,3641635145,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-222052627997,-130267533304,8267792054,4591643992,3641635145,16170894594,0,0,[(10,1817950588)],[]⟩
 else (if j < 452 then ⟨0,-25362106385,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨51875817417,-433834332803,-244911584422,13720531676,0,2744168703,122667845395,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨145959463198,-569931176480,0,1960075954,0,2744168703,0,0,0,[],[]⟩
 else ⟨59159087707,-414872484761,-237628314131,13720531676,0,2916738285,97212407574,0,0,[],[]⟩)
 else (if j < 460 then ⟨153242733488,-287327024355,0,1960075954,0,2916738285,0,0,0,[],[]⟩
 else (if j < 461 then ⟨65141386767,-373301841120,-222808778642,12778498526,0,3641635145,71911551903,0,0,[],[]⟩
 else ⟨151688767348,-195358239663,0,1960075954,0,3641635145,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨67649505182,-376948788677,-223061773551,13720531676,0,3641635145,54131495210,0,0,[],[]⟩
 else ⟨161733150962,-141452068072,0,1960075954,0,3641635145,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨113952836911,-269223636647,-179519555146,9188163162,4532368514,3641635145,59371249224,0,0,[],[]⟩
 else (if j < 472 then ⟨170573524459,-100534293320,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨142411333443,-219698195376,-164991866947,6886399047,5973036999,3641635145,43662505098,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨177856794749,-69789951252,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else ⟨149694603733,-157041836045,-157708596656,3277671229,9581764816,3641635145,31107381162,0,0,[],[]⟩)
 else (if j < 480 then ⟨185140065040,-45748772548,0,1960075954,0,3641635145,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-157948438711,-150425326366,4209154983,8650281063,3641635145,27166474915,0,0,[(9,3916450891)],[]⟩
 else ⟨0,-16633116520,0,1188079751,771996202,3641635145,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-120128819232,-217836489013,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨161640070828,-207751414354,0,0,0,1656876219,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-101341064352,-210553218723,0,0,0,13720531676,0,0,[],[]⟩
 else (if j < 520 then ⟨168923341118,-133398641124,0,0,0,1829445802,0,0,0,[],[]⟩
 else ⟨0,-84633039799,-203269948433,0,0,0,13720531676,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨140008010199,-95226480074,0,0,0,3641635145,0,0,0,[],[]⟩
 else ⟨0,-67925015246,-195986678143,0,0,0,13720531676,0,0,[],[]⟩)
 else (if j < 528 then ⟨148211651598,-72991452376,0,0,0,3641635145,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-57991028748,-188703407852,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨156415292996,-52238626544,0,0,0,3641635145,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-50412016701,-181420137562,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨164618934394,-35071281979,0,0,0,3641635145,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-43128746411,-174136867272,0,0,0,13720531676,0,0,[],[]⟩
 else (if j < 540 then ⟨123628992149,-13995665250,0,0,0,3641635145,0,0,0,[],[]⟩
 else ⟨0,-35845476120,-166853596982,0,0,0,13720531676,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-6712394960,0,0,0,3641635145,0,0,0,[],[]⟩
 else ⟨112547191247,-234092867824,0,6136609948,314235820,569583735,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-94057794062,-230711011786,0,0,0,13720531676,0,0,[],[]⟩
 else (if j < 580 then ⟨166417795855,-78471846350,0,313193158,2272128349,742153318,0,0,0,[],[]⟩
 else ⟨0,-77349769509,-223427741495,0,0,0,13720531676,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨162999997482,-60294353429,0,239719740,1652357279,1620276402,0,0,0,[],[]⟩
 else ⟨0,-61911180656,-216144471205,0,0,0,13720531676,0,0,[],[]⟩)
 else (if j < 588 then ⟨132653273417,-59933441617,0,690380025,792473372,3411644062,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-54332168608,-208861200915,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨137177871041,-34302784771,0,0,0,3641635145,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-47048898318,-201577930625,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨145381512439,-25199087447,0,0,363163201,3641635145,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-39765628028,-194294660335,0,0,0,13720531676,0,0,[],[]⟩
 else (if j < 600 then ⟨152664782730,-17915817157,0,0,1120038807,3641635145,0,0,0,[],[]⟩
 else ⟨0,-32482357738,-187011390044,0,0,0,13720531676,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-10632546867,0,0,1708719834,3641635145,0,0,0,[],[]⟩
 else ⟨203745732228,-93673956332,0,0,0,0,0,0,0,[],[⟨1,2,122,6724102960⟩]⟩)
 else (if j < 641 then ⟨0,-70066499219,-243585534558,0,0,0,13720531676,0,0,[],[]⟩
 else (if j < 644 then ⟨207703632129,-75728588991,0,0,0,227793497,0,0,0,[],[⟨1,2,122,5974495975⟩,⟨2,1,286,685284713⟩]⟩
 else ⟨0,-58252320516,-236302264268,0,0,0,13720531676,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨191862874171,-44655959854,0,0,0,0,0,0,0,[],[⟨2,1,286,2790997491⟩]⟩
 else ⟨0,-50969050226,-229018993977,0,0,0,13720531676,0,0,[],[]⟩)
 else (if j < 652 then ⟨120850988842,-33491969890,0,0,0,3641635145,0,0,0,[],[⟨2,1,286,970179918⟩]⟩
 else (if j < 653 then ⟨0,-43685779935,-221735723687,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨136672985629,-44042808576,0,0,0,3641635145,0,0,0,[],[⟨2,1,286,1187166020⟩,⟨1,1,136,2629256064⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-36402509645,-214452453397,0,0,0,13720531676,0,0,[],[]⟩
 else ⟨139963083384,-37168951617,0,0,0,3641635145,0,0,0,[],[⟨2,1,286,2485364572⟩]⟩)
 else (if j < 661 then ⟨0,-29119239355,-207169183107,0,0,0,13720531676,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-28040164126,0,0,0,3641635145,0,0,0,[],[⟨2,1,286,2356188566⟩]⟩
 else ⟨182381456317,-92736499650,0,65873173,0,0,0,0,0,[],[⟨1,2,156,9128728985⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨190839393286,-74522368810,0,65873173,0,0,0,0,0,[],[⟨1,2,156,8835062315⟩]⟩
 else ⟨189742804559,-65345792569,0,0,0,0,0,0,0,[],[⟨1,1,162,9563722817⟩]⟩)
 else (if j < 717 then ⟨167873367076,-46042444404,0,0,0,1342442813,0,0,0,[],[⟨1,2,156,956996985⟩,⟨1,1,162,6497803087⟩]⟩
 else (if j < 721 then ⟨78927949562,-36913656913,0,0,0,3641635145,0,0,0,[],[⟨1,1,162,4897255726⟩]⟩
 else ⟨0,-44903250297,0,0,6065435453,3641635145,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨130660520096,-159657095096,0,624828668,0,0,0,0,0,[],[⟨1,2,186,14466120705⟩]⟩
 else (if j < 769 then ⟨142310328744,-137449679020,0,0,0,0,0,0,0,[],[⟨1,2,186,14777567640⟩]⟩
 else ⟨149127489058,-123119588792,0,229909010,0,0,0,0,0,[],[⟨1,2,186,14320895596⟩]⟩))
 else (if j < 777 then ⟨162051137634,-87387117927,0,0,0,0,0,0,0,[],[⟨1,2,186,12190433485⟩]⟩
 else (if j < 781 then ⟨172917935980,-60534782425,0,0,0,0,0,0,0,[],[⟨1,2,186,10398669457⟩]⟩
 else ⟨0,-46373672322,0,25275839,0,1782844685,0,0,0,[],[⟨1,2,186,7698079336⟩]⟩))))))))

def p33_clean54 : Book := ⟨33,true,false,278250825097,-1521561599096,536747719258,-14596149310,4371428571,30991743969085,3641635145,1960075954,⟨136,21,5,1,0,2,1,6⟩,p33_clean54Rates⟩
def p33_clean54Root : AcrossRates := ⟨0,4792390351,95984306606,-38475622399,-152894383293,258326971004,6,80⟩

theorem p33_clean54_upper : weightedUpper p33_clean54 = -64126621937 := by decide +kernel

theorem p33_clean54_private : PrivOK p33_clean54 := by
  have a : groups.all (fun p => (p33_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean54Test0 : p33_clean54Keys0.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean54Test2 : p33_clean54Keys2.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean54Test4 : p33_clean54Keys4.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean54Test6 : p33_clean54Keys6.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean54Test8 : p33_clean54Keys8.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean54Test10 : p33_clean54Keys10.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean54Test12 : p33_clean54Keys12.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean54Test14 : p33_clean54Keys14.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean54Test16 : p33_clean54Keys16.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean54Test18 : p33_clean54Keys18.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean54Test20 : p33_clean54Keys20.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean54Test22 : p33_clean54Keys22.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean54Test24 : p33_clean54Keys24.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean54Test26 : p33_clean54Keys26.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean54Test28 : p33_clean54Keys28.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean54Test30 : p33_clean54Keys30.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean54Test32 : p33_clean54Keys32.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean54Test34 : p33_clean54Keys34.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean54Test36 : p33_clean54Keys36.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean54Test38 : p33_clean54Keys38.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean54Test40 : p33_clean54Keys40.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean54Test42 : p33_clean54Keys42.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean54Test44 : p33_clean54Keys44.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean54Test46 : p33_clean54Keys46.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean54Test48 : p33_clean54Keys48.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean54Test50 : p33_clean54Keys50.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean54Test52 : p33_clean54Keys52.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean54Test54 : p33_clean54Keys54.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean54Test56 : p33_clean54Keys56.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean54Test58 : p33_clean54Keys58.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean54Test60 : p33_clean54Keys60.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean54Test62 : p33_clean54Keys62.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean54Test64 : p33_clean54Keys64.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean54Test66 : p33_clean54Keys66.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean54Test68 : p33_clean54Keys68.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean54Test70 : p33_clean54Keys70.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean54Test72 : p33_clean54Keys72.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean54Test74 : p33_clean54Keys74.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean54Test76 : p33_clean54Keys76.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean54Test78 : p33_clean54Keys78.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean54Test80 : p33_clean54Keys80.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean54Test82 : p33_clean54Keys82.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean54Test84 : p33_clean54Keys84.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean54Test86 : p33_clean54Keys86.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean54Test88 : p33_clean54Keys88.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean54Test90 : p33_clean54Keys90.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean54Test92 : p33_clean54Keys92.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean54Test94 : p33_clean54Keys94.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean54Test96 : p33_clean54Keys96.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean54Test98 : p33_clean54Keys98.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean54Test100 : p33_clean54Keys100.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean54Test102 : p33_clean54Keys102.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean54Test104 : p33_clean54Keys104.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean54Test106 : p33_clean54Keys106.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean54Test108 : p33_clean54Keys108.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean54Test110 : p33_clean54Keys110.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean54Test112 : p33_clean54Keys112.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean54Test114 : p33_clean54Keys114.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean54Test116 : p33_clean54Keys116.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean54Test118 : p33_clean54Keys118.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean54Test120 : p33_clean54Keys120.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean54Test122 : p33_clean54Keys122.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean54Test124 : p33_clean54Keys124.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean54Test126 : p33_clean54Keys126.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean54Test128 : p33_clean54Keys128.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean54Test130 : p33_clean54Keys130.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean54Test132 : p33_clean54Keys132.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean54Test134 : p33_clean54Keys134.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean54Test136 : p33_clean54Keys136.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean54Test138 : p33_clean54Keys138.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean54Test140 : p33_clean54Keys140.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean54Test142 : p33_clean54Keys142.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean54Test144 : p33_clean54Keys144.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean54Test146 : p33_clean54Keys146.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean54Test148 : p33_clean54Keys148.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean54Test150 : p33_clean54Keys150.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean54Test152 : p33_clean54Keys152.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean54Test154 : p33_clean54Keys154.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean54Test156 : p33_clean54Keys156.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean54Test158 : p33_clean54Keys158.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel
private def p33_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean54Test160 : p33_clean54Keys160.all (cleanTest p33_clean54 p33_clean54Root) = true := by decide +kernel

theorem p33_clean54_checked : CleanChecked p33_clean54 p33_clean54Root := by
  apply clean_of_test
  rw [show groups = p33_clean54Keys0 ++ p33_clean54Keys2 ++ p33_clean54Keys4 ++ p33_clean54Keys6 ++ p33_clean54Keys8 ++ p33_clean54Keys10 ++ p33_clean54Keys12 ++ p33_clean54Keys14 ++ p33_clean54Keys16 ++ p33_clean54Keys18 ++ p33_clean54Keys20 ++ p33_clean54Keys22 ++ p33_clean54Keys24 ++ p33_clean54Keys26 ++ p33_clean54Keys28 ++ p33_clean54Keys30 ++ p33_clean54Keys32 ++ p33_clean54Keys34 ++ p33_clean54Keys36 ++ p33_clean54Keys38 ++ p33_clean54Keys40 ++ p33_clean54Keys42 ++ p33_clean54Keys44 ++ p33_clean54Keys46 ++ p33_clean54Keys48 ++ p33_clean54Keys50 ++ p33_clean54Keys52 ++ p33_clean54Keys54 ++ p33_clean54Keys56 ++ p33_clean54Keys58 ++ p33_clean54Keys60 ++ p33_clean54Keys62 ++ p33_clean54Keys64 ++ p33_clean54Keys66 ++ p33_clean54Keys68 ++ p33_clean54Keys70 ++ p33_clean54Keys72 ++ p33_clean54Keys74 ++ p33_clean54Keys76 ++ p33_clean54Keys78 ++ p33_clean54Keys80 ++ p33_clean54Keys82 ++ p33_clean54Keys84 ++ p33_clean54Keys86 ++ p33_clean54Keys88 ++ p33_clean54Keys90 ++ p33_clean54Keys92 ++ p33_clean54Keys94 ++ p33_clean54Keys96 ++ p33_clean54Keys98 ++ p33_clean54Keys100 ++ p33_clean54Keys102 ++ p33_clean54Keys104 ++ p33_clean54Keys106 ++ p33_clean54Keys108 ++ p33_clean54Keys110 ++ p33_clean54Keys112 ++ p33_clean54Keys114 ++ p33_clean54Keys116 ++ p33_clean54Keys118 ++ p33_clean54Keys120 ++ p33_clean54Keys122 ++ p33_clean54Keys124 ++ p33_clean54Keys126 ++ p33_clean54Keys128 ++ p33_clean54Keys130 ++ p33_clean54Keys132 ++ p33_clean54Keys134 ++ p33_clean54Keys136 ++ p33_clean54Keys138 ++ p33_clean54Keys140 ++ p33_clean54Keys142 ++ p33_clean54Keys144 ++ p33_clean54Keys146 ++ p33_clean54Keys148 ++ p33_clean54Keys150 ++ p33_clean54Keys152 ++ p33_clean54Keys154 ++ p33_clean54Keys156 ++ p33_clean54Keys158 ++ p33_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean54Test0, p33_clean54Test2, p33_clean54Test4, p33_clean54Test6, p33_clean54Test8, p33_clean54Test10, p33_clean54Test12, p33_clean54Test14, p33_clean54Test16, p33_clean54Test18, p33_clean54Test20, p33_clean54Test22, p33_clean54Test24, p33_clean54Test26, p33_clean54Test28, p33_clean54Test30, p33_clean54Test32, p33_clean54Test34, p33_clean54Test36, p33_clean54Test38, p33_clean54Test40, p33_clean54Test42, p33_clean54Test44, p33_clean54Test46, p33_clean54Test48, p33_clean54Test50, p33_clean54Test52, p33_clean54Test54, p33_clean54Test56, p33_clean54Test58, p33_clean54Test60, p33_clean54Test62, p33_clean54Test64, p33_clean54Test66, p33_clean54Test68, p33_clean54Test70, p33_clean54Test72, p33_clean54Test74, p33_clean54Test76, p33_clean54Test78, p33_clean54Test80, p33_clean54Test82, p33_clean54Test84, p33_clean54Test86, p33_clean54Test88, p33_clean54Test90, p33_clean54Test92, p33_clean54Test94, p33_clean54Test96, p33_clean54Test98, p33_clean54Test100, p33_clean54Test102, p33_clean54Test104, p33_clean54Test106, p33_clean54Test108, p33_clean54Test110, p33_clean54Test112, p33_clean54Test114, p33_clean54Test116, p33_clean54Test118, p33_clean54Test120, p33_clean54Test122, p33_clean54Test124, p33_clean54Test126, p33_clean54Test128, p33_clean54Test130, p33_clean54Test132, p33_clean54Test134, p33_clean54Test136, p33_clean54Test138, p33_clean54Test140, p33_clean54Test142, p33_clean54Test144, p33_clean54Test146, p33_clean54Test148, p33_clean54Test150, p33_clean54Test152, p33_clean54Test154, p33_clean54Test156, p33_clean54Test158, p33_clean54Test160]

end Erdos151.Order67.Master
