import order67_lean.master.SevenFront36

/-! Integer prices for H = 36 at 42 ≤ E ≤ 46. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_e42Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-1078325151448,107832515145,153306260385,0,292765053879,0,0,[(5,89462124611)],[]⟩
 else ⟨0,0,0,0,1038997532767,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,139390089617,153329161677,0,292765053879,1014715410845,250895672169,[(10,89462124611)],[]⟩
 else (if j < 57 then ⟨0,0,-585530107758,0,153306260385,0,382227178490,0,0,[],[]⟩
 else ⟨-150228125137,0,0,18778515642,344904261900,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-1115670347948,0,-585530107758,139458793493,153306260385,0,292765053879,1105322600060,250941474753,[(9,89462124611)],[]⟩
 else ⟨0,-18481316840549,-131216055375,13121605538,153306260385,0,382227178490,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-19023260419309,0,615854739,395954195490,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-20755386223756,-278917586987,139458793493,153306260385,0,292765053879,677148711798,250941474753,[(9,89462124611)],[]⟩
 else ⟨-585530107758,0,-1171060215515,0,153306260385,0,382227178490,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-1406023802304,0,0,102561711818,407848332754,0,0,0,0,[],[]⟩
 else ⟨-1700467614359,0,-1170877005179,139367188325,153306260385,0,292765053879,1014623805677,0,[(6,89462124611)],[]⟩)
 else (if j < 117 then ⟨0,-19183566511408,-585530107758,0,153306260385,0,382227178490,0,0,[],[]⟩
 else (if j < 118 then ⟨-112671093853,-20372043428730,0,14083886732,331869459894,0,0,0,0,[],[]⟩
 else ⟨-1115670347948,-21766867736766,-864447694745,139458793493,153306260385,0,292765053879,766610836409,250941474753,[(8,89462124611)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-18555964006004,-316760265962,31676026596,153306260385,0,336968585979,0,0,[(11,45258592511)],[]⟩
 else ⟨0,-19952001635480,0,130843030153,153922115125,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-20446300363441,-557560358469,139321385741,153306260385,0,292765053879,336925462869,250804067001,[(8,89462124611)],[]⟩
 else (if j < 169 then ⟨-1854796087451,0,-2611260163193,85466983992,153306260385,0,382227178490,0,0,[],[]⟩
 else ⟨-3833444951403,0,0,0,748771596280,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-1514382524510,0,-1756315507768,42915288624,153306260385,0,292765053879,0,0,[(7,22237313478),(8,67224811133)],[]⟩
 else ⟨-614694461231,-20279058486966,-1207515657357,3645544184,153306260385,0,382227178490,0,21873265105,[],[]⟩)
 else (if j < 174 then ⟨-614694461231,-20279058486966,0,3645544184,153306260385,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1256006474847,-22042666524410,-1449657184413,83809545886,153306260385,0,292765053879,77304112606,0,[(7,89462124611)],[]⟩
 else ⟨-119221422797,-19365591480532,-734556886254,14902677850,153306260385,0,382227178490,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-18633692324562,0,0,153306260385,0,0,0,0,[],[]⟩
 else ⟨-932013192198,-21215896269516,-1142998861058,116501649025,153306260385,0,292765053879,107002878621,227984330285,[(7,89462124611)],[]⟩)
 else (if j < 181 then ⟨0,-18179044521778,0,0,153306260385,0,545624203682,0,0,[(7,72901004221)],[]⟩
 else (if j < 182 then ⟨0,-19952001635480,0,130843030153,153922115125,0,0,0,0,[],[]⟩
 else ⟨0,-20142161182214,-836752760961,139458793493,153306260385,0,292765053879,0,250941474753,[(7,89462124611)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-2031868540113,0,-2686218202081,34409777105,153306260385,0,378612238729,0,0,[(7,3614939761)],[]⟩
 else ⟨-3900930168518,0,0,0,650155028086,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-2031868540113,0,-2341754010357,34409777105,153306260385,0,292765053879,2539301734144,0,[(10,317282272443)],[]⟩
 else (if j < 229 then ⟨-1795185376053,-22958643499963,-2536746773945,78015645067,153306260385,0,382227178490,0,0,[],[]⟩
 else ⟨-1342060016314,-21712548760680,0,21374975100,153306260385,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-2285081670434,-24305858309509,-2035095687003,139252681865,153306260385,0,545794913252,406288998420,0,[],[]⟩
 else ⟨-1507893055341,-22735354620771,-2324013899995,115295368448,153306260385,0,382227178490,0,0,[],[]⟩)
 else (if j < 234 then ⟨-1572484451481,-22794315008246,0,0,477738572052,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-1362413662603,-22335286290740,-1728437363648,97110444356,153306260385,0,292765053879,0,0,[(6,52001996128),(8,37460128483)],[]⟩
 else ⟨-238442845594,-19547616449655,-883583664750,29805355699,153306260385,0,315391120489,0,0,[(5,66836058001)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-31903206115874,0,0,153306260385,0,0,0,0,[],[]⟩
 else ⟨-1115670347948,-21766867736766,-1422282868718,139458793493,153306260385,0,292765053879,1635476258728,250941474753,[(6,347131146964)],[]⟩)
 else (if j < 241 then ⟨0,-19712308773531,-1180738701011,118073870101,153306260385,0,477402350553,0,0,[(8,12900286576)],[]⟩
 else (if j < 242 then ⟨0,-24640710847291,0,0,153306260385,0,0,0,0,[],[]⟩
 else ⟨0,-20134510931281,-1115120716938,139183977989,153306260385,0,292765053879,0,250666659248,[(6,122823936262)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-3197785289722,0,-4441044603974,106958107336,153306260385,0,382227178490,0,0,[],[]⟩
 else ⟨-3197785289722,0,0,106958107336,153306260385,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-2348973686982,-24045618098312,-3180242113445,74047920464,169658978643,0,382227178490,0,0,[],[]⟩
 else (if j < 288 then ⟨-2348973686982,-24045618098312,0,74047920464,169658978643,0,0,0,0,[],[]⟩
 else ⟨-1845805844416,-23208080967723,-2600022359399,84343203613,167085157856,0,382227178490,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1412947586870,-21907489579708,0,30235921419,153306260385,0,0,0,0,[],[]⟩
 else ⟨-689808523799,-20993461524096,-1301408235567,13034802005,216786181019,0,306594136387,0,78208812031,[(5,75633042103)],[]⟩)
 else (if j < 294 then ⟨-689808523799,-28637533766674,0,13034802005,153306260385,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1698818721330,-23260400202238,-2007217542882,139161076696,153306260385,0,369242193430,0,250643757956,[(10,12984985060)],[]⟩
 else ⟨0,-19749362672510,-585530107758,0,292765053879,0,292765053879,0,0,[(2,48577732809),(5,40884391802)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-22676360847291,0,0,153306260385,0,0,0,0,[],[]⟩
 else ⟨-1115670347948,-21766867736766,-1701200455705,139458793493,153306260385,0,292765053879,332621635164,250941474753,[(10,89462124611)],[]⟩)
 else (if j < 301 then ⟨0,-18185430191635,0,0,292765053879,0,292765053879,0,0,[(5,89462124611)],[]⟩
 else (if j < 302 then ⟨0,-18823733686141,0,0,153306260385,0,0,0,0,[],[]⟩
 else ⟨0,-20137853300544,-1394587934935,139458793493,153306260385,0,292765053879,52465193341,250941474753,[(10,89462124611)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨8595063180094,0,-4594722440857,180529138677,135269317376,11155210209,382227178490,0,0,[],[]⟩
 else ⟨12470290853677,0,0,41823579126,0,153306260385,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨6119426097839,-18433515155381,-4992630317078,278872937075,103354241415,153306260385,382227178490,0,0,[],[]⟩
 else (if j < 344 then ⟨15674119194615,-5217213967844,0,0,511146986410,10574410374,0,0,0,[],[]⟩
 else ⟨6677467144308,-17394173725983,-4441461535931,282309069736,99918108754,153306260385,513497758983,0,0,[(5,22951513383)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨15602961478638,-4107359796988,0,1443725593,460719781071,50895536561,0,0,0,[],[]⟩
 else ⟨8905330559537,-12597731966876,-1803014793834,77017406302,305209772188,153306260385,512079692501,0,0,[],[]⟩)
 else (if j < 352 then ⟨14057525494383,-18879658689520,0,62993039446,0,153306260385,0,0,0,[],[]⟩
 else (if j < 353 then ⟨9173539046443,-12225100057254,-1614136712141,116682608909,265544569581,153306260385,445353772135,0,0,[],[]⟩
 else ⟨15708957823814,-10744131895070,0,41823579126,0,97272101691,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨10008702038506,-10673073100377,-716565499002,85478498370,265544569581,153306260385,411649435656,0,0,[(4,208784424815)],[]⟩
 else ⟨16015570344585,-6264654136800,0,41823579126,0,97272101691,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-8544453799505,-49750611804,25444770632,265544569581,153306260385,292765053879,0,0,[(4,311838184043)],[]⟩
 else (if j < 392 then ⟨0,-4334170737377,0,41823579126,0,153306260385,0,0,0,[],[]⟩
 else ⟨8655808756022,0,-4595512148178,122055098633,119278867890,0,924787231332,0,0,[(4,2979217160)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨14264419816559,0,0,50978716066,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨8090151148542,-17781976296066,-5294039714030,221959293708,160267884782,21997134665,842139277735,0,0,[],[]⟩
 else ⟨15056328207539,-7105289822493,0,25181430663,517394927902,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨9207479886083,-15472448874157,-3751377666425,154747672010,227479506480,22365531153,556898096811,0,0,[],[]⟩
 else (if j < 404 then ⟨15321542949346,-6308919356350,0,65220851407,435933061171,0,0,0,0,[],[]⟩
 else ⟨8803175499014,-12408281334777,-1784326092548,16595525398,365631653092,153306260385,495185121351,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨13641351069192,-17861298144625,0,41823579126,0,153306260385,0,0,0,[],[]⟩
 else ⟨9112458414843,-11928645699320,-1544104974701,51126424389,331100754101,153306260385,462300389564,0,0,[],[]⟩)
 else (if j < 412 then ⟨14031282283308,-11748114060048,0,66273440831,0,153306260385,0,0,0,[],[]⟩
 else (if j < 413 then ⟨9450085521332,-11434531205428,-1281910413822,82114299548,300112878942,153306260385,425679327722,0,0,[(3,206410123648)],[]⟩
 else ⟨15237408507332,-6906421537826,0,41823579126,0,115826522750,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨10573308602672,-9464983663064,-572028162864,14902677850,350551151894,153306260385,292765053879,0,0,[(3,194828610008)],[]⟩
 else ⟨14644507324849,-4597112101097,0,41823579126,0,153306260385,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-8637679009430,-265415642093,14902677850,367324500640,153306260385,292765053879,0,0,[(2,174348778783)],[]⟩
 else (if j < 452 then ⟨0,-2495912903325,0,41823579126,0,153306260385,0,0,0,[],[]⟩
 else ⟨7656586656175,-19562819216415,-6496462553366,246957861114,120366639526,0,896024064508,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨14263188107081,-7342281584645,0,51132679751,0,0,0,0,0,[],[]⟩
 else ⟨8979798276770,-16281129973724,-4605294148016,154747672010,227479506480,0,501379120836,0,0,[],[]⟩)
 else (if j < 460 then ⟨14285298949147,-7852712146574,0,121560087962,51521601471,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨10283269396091,-12524490151383,-2237091997124,0,382227178490,32502522782,345357669834,0,0,[(2,36869508656)],[]⟩
 else ⟨15508721127600,-13457128524167,0,41823579126,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8816718279399,-12174761485792,-1770783312163,14902677850,367324500640,153306260385,292765053879,0,0,[(2,213191436464)],[]⟩
 else ⟨13641351069192,-10682565083222,0,41823579126,0,153306260385,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨9402248387157,-11114900727000,-1464170791392,14902677850,367324500640,153306260385,292765053879,0,0,[(2,220153060861)],[]⟩
 else (if j < 472 then ⟨14717525101117,-7099229786368,0,41823579126,0,122641015125,0,0,0,[],[]⟩
 else ⟨9987778494915,-10186955980887,-1157558270622,14902677850,367324500640,153306260385,312481576478,0,0,[(2,202116117852)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨14311651593004,-4749101554202,0,41823579126,0,153306260385,0,0,0,[],[]⟩
 else ⟨10539761905179,-9050373744879,-850808342098,0,382227178490,153306260385,380531311887,0,0,[(2,213815826665)],[]⟩)
 else (if j < 480 then ⟨14618264113774,-2128364918923,0,0,41823579126,153306260385,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-8033012931668,-544150018744,0,367324500640,153306260385,530708047450,0,0,[(2,255366693762)],[]⟩
 else ⟨0,-692601209591,0,0,41823579126,153306260385,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-13416900894963,-3699405825199,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨14261956397602,-7367780337424,0,51286643436,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-12259665200248,-3168316686036,0,0,0,382227178490,0,0,[],[]⟩
 else (if j < 520 then ⟨15053864788582,-11242418222229,0,25489358033,0,0,0,0,0,[],[]⟩
 else ⟨0,-11388644586130,-2637227546873,0,0,0,382227178490,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨15843309760605,-7411643128809,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10588120926195,-2106138407711,0,0,0,382227178490,0,0,[],[]⟩)
 else (if j < 528 then ⟨14583452425814,-6116039730534,0,0,0,115336715159,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-9825475160932,-1742905168043,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨13978795861158,-4162785409808,0,0,0,153306260385,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-9062829395669,-1436246844688,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨14285408381929,-2466338097253,0,0,0,153306260385,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-8197292870632,-1129588521333,0,0,0,382227178490,0,0,[],[]⟩
 else (if j < 540 then ⟨11849858541041,-774579187437,0,0,0,153306260385,0,0,0,[],[]⟩
 else ⟨0,-7331756345595,-822930197978,0,0,0,382227178490,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,153306260385,0,0,0,[],[]⟩
 else ⟨4144135605252,-37743046338819,0,1316014242480,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-12304060365022,-3339273682777,0,0,0,382227178490,0,0,[],[]⟩
 else (if j < 580 then ⟨15052633079103,-5639500086252,0,25643321718,0,0,0,0,0,[],[]⟩
 else ⟨0,-11282194503047,-2808184543614,0,0,0,382227178490,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨15843309760605,-4002194503047,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10389703170997,-2328343670632,0,0,0,382227178490,0,0,[],[]⟩)
 else (if j < 588 then ⟨15489686979991,-3172075604780,0,0,0,58697055523,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-9627057405734,-2021685347277,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨13952552650083,-2437483260803,0,0,0,153306260385,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8864411640471,-1715027023922,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨14259165170854,-1549158374875,0,0,166686648240,153306260385,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7998875115434,-1408368700567,0,0,0,382227178490,0,0,[],[]⟩
 else (if j < 600 then ⟨14565777691624,-909172557625,0,0,301280018427,153306260385,0,0,0,[],[]⟩
 else ⟨0,-7133338590397,-1101710377212,0,0,0,382227178490,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,233983333333,153306260385,0,0,0,[],[]⟩
 else ⟨16870509025350,-4837889416577,0,0,0,0,0,0,0,[],[⟨1,2,122,303184609287⟩]⟩)
 else (if j < 641 then ⟨0,-11326589667820,-2979141540355,0,0,0,382227178490,0,0,[],[]⟩
 else (if j < 644 then ⟨17524659202855,-3690778194789,0,0,0,0,0,0,0,[],[⟨1,2,122,280224907042⟩]⟩
 else ⟨0,-10304723805846,-2607123849867,0,0,0,382227178490,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨17945010711138,-2544578568233,0,0,0,1076970418,0,0,0,[],[⟨1,2,122,255567061576⟩]⟩
 else ⟨0,-9428639650535,-2300465526512,0,0,0,382227178490,0,0,[],[]⟩)
 else (if j < 652 then ⟨14046434398302,-2411034903135,0,0,0,153306260385,0,0,0,[],[⟨2,1,286,124266445069⟩]⟩
 else (if j < 653 then ⟨0,-8665993885272,-1993807203157,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨14474238975368,-1475355035349,0,0,0,146860325658,0,0,0,[],[⟨2,1,286,126844818959⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7800457360235,-1687148879802,0,0,0,382227178490,0,0,[],[]⟩
 else ⟨13325569271657,-586337464663,0,0,0,141755261537,0,0,0,[],[⟨2,1,286,132641282305⟩]⟩)
 else (if j < 661 then ⟨0,-6934920835198,-1380490556447,0,0,0,382227178490,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-148399988287,0,0,0,153306260385,0,0,0,[],[⟨2,1,286,130876594374⟩]⟩
 else ⟨16885520844695,-5217213967844,0,0,0,0,0,0,0,[],[⟨1,1,162,521721396784⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨17118360926013,-3966013852685,0,0,0,0,0,0,0,[],[⟨1,1,162,484219322319⟩]⟩
 else ⟨17461249178416,-3014143128809,0,0,0,0,0,0,0,[],[⟨1,1,162,502357188135⟩]⟩)
 else (if j < 717 then ⟨14736969273410,-2375630705776,0,0,449071612089,101524296559,0,0,0,[],[]⟩
 else (if j < 721 then ⟨16568721633950,-1363568024004,0,0,511308948135,25267304570,0,0,0,[],[]⟩
 else ⟨0,23866844349,0,0,179223245258,99208877599,0,0,0,[],[⟨1,1,162,102890759774⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨16149963816271,-5217213967844,0,0,0,0,0,0,0,[],[⟨1,2,186,521721396784⟩]⟩
 else (if j < 769 then ⟨15977181056199,-5548223555342,0,0,0,0,0,0,0,[],[⟨1,2,186,659166634891⟩]⟩
 else ⟨16545564837637,-4547619121612,0,0,0,0,0,0,0,[],[⟨1,2,186,630533406872⟩]⟩))
 else (if j < 777 then ⟨16841275546236,-3619523906445,0,0,0,0,0,0,0,[],[⟨1,2,186,635984312958⟩]⟩
 else (if j < 781 then ⟨17049771757462,-3017621166395,0,10901812172,0,0,0,0,0,[],[⟨1,2,186,641435219044⟩]⟩
 else ⟨0,-1506691289784,0,22197582387,0,0,0,0,0,[],[⟨1,2,186,510932930987⟩]⟩))))))))

def p36_e42 : Book := ⟨36,true,false,96853376287787,-149615644718491,20019858220603,952680603688,9674522151378,1140676207265409,153306260385,41823579126,⟨159,18,12,0,0,1,1,25⟩,p36_e42Rates⟩
def p36_e42Root : AcrossRates := ⟨0,0,-80000000000,4400000000000,-1035540862061,1035540862061,3,46⟩
def p36_e42Exterior : FrontRates := ⟨20000000000,1035540862061,0,1209315268922⟩

theorem p36_e42_upper : weightedUpper p36_e42 = -935967153654 := by decide +kernel

theorem p36_e42_private : PrivOK p36_e42 := by
  have a : groups.all (fun p => (p36_e42.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_e42Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_e42Test0 : p36_e42Keys0.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_e42Test2 : p36_e42Keys2.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_e42Test4 : p36_e42Keys4.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_e42Test6 : p36_e42Keys6.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_e42Test8 : p36_e42Keys8.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_e42Test10 : p36_e42Keys10.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_e42Test12 : p36_e42Keys12.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_e42Test14 : p36_e42Keys14.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_e42Test16 : p36_e42Keys16.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_e42Test18 : p36_e42Keys18.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_e42Test20 : p36_e42Keys20.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_e42Test22 : p36_e42Keys22.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_e42Test24 : p36_e42Keys24.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_e42Test26 : p36_e42Keys26.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_e42Test28 : p36_e42Keys28.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_e42Test30 : p36_e42Keys30.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_e42Test32 : p36_e42Keys32.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_e42Test34 : p36_e42Keys34.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_e42Test36 : p36_e42Keys36.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_e42Test38 : p36_e42Keys38.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_e42Test40 : p36_e42Keys40.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_e42Test42 : p36_e42Keys42.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_e42Test44 : p36_e42Keys44.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_e42Test46 : p36_e42Keys46.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_e42Test48 : p36_e42Keys48.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_e42Test50 : p36_e42Keys50.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_e42Test52 : p36_e42Keys52.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_e42Test54 : p36_e42Keys54.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_e42Test56 : p36_e42Keys56.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_e42Test58 : p36_e42Keys58.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_e42Test60 : p36_e42Keys60.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_e42Test62 : p36_e42Keys62.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_e42Test64 : p36_e42Keys64.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_e42Test66 : p36_e42Keys66.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_e42Test68 : p36_e42Keys68.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_e42Test70 : p36_e42Keys70.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_e42Test72 : p36_e42Keys72.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_e42Test74 : p36_e42Keys74.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_e42Test76 : p36_e42Keys76.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_e42Test78 : p36_e42Keys78.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_e42Test80 : p36_e42Keys80.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_e42Test82 : p36_e42Keys82.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_e42Test84 : p36_e42Keys84.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_e42Test86 : p36_e42Keys86.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_e42Test88 : p36_e42Keys88.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_e42Test90 : p36_e42Keys90.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_e42Test92 : p36_e42Keys92.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_e42Test94 : p36_e42Keys94.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_e42Test96 : p36_e42Keys96.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_e42Test98 : p36_e42Keys98.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_e42Test100 : p36_e42Keys100.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_e42Test102 : p36_e42Keys102.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_e42Test104 : p36_e42Keys104.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_e42Test106 : p36_e42Keys106.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_e42Test108 : p36_e42Keys108.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_e42Test110 : p36_e42Keys110.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_e42Test112 : p36_e42Keys112.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_e42Test114 : p36_e42Keys114.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_e42Test116 : p36_e42Keys116.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_e42Test118 : p36_e42Keys118.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_e42Test120 : p36_e42Keys120.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_e42Test122 : p36_e42Keys122.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_e42Test124 : p36_e42Keys124.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_e42Test126 : p36_e42Keys126.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_e42Test128 : p36_e42Keys128.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_e42Test130 : p36_e42Keys130.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_e42Test132 : p36_e42Keys132.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_e42Test134 : p36_e42Keys134.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_e42Test136 : p36_e42Keys136.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_e42Test138 : p36_e42Keys138.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_e42Test140 : p36_e42Keys140.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_e42Test142 : p36_e42Keys142.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_e42Test144 : p36_e42Keys144.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_e42Test146 : p36_e42Keys146.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_e42Test148 : p36_e42Keys148.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_e42Test150 : p36_e42Keys150.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_e42Test152 : p36_e42Keys152.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_e42Test154 : p36_e42Keys154.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_e42Test156 : p36_e42Keys156.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_e42Test158 : p36_e42Keys158.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel
private def p36_e42Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_e42Test160 : p36_e42Keys160.all (sevenFront36Test p36_e42 p36_e42Root p36_e42Exterior) = true := by decide +kernel

theorem p36_e42_checked : SevenFront36Checked p36_e42 p36_e42Root p36_e42Exterior := by
  apply sevenFront36_of_test
  rw [show groups = p36_e42Keys0 ++ p36_e42Keys2 ++ p36_e42Keys4 ++ p36_e42Keys6 ++ p36_e42Keys8 ++ p36_e42Keys10 ++ p36_e42Keys12 ++ p36_e42Keys14 ++ p36_e42Keys16 ++ p36_e42Keys18 ++ p36_e42Keys20 ++ p36_e42Keys22 ++ p36_e42Keys24 ++ p36_e42Keys26 ++ p36_e42Keys28 ++ p36_e42Keys30 ++ p36_e42Keys32 ++ p36_e42Keys34 ++ p36_e42Keys36 ++ p36_e42Keys38 ++ p36_e42Keys40 ++ p36_e42Keys42 ++ p36_e42Keys44 ++ p36_e42Keys46 ++ p36_e42Keys48 ++ p36_e42Keys50 ++ p36_e42Keys52 ++ p36_e42Keys54 ++ p36_e42Keys56 ++ p36_e42Keys58 ++ p36_e42Keys60 ++ p36_e42Keys62 ++ p36_e42Keys64 ++ p36_e42Keys66 ++ p36_e42Keys68 ++ p36_e42Keys70 ++ p36_e42Keys72 ++ p36_e42Keys74 ++ p36_e42Keys76 ++ p36_e42Keys78 ++ p36_e42Keys80 ++ p36_e42Keys82 ++ p36_e42Keys84 ++ p36_e42Keys86 ++ p36_e42Keys88 ++ p36_e42Keys90 ++ p36_e42Keys92 ++ p36_e42Keys94 ++ p36_e42Keys96 ++ p36_e42Keys98 ++ p36_e42Keys100 ++ p36_e42Keys102 ++ p36_e42Keys104 ++ p36_e42Keys106 ++ p36_e42Keys108 ++ p36_e42Keys110 ++ p36_e42Keys112 ++ p36_e42Keys114 ++ p36_e42Keys116 ++ p36_e42Keys118 ++ p36_e42Keys120 ++ p36_e42Keys122 ++ p36_e42Keys124 ++ p36_e42Keys126 ++ p36_e42Keys128 ++ p36_e42Keys130 ++ p36_e42Keys132 ++ p36_e42Keys134 ++ p36_e42Keys136 ++ p36_e42Keys138 ++ p36_e42Keys140 ++ p36_e42Keys142 ++ p36_e42Keys144 ++ p36_e42Keys146 ++ p36_e42Keys148 ++ p36_e42Keys150 ++ p36_e42Keys152 ++ p36_e42Keys154 ++ p36_e42Keys156 ++ p36_e42Keys158 ++ p36_e42Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_e42Test0, p36_e42Test2, p36_e42Test4, p36_e42Test6, p36_e42Test8, p36_e42Test10, p36_e42Test12, p36_e42Test14, p36_e42Test16, p36_e42Test18, p36_e42Test20, p36_e42Test22, p36_e42Test24, p36_e42Test26, p36_e42Test28, p36_e42Test30, p36_e42Test32, p36_e42Test34, p36_e42Test36, p36_e42Test38, p36_e42Test40, p36_e42Test42, p36_e42Test44, p36_e42Test46, p36_e42Test48, p36_e42Test50, p36_e42Test52, p36_e42Test54, p36_e42Test56, p36_e42Test58, p36_e42Test60, p36_e42Test62, p36_e42Test64, p36_e42Test66, p36_e42Test68, p36_e42Test70, p36_e42Test72, p36_e42Test74, p36_e42Test76, p36_e42Test78, p36_e42Test80, p36_e42Test82, p36_e42Test84, p36_e42Test86, p36_e42Test88, p36_e42Test90, p36_e42Test92, p36_e42Test94, p36_e42Test96, p36_e42Test98, p36_e42Test100, p36_e42Test102, p36_e42Test104, p36_e42Test106, p36_e42Test108, p36_e42Test110, p36_e42Test112, p36_e42Test114, p36_e42Test116, p36_e42Test118, p36_e42Test120, p36_e42Test122, p36_e42Test124, p36_e42Test126, p36_e42Test128, p36_e42Test130, p36_e42Test132, p36_e42Test134, p36_e42Test136, p36_e42Test138, p36_e42Test140, p36_e42Test142, p36_e42Test144, p36_e42Test146, p36_e42Test148, p36_e42Test150, p36_e42Test152, p36_e42Test154, p36_e42Test156, p36_e42Test158, p36_e42Test160]

end Erdos151.Order67.Master
