import order67_lean.master.AcrossCheck

/-! Integer prices for H = 36 at 18 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_e18Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,238875846,594837575,0,1597049229,0,0,[],[]⟩
 else ⟨0,0,0,0,2030346285,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1388125831,208923398,0,1597049229,5134656529,1368899339,[],[]⟩
 else (if j < 57 then ⟨-611749755,0,-3070613601,334233186,729205096,0,1597049229,0,0,[],[]⟩
 else ⟨-244884895827,0,0,19226492,208923398,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-8002327521,0,-3194098458,1388125831,208923398,0,1597049229,5134656529,0,[],[]⟩
 else ⟨0,-30599056982,-505258947,252629473,697294524,0,1597049229,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-245720589418,0,19226492,208923398,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-50061249167,-2776251662,1388125831,208923398,0,1597049229,3423104352,1368899339,[],[]⟩
 else ⟨-5296062335,0,-9577416885,657822985,689222575,0,1597049229,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-113742447913,0,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨-10177886753,0,-6388196915,1388125831,208923398,0,1597049229,5134656529,0,[],[]⟩)
 else (if j < 117 then ⟨-1434882070,-36344088392,-4036760943,374197988,795073470,0,1597049229,0,0,[],[]⟩
 else (if j < 118 then ⟨-56716617,-228263872801,0,28358308,208923398,0,0,0,0,[],[]⟩
 else ⟨-7201180449,-51802946917,-5970350120,1236732486,208923398,0,1597049229,1303597517,1217505994,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-30312847878,-990935629,242838341,734012760,0,1597049229,0,0,[],[]⟩
 else ⟨0,-114578141505,0,19226492,208923398,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-49253941018,-5552503324,1366489089,208923398,0,1597049229,1408637790,1347262597,[],[]⟩
 else (if j < 169 then ⟨-4871470138,0,-7170565658,292671561,811430014,0,1597049229,0,0,[],[]⟩
 else ⟨-70028298609,0,0,19226492,208923398,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-9288962042,0,-9582295373,995484703,208923398,0,1597049229,0,0,[(9,40257695)],[]⟩
 else ⟨-4701275388,-45042106634,-8008490644,500494848,796980530,0,1597049229,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2183593181,-206553403057,0,19226492,208923398,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-8833248478,-56111004065,-9164448577,1164005768,208923398,0,1597049229,285423467,0,[],[]⟩
 else ⟨-1795810008,-36125074819,-4357222504,352613336,837714929,0,1597049229,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-725182988,-105515550011,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨-8072607980,-53071873476,-8746601782,1294410966,208923398,0,1597049229,399544060,1275184474,[],[]⟩)
 else (if j < 181 then ⟨0,-30006731728,-1473768448,231625277,767176167,0,1597049229,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-70863992200,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨0,-49225555576,-8328754986,1388125831,208923398,0,1597049229,0,1368899339,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-9500646458,0,-14293319918,582091555,842236043,0,1597049229,0,0,[],[]⟩
 else ⟨-48171223957,0,0,19226492,208923398,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-10612310952,0,-12776393831,879377778,208923398,0,1597049229,0,0,[(8,248477026)],[]⟩
 else (if j < 229 then ⟨-4310469745,-40904840507,-6305769612,159935005,837714929,0,1597049229,0,0,[(6,5659320)],[]⟩
 else ⟨-4310469745,-180589180184,0,19226492,208923398,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-10077981908,-56451103189,-12358547035,1038071908,208923398,0,1597049229,0,0,[(8,184706322)],[]⟩
 else ⟨-3995933039,-41895769170,-6660675206,343166712,849460785,0,1597049229,0,0,[],[]⟩)
 else (if j < 234 then ⟨-2852059552,-94326081953,0,19226492,208923398,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-11074531214,-61041645456,-11940700240,1388125831,208923398,0,2095657627,1711552176,1368899339,[],[]⟩
 else ⟨-1730323354,-34712100387,-4336552391,288387226,837714929,0,1597049229,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-1393649359,-64599442414,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨-8709238771,-53589722018,-11522853444,1317949536,208923398,0,1597049229,0,1298723044,[(10,98246814)],[]⟩)
 else (if j < 241 then ⟨0,-30982478024,-2292729390,268792059,861447082,0,1597049229,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-49006917548,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨0,-49147453371,-11105006648,1384220721,208923398,0,1597049229,0,1364994229,[(6,294370620)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-13480067073,0,-20941850986,812387063,784662166,0,1597049229,0,1368899339,[],[]⟩
 else ⟨-35056979165,0,0,19226492,208923398,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-10395739050,-54581301601,-15800451192,626623972,887491556,0,1597049229,0,1285965638,[],[]⟩
 else (if j < 288 then ⟨-6437346309,-150371204183,0,54101829,208923398,0,0,0,0,[],[]⟩
 else ⟨-5096806916,-41794247228,-7287399168,178905602,916390524,0,1597049229,0,867146237,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-4978936116,-81009737330,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨-3597171001,-39592527558,-5849375311,224161115,901941040,0,1597049229,0,897952265,[],[]⟩)
 else (if j < 294 then ⟨-3520525923,-56916974918,0,19226492,208923398,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-10657677510,-58662411638,-14716951902,1279978839,208923398,0,1597049229,0,1260752347,[],[]⟩
 else ⟨-3102679128,-33238096758,-3905687681,204999846,882779770,0,1597049229,0,859629726,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-3102679128,-43881247766,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨-11105006648,-55180480246,-14299105106,1388125831,208923398,0,1597049229,0,1368899339,[],[]⟩)
 else (if j < 301 then ⟨0,-30602472438,-3819974671,295482936,747219193,0,1597049229,0,814552239,[],[]⟩
 else (if j < 302 then ⟨0,-35892672757,0,19226492,208923398,0,0,0,0,[],[]⟩
 else ⟨0,-49225555576,-13881258310,1388125831,208923398,0,1597049229,0,1368899339,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨13702127969,0,-19426091098,809165398,787883831,0,1597049229,0,0,[],[]⟩
 else ⟨-8548756078,0,0,228149890,0,208923398,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨13984165811,-26475393051,-12146423069,542868670,934489151,208923398,1597049229,0,0,[],[]⟩
 else (if j < 344 then ⟨16273460277,-133495531448,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨15048881991,-25254763000,-10826835895,596583946,920039667,208923398,1597049229,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨17996354441,-62474670707,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨18674513468,-16720114872,-5297147965,330184810,837714929,208923398,1597049229,0,0,[],[]⟩)
 else (if j < 352 then ⟨19490792827,-37423998575,0,228149890,0,208923398,0,0,0,[],[]⟩
 else (if j < 353 then ⟨20151580498,-14499962997,-3591625157,332356229,856876199,208923398,1597049229,0,0,[(5,87808800)],[]⟩
 else ⟨20985231213,-24151443315,0,228149890,0,208923398,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨22124351455,-9511206917,-1676835002,272564658,765523039,208923398,1597049229,0,0,[(2,295046230)],[]⟩
 else ⟨22479669599,-15590134805,0,228149890,0,208923398,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-9448928758,-487159853,375021607,856876199,208923398,1597049229,0,0,[(2,125049478)],[]⟩
 else (if j < 392 then ⟨0,-9384449670,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨11616723712,0,-22620189555,809165398,787883831,0,5564802971,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5504634319,0,0,228149890,0,208923398,0,0,0,[],[]⟩
 else (if j < 397 then ⟨14623306091,-29436203589,-17088466599,620147399,976901830,0,1597049229,0,0,[],[]⟩
 else ⟨17644750211,-125060145004,0,228149890,0,7158497,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨12737905823,-28010723651,-14206768688,624780435,972268794,208923398,1597049229,0,0,[],[]⟩
 else (if j < 404 then ⟨15735876158,-59441604104,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨15765911584,-21587376209,-9255095788,433084513,1006901549,208923398,1597049229,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨17405388569,-36887025095,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨17725754245,-18020744210,-6927256302,374908979,1021351034,208923398,1597049229,0,0,[(9,49180351)],[]⟩)
 else (if j < 412 then ⟨18899826956,-24643673867,0,228149890,0,208923398,0,0,0,[],[]⟩
 else (if j < 413 then ⟨19684793806,-14456320735,-5042642296,316833832,1035800518,208923398,1597049229,0,0,[(3,414494026)],[]⟩
 else ⟨20394265342,-16699887775,0,228149890,0,208923398,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨20111388508,-13516656305,-3681258310,450314292,893724096,208923398,2095322134,0,0,[],[]⟩
 else ⟨21888703728,-10905884252,0,228149890,0,208923398,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-13472802119,-3263411515,532349743,1064699486,208923398,1597049229,0,0,[(9,49180351)],[]⟩
 else (if j < 452 then ⟨0,-6340327910,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨12018261868,-33882919867,-21451754980,685102394,911946834,0,6400602406,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨15030853781,-117072349887,0,308528405,0,0,0,0,0,[],[]⟩
 else ⟨14364814672,-28661569191,-17405098568,578588092,1018461137,0,5244804201,0,0,[],[]⟩)
 else (if j < 460 then ⟨16626730322,-54848355319,0,228149890,0,33849373,0,0,0,[],[]⟩
 else (if j < 461 then ⟨17631719255,-19252462769,-10535218052,261539762,1046167341,47745028,3905330028,0,0,[],[]⟩
 else ⟨18662758677,-33288394929,0,228149890,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨16185259616,-19524575799,-11165482970,306795275,1290253954,208923398,3425374440,0,0,[],[]⟩
 else ⟨16814422698,-24093202289,0,228149890,0,208923398,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨18899550246,-13617273003,-7896325866,154313745,1238218718,208923398,2676989953,0,0,[(4,469545463)],[]⟩
 else (if j < 472 then ⟨18308861084,-16975479042,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨20036512580,-12434501990,-6875356768,198998251,1282903224,208923398,2595627463,0,0,[(6,256548381)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨19803299471,-11732184081,0,228149890,0,208923398,0,0,0,[],[]⟩
 else ⟨22048082807,-8605601524,-6457509973,134356771,1250986110,208923398,1597049229,0,0,[(2,1864122913)],[]⟩)
 else (if j < 480 then ⟨8885495526,-5786813523,0,228149890,0,208923398,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-12309960301,-6039663177,475691690,1121357538,208923398,1698807617,0,0,[(2,913588116)],[]⟩
 else ⟨0,-977213078,0,0,228149890,208923398,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-17289695504,-16572808282,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨-20092942645,-124852400186,0,4625132225,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-14550134474,-14443409310,0,0,0,1597049229,0,0,[],[]⟩
 else (if j < 520 then ⟨17061676412,-30516141604,0,167609641,0,0,0,0,0,[],[]⟩
 else ⟨0,-11810573443,-12314010339,0,0,0,1597049229,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨19469937907,-19061886476,0,53381752,0,0,0,0,0,[],[]⟩
 else ⟨0,-9071012413,-10487302021,0,0,0,1597049229,0,0,[],[]⟩)
 else (if j < 528 then ⟨17359056717,-13830567995,0,33993194,0,208923398,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7164509172,-10069455226,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨18753645765,-8958976087,0,0,0,208923398,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-5258005930,-9651608430,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨20148234812,-5517868920,0,0,0,208923398,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-3351502689,-9233761635,0,0,0,1597049229,0,0,[],[]⟩
 else (if j < 540 then ⟨14276617643,-1680115506,0,0,0,208923398,0,0,0,[],[]⟩
 else ⟨0,-1671387182,-8815914839,0,0,0,1597049229,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,208923398,0,0,0,[],[]⟩
 else ⟨-45675266831,-199883026862,0,7749052014,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-14132287678,-15508108796,0,0,0,1597049229,0,0,[],[]⟩
 else (if j < 580 then ⟨10101961736,-34651117754,0,963703241,0,0,0,0,0,[],[]⟩
 else ⟨0,-11392726648,-13681400479,0,0,0,1597049229,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨19092499044,-11442456156,0,26690876,0,0,0,0,0,[],[]⟩
 else ⟨0,-8653165618,-13263553684,0,0,0,1597049229,0,0,[],[]⟩)
 else (if j < 588 then ⟨19992644257,-7399625231,0,0,60111182,50488761,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-6746662376,-12845706888,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨20102333323,-5715941378,0,12378855,420508338,130846166,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-4840159135,-12427860092,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨19642975866,-4667947546,0,0,958063489,208923398,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2933655893,-12010013297,0,0,0,1597049229,0,0,[],[]⟩
 else (if j < 600 then ⟨20444790330,-2089209560,0,0,854879766,189725014,0,0,0,[],[]⟩
 else ⟨0,-1253540387,-11592166501,0,0,0,1597049229,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-226387735,0,0,744328223,208923398,0,0,0,[],[]⟩
 else ⟨17227351499,-26642931521,0,574906290,0,0,0,0,0,[],[⟨1,2,122,758149842⟩,⟨1,1,136,19026992⟩]⟩)
 else (if j < 641 then ⟨0,-11342376461,-16457652141,0,0,0,1597049229,0,0,[],[]⟩
 else (if j < 644 then ⟨23756262427,-11262490334,0,0,0,0,0,0,0,[],[⟨1,2,122,840200374⟩]⟩
 else ⟨0,-8681814589,-16039805346,0,0,0,1597049229,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨22577237045,-5478382521,0,0,0,0,0,0,0,[],[⟨1,2,122,394623079⟩]⟩
 else ⟨0,-6328815581,-15621958550,0,0,0,1597049229,0,0,[],[]⟩)
 else (if j < 652 then ⟨18116017987,-5848741085,0,0,0,184814542,0,0,0,[],[⟨2,1,286,394987820⟩]⟩
 else (if j < 653 then ⟨0,-4422312339,-15204111754,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨18327814396,-4774731845,0,0,0,208923398,0,0,0,[],[⟨2,1,286,487030064⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2515809098,-14786264959,0,0,0,1597049229,0,0,[],[]⟩
 else ⟨15581853691,-1340264961,0,0,0,166686609,0,0,0,[],[⟨2,1,286,392150048⟩]⟩)
 else (if j < 661 then ⟨0,-835693591,-14368418163,0,0,0,1597049229,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-712858251,0,0,0,208923398,0,0,0,[],[⟨2,1,286,402568519⟩]⟩
 else ⟨20450298021,-15553220222,0,0,0,0,0,0,0,[],[⟨1,2,156,339758056⟩,⟨1,1,162,1215563966⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨23028048697,-12442576177,0,0,0,0,0,0,0,[],[⟨1,2,156,1242078873⟩,⟨1,1,162,313243149⟩]⟩
 else ⟨20961737746,-9331932133,0,0,0,0,0,0,0,[],[⟨1,1,162,1555322022⟩]⟩)
 else (if j < 717 then ⟨16017193927,-4689136362,0,0,0,208923398,0,0,0,[],[⟨1,1,162,963360693⟩]⟩
 else (if j < 721 then ⟨16510208046,-3861266729,0,0,56244174,208923398,0,0,0,[],[⟨1,1,162,1000944355⟩]⟩
 else ⟨0,-3558618890,0,0,1160857117,208923398,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨17083429074,-15553220222,0,0,0,0,0,0,0,[],[⟨1,2,186,1555322022⟩]⟩
 else (if j < 769 then ⟨17094798073,-14474965161,0,0,0,0,0,0,0,[],[⟨1,2,186,1758560921⟩]⟩
 else ⟨17899566993,-10599078745,0,0,0,0,0,0,0,[],[⟨1,2,186,1565099858⟩]⟩))
 else (if j < 777 then ⟨14213330476,-8240639482,0,28275866,0,0,0,0,0,[],[⟨1,2,186,1545532316⟩]⟩
 else (if j < 781 then ⟨9622156538,-3841168808,0,0,0,0,0,0,0,[],[⟨1,2,186,1263599686⟩]⟩
 else ⟨0,-2439681041,0,0,0,0,0,0,0,[],[⟨1,2,186,1163493417⟩]⟩))))))))

def p36_e18 : Book := ⟨36,true,false,-130693498673,-292369865109,0,10200000000,38412431091,2195821003278,208923398,228149890,⟨94,20,13,0,0,0,1,0⟩,p36_e18Rates⟩
def p36_e18Root : AcrossRates := ⟨0,0,-10122382291,10122382291,0,0,3,52⟩

theorem p36_e18_upper : weightedUpper p36_e18 = -50589036947 := by decide +kernel

theorem p36_e18_private : PrivOK p36_e18 := by
  have a : groups.all (fun p => (p36_e18.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_e18Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_e18Test0 : p36_e18Keys0.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_e18Test2 : p36_e18Keys2.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_e18Test4 : p36_e18Keys4.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_e18Test6 : p36_e18Keys6.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_e18Test8 : p36_e18Keys8.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_e18Test10 : p36_e18Keys10.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_e18Test12 : p36_e18Keys12.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_e18Test14 : p36_e18Keys14.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_e18Test16 : p36_e18Keys16.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_e18Test18 : p36_e18Keys18.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_e18Test20 : p36_e18Keys20.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_e18Test22 : p36_e18Keys22.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_e18Test24 : p36_e18Keys24.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_e18Test26 : p36_e18Keys26.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_e18Test28 : p36_e18Keys28.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_e18Test30 : p36_e18Keys30.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_e18Test32 : p36_e18Keys32.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_e18Test34 : p36_e18Keys34.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_e18Test36 : p36_e18Keys36.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_e18Test38 : p36_e18Keys38.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_e18Test40 : p36_e18Keys40.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_e18Test42 : p36_e18Keys42.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_e18Test44 : p36_e18Keys44.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_e18Test46 : p36_e18Keys46.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_e18Test48 : p36_e18Keys48.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_e18Test50 : p36_e18Keys50.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_e18Test52 : p36_e18Keys52.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_e18Test54 : p36_e18Keys54.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_e18Test56 : p36_e18Keys56.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_e18Test58 : p36_e18Keys58.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_e18Test60 : p36_e18Keys60.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_e18Test62 : p36_e18Keys62.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_e18Test64 : p36_e18Keys64.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_e18Test66 : p36_e18Keys66.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_e18Test68 : p36_e18Keys68.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_e18Test70 : p36_e18Keys70.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_e18Test72 : p36_e18Keys72.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_e18Test74 : p36_e18Keys74.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_e18Test76 : p36_e18Keys76.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_e18Test78 : p36_e18Keys78.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_e18Test80 : p36_e18Keys80.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_e18Test82 : p36_e18Keys82.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_e18Test84 : p36_e18Keys84.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_e18Test86 : p36_e18Keys86.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_e18Test88 : p36_e18Keys88.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_e18Test90 : p36_e18Keys90.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_e18Test92 : p36_e18Keys92.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_e18Test94 : p36_e18Keys94.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_e18Test96 : p36_e18Keys96.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_e18Test98 : p36_e18Keys98.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_e18Test100 : p36_e18Keys100.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_e18Test102 : p36_e18Keys102.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_e18Test104 : p36_e18Keys104.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_e18Test106 : p36_e18Keys106.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_e18Test108 : p36_e18Keys108.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_e18Test110 : p36_e18Keys110.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_e18Test112 : p36_e18Keys112.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_e18Test114 : p36_e18Keys114.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_e18Test116 : p36_e18Keys116.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_e18Test118 : p36_e18Keys118.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_e18Test120 : p36_e18Keys120.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_e18Test122 : p36_e18Keys122.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_e18Test124 : p36_e18Keys124.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_e18Test126 : p36_e18Keys126.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_e18Test128 : p36_e18Keys128.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_e18Test130 : p36_e18Keys130.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_e18Test132 : p36_e18Keys132.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_e18Test134 : p36_e18Keys134.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_e18Test136 : p36_e18Keys136.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_e18Test138 : p36_e18Keys138.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_e18Test140 : p36_e18Keys140.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_e18Test142 : p36_e18Keys142.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_e18Test144 : p36_e18Keys144.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_e18Test146 : p36_e18Keys146.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_e18Test148 : p36_e18Keys148.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_e18Test150 : p36_e18Keys150.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_e18Test152 : p36_e18Keys152.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_e18Test154 : p36_e18Keys154.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_e18Test156 : p36_e18Keys156.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_e18Test158 : p36_e18Keys158.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel
private def p36_e18Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_e18Test160 : p36_e18Keys160.all (acrossTest p36_e18 p36_e18Root) = true := by decide +kernel

theorem p36_e18_checked : AcrossChecked p36_e18 p36_e18Root := by
  apply across_of_test
  rw [show groups = p36_e18Keys0 ++ p36_e18Keys2 ++ p36_e18Keys4 ++ p36_e18Keys6 ++ p36_e18Keys8 ++ p36_e18Keys10 ++ p36_e18Keys12 ++ p36_e18Keys14 ++ p36_e18Keys16 ++ p36_e18Keys18 ++ p36_e18Keys20 ++ p36_e18Keys22 ++ p36_e18Keys24 ++ p36_e18Keys26 ++ p36_e18Keys28 ++ p36_e18Keys30 ++ p36_e18Keys32 ++ p36_e18Keys34 ++ p36_e18Keys36 ++ p36_e18Keys38 ++ p36_e18Keys40 ++ p36_e18Keys42 ++ p36_e18Keys44 ++ p36_e18Keys46 ++ p36_e18Keys48 ++ p36_e18Keys50 ++ p36_e18Keys52 ++ p36_e18Keys54 ++ p36_e18Keys56 ++ p36_e18Keys58 ++ p36_e18Keys60 ++ p36_e18Keys62 ++ p36_e18Keys64 ++ p36_e18Keys66 ++ p36_e18Keys68 ++ p36_e18Keys70 ++ p36_e18Keys72 ++ p36_e18Keys74 ++ p36_e18Keys76 ++ p36_e18Keys78 ++ p36_e18Keys80 ++ p36_e18Keys82 ++ p36_e18Keys84 ++ p36_e18Keys86 ++ p36_e18Keys88 ++ p36_e18Keys90 ++ p36_e18Keys92 ++ p36_e18Keys94 ++ p36_e18Keys96 ++ p36_e18Keys98 ++ p36_e18Keys100 ++ p36_e18Keys102 ++ p36_e18Keys104 ++ p36_e18Keys106 ++ p36_e18Keys108 ++ p36_e18Keys110 ++ p36_e18Keys112 ++ p36_e18Keys114 ++ p36_e18Keys116 ++ p36_e18Keys118 ++ p36_e18Keys120 ++ p36_e18Keys122 ++ p36_e18Keys124 ++ p36_e18Keys126 ++ p36_e18Keys128 ++ p36_e18Keys130 ++ p36_e18Keys132 ++ p36_e18Keys134 ++ p36_e18Keys136 ++ p36_e18Keys138 ++ p36_e18Keys140 ++ p36_e18Keys142 ++ p36_e18Keys144 ++ p36_e18Keys146 ++ p36_e18Keys148 ++ p36_e18Keys150 ++ p36_e18Keys152 ++ p36_e18Keys154 ++ p36_e18Keys156 ++ p36_e18Keys158 ++ p36_e18Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_e18Test0, p36_e18Test2, p36_e18Test4, p36_e18Test6, p36_e18Test8, p36_e18Test10, p36_e18Test12, p36_e18Test14, p36_e18Test16, p36_e18Test18, p36_e18Test20, p36_e18Test22, p36_e18Test24, p36_e18Test26, p36_e18Test28, p36_e18Test30, p36_e18Test32, p36_e18Test34, p36_e18Test36, p36_e18Test38, p36_e18Test40, p36_e18Test42, p36_e18Test44, p36_e18Test46, p36_e18Test48, p36_e18Test50, p36_e18Test52, p36_e18Test54, p36_e18Test56, p36_e18Test58, p36_e18Test60, p36_e18Test62, p36_e18Test64, p36_e18Test66, p36_e18Test68, p36_e18Test70, p36_e18Test72, p36_e18Test74, p36_e18Test76, p36_e18Test78, p36_e18Test80, p36_e18Test82, p36_e18Test84, p36_e18Test86, p36_e18Test88, p36_e18Test90, p36_e18Test92, p36_e18Test94, p36_e18Test96, p36_e18Test98, p36_e18Test100, p36_e18Test102, p36_e18Test104, p36_e18Test106, p36_e18Test108, p36_e18Test110, p36_e18Test112, p36_e18Test114, p36_e18Test116, p36_e18Test118, p36_e18Test120, p36_e18Test122, p36_e18Test124, p36_e18Test126, p36_e18Test128, p36_e18Test130, p36_e18Test132, p36_e18Test134, p36_e18Test136, p36_e18Test138, p36_e18Test140, p36_e18Test142, p36_e18Test144, p36_e18Test146, p36_e18Test148, p36_e18Test150, p36_e18Test152, p36_e18Test154, p36_e18Test156, p36_e18Test158, p36_e18Test160]

end Erdos151.Order67.Master
