import order67_lean.master.ThinCheck

/-! Integer prices for all thirteen thin cases at H = 33. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p33_thinRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,10794678850,0,25744208546,0,0,[],[]⟩
 else ⟨0,0,0,0,94117846335,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,10794678850,0,11887661172,31631765182,0,[(10,13856547374)],[]⟩
 else (if j < 57 then ⟨0,0,-21589357700,0,10794678850,0,15833826256,0,0,[(8,9910382290)],[]⟩
 else ⟨-9847591679656,0,0,0,10794678850,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-21589357700,0,10794678850,0,10794678850,55262708949,0,[(9,14949529696)],[]⟩
 else ⟨0,-1321938188659,0,0,10794678850,0,25744208546,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-10094436823435,0,0,10794678850,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1321938188659,0,0,10794678850,0,11156265108,24357782383,0,[(9,14587943438)],[]⟩
 else ⟨-21589357700,0,-43178715399,0,10794678850,0,25744208546,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-4348262625638,0,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨-21589357700,0,-43178715399,0,10794678850,0,21704580722,0,0,[(8,6172999866)],[]⟩)
 else (if j < 117 then ⟨0,-1391402741199,-21589357700,0,10794678850,0,25744208546,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-9003370395055,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,15127031013,5654361946,0,[(8,10617177533)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-1306348830959,0,0,10794678850,0,25744208546,0,0,[],[]⟩
 else ⟨0,-4655107769417,0,0,10794678850,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1306348830959,0,0,10794678850,0,10861897762,12124777714,0,[(8,14882310784)],[]⟩
 else (if j < 169 then ⟨-43178715399,0,-64768073099,0,10794678850,0,16001738780,0,0,[(2,9742469766)],[]⟩
 else ⟨-2515152940966,0,0,0,10794678850,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-43178715399,0,-64768073099,0,10794678850,0,28204500224,0,0,[(8,2435617442)],[]⟩
 else ⟨-21589357700,-1492046009137,-43178715399,0,10794678850,0,18689351557,0,0,[(7,7054856989)],[]⟩)
 else (if j < 174 then ⟨-3210128978769,-1492046009137,0,0,10794678850,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-21589357700,-1492046009137,-43178715399,0,10794678850,0,19557341844,0,0,[(7,7054856989)],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,25744208546,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-4139574555227,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,13279696201,7968528096,0,[(7,12464512345)],[]⟩)
 else (if j < 181 then ⟨0,-1290759473260,0,0,10794678850,0,43169224044,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-2881998084744,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1290759473260,0,0,10794678850,0,10794678850,0,0,[(7,14949529696)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-64768073099,0,-96771550658,0,10794678850,0,25744208546,0,0,[],[]⟩
 else ⟨-1598598098629,0,0,0,10794678850,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-64768073099,0,-86357430798,0,10794678850,0,40181521219,10414119860,0,[],[]⟩
 else (if j < 229 then ⟨-43178715399,-1593767374362,-64768073099,0,10794678850,0,22496718624,0,0,[(6,3247489922)],[]⟩
 else ⟨-43178715399,-6691701392099,0,0,10794678850,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-43178715399,-1593767374362,-64768073099,0,10794678850,0,27487262344,0,0,[(8,2435617442)],[]⟩
 else ⟨-21589357700,-1492046009137,-43178715399,0,10794678850,0,15867408761,0,0,[(5,9876799785)],[]⟩)
 else (if j < 234 then ⟨-21589357700,-3602451983338,0,0,10794678850,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-21589357700,-1492046009137,-43178715399,0,10794678850,0,18198682905,0,0,[(6,5490103100),(8,2055422540)],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,10794678850,0,0,[(5,12681824778),(6,2267704918)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-2558309275284,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,12411167838,2982890847,0,[(6,13333040708)],[]⟩)
 else (if j < 241 then ⟨0,-1290759473260,0,0,10794678850,0,31673845740,0,0,[(6,16987596198)],[]⟩
 else (if j < 242 then ⟨0,-2025443242408,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1290759473260,0,0,10794678850,0,10794678850,0,0,[(6,14949529696)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-86357430798,0,-148259967751,0,10794678850,0,25744208546,0,0,[],[]⟩
 else ⟨-1048665193228,0,0,0,10794678850,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-64768073099,-1695488739586,-96771550658,0,10794678850,0,25744208546,0,0,[],[]⟩
 else (if j < 288 then ⟨-1008670592583,-1695488739586,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨-43178715399,-1593767374362,-64768073099,0,10794678850,0,20872973663,0,0,[(4,4871234883)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-43178715399,-3043740053749,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨-21589357700,-1492046009137,-43178715399,0,10794678850,0,10794678850,0,0,[(3,10414119860),(4,4535409836)],[]⟩)
 else (if j < 294 then ⟨-1113861685031,-1492046009137,0,0,10794678850,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-21589357700,-1492046009137,-43178715399,0,10794678850,0,15251362033,55544466205,0,[(10,10492846513)],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,10954904754,0,0,[(5,14007470039),(6,781833753)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1797676635313,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1391402741199,-21589357700,0,10794678850,0,10794678850,74766944248,0,[(10,14949529696)],[]⟩)
 else (if j < 301 then ⟨0,-1294123730180,0,0,10794678850,0,10794678850,0,0,[(5,14368059631),(9,581470065)],[]⟩
 else (if j < 302 then ⟨0,-1535510337006,0,0,10794678850,0,0,0,0,[],[]⟩
 else ⟨0,-1294123730180,0,0,10794678850,0,10794678850,72421768220,0,[(10,14949529696)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨356376497520,0,-309787937749,14635697821,8594797159,10794678850,25744208546,0,0,[],[]⟩
 else ⟨101561381349,0,0,3000000000,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨366849783294,-1450140636041,-302093669957,16025206811,9719001735,10794678850,22663922053,0,0,[(7,3080286493)],[]⟩
 else (if j < 344 then ⟨976508465466,-6015019349637,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨417232601696,-1246956440615,-244512486380,12426024224,11967266864,10794678850,25744208546,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨998097823166,-2788179924751,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨428014619726,-1181236011825,-236432303266,13776941682,11967266864,10794678850,36769833231,0,0,[(4,22588296187)],[]⟩)
 else (if j < 352 then ⟨1019687180865,-1682069604945,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else (if j < 353 then ⟨550671508148,-917592667782,-111507709926,1143500342,23466855745,10794678850,30810187791,0,0,[(4,29491310865)],[]⟩
 else ⟨1041276538565,-1118219766192,0,3000000000,0,10794678850,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨563190046175,-860297666439,-101256876817,2277352801,23466855745,10794678850,28730623631,0,0,[(4,29510678642)],[]⟩
 else ⟨1062865896264,-771274119860,0,3000000000,0,10794678850,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-748845871467,-66176200068,28799626,25715408920,10794678850,32632580567,0,0,[(4,28750879132)],[]⟩
 else (if j < 392 then ⟨0,-532780569739,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨418633915614,0,-616570430481,25744208546,0,0,103550422754,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨359204407417,0,0,3000000000,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨536194109599,-1511519614123,-338761152183,13747854010,9719001735,0,25744208546,0,0,[],[]⟩
 else ⟨913647621607,-5124147379737,0,12476807310,0,10794678850,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨395643243996,-1362991885921,-266101844079,12426024224,11967266864,10794678850,52906639512,0,0,[],[]⟩
 else (if j < 404 then ⟨976508465466,-2359809674819,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨447524925673,-1165109645857,-214220162402,8639483727,15753807361,10794678850,36362893015,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨998097823166,-1446986616501,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨520011330776,-1004652409787,-144435592216,2277352801,23466855745,10794678850,29402064648,0,0,[(3,28599493049)],[]⟩)
 else (if j < 412 then ⟨1019687180865,-967702203709,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else (if j < 413 then ⟨550671508148,-902003310083,-111507709926,1143500342,23466855745,10794678850,23357161603,0,0,[(3,30137120031)],[]⟩
 else ⟨1041276538565,-671495812954,0,3000000000,0,10794678850,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨572260865847,-822031259559,-89918352227,1143500342,23466855745,10794678850,26169142291,0,0,[(3,30918845374)],[]⟩
 else ⟨1062865896264,-466828433217,0,3000000000,0,10794678850,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-745862930297,-69631384525,1360565342,23032725746,10794678850,34316367156,0,0,[(8,11833447769)],[]⟩
 else (if j < 452 then ⟨0,-314469059777,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨512829064279,-1632882122291,-393800944516,13969814963,9275079829,0,92502628570,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-909993851928,-6737509030847,0,259322679489,0,0,0,0,0,[],[]⟩
 else ⟨627958119274,-1246091436383,-224172490777,2277352801,23466855745,0,65043520107,0,0,[],[]⟩)
 else (if j < 460 then ⟨1162176941682,-1886446681000,0,3000000000,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨512467518593,-1158026804335,-187614307615,2277352801,23466855745,8567497399,32192719105,0,0,[(2,22322758962)],[]⟩
 else ⟨1183766299382,-1109441924214,0,3000000000,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨516640795485,-1037685245902,-152360833109,0,25744208546,10794678850,18121418973,0,0,[(2,32504415480)],[]⟩
 else ⟨998097823166,-826727398549,0,3000000000,0,10794678850,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨538230153185,-957180112873,-130771475410,0,25744208546,10794678850,10794678850,0,0,[(2,33677003494)],[]⟩
 else (if j < 472 then ⟨1019687180865,-599081762967,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨559819510884,-884102338081,-109182117710,0,25744208546,10794678850,10794678850,0,0,[(2,32601326379)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨1041276538565,-423679844128,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else ⟨581408868584,-808776154137,-85344350859,0,24620003970,10794678850,14122293897,0,0,[(2,33774058415)],[]⟩)
 else (if j < 480 then ⟨1062865896264,-292224371329,0,3000000000,0,10794678850,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-756994703281,-74166794361,1360565342,24383643204,10794678850,35429128533,0,0,[(2,29562128338)],[]⟩
 else ⟨0,-152235427304,0,0,3000000000,10794678850,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-1296838195166,-263321083531,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨-6471153006,-4026940934080,0,146382342124,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-1180034381846,-211890265691,0,0,0,25744208546,0,0,[],[]⟩
 else (if j < 520 then ⟨780680772984,-1613449415888,0,50687021087,0,0,0,0,0,[],[]⟩
 else ⟨0,-1063230568527,-171701781657,0,0,0,25744208546,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨1194309271701,-596758048912,0,1682128460,0,0,0,0,0,[],[]⟩
 else ⟨0,-965379797176,-150112423957,0,0,0,25744208546,0,0,[],[]⟩)
 else (if j < 528 then ⟨1070097823166,-425631969901,0,0,0,7794678850,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-869939184296,-128523066258,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨1019687180865,-308334802472,0,0,0,10794678850,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-781845061201,-106933708558,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨623669727529,-88780777528,0,0,0,10794678850,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-711488417092,-85344350859,0,0,0,25744208546,0,0,[],[]⟩
 else (if j < 540 then ⟨215410158560,-21589357700,0,0,0,10794678850,0,0,0,[],[]⟩
 else ⟨0,-679347784739,-63754993159,0,0,0,25744208546,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-60053713160,0,0,0,10794678850,0,0,0,[],[]⟩
 else ⟨52029579766,-3851438735766,0,139069750527,10786366936,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-1179266013833,-211947864943,0,0,0,25744208546,0,0,[],[]⟩
 else (if j < 580 then ⟨1072731745203,-737296499233,0,14180649560,13796939031,0,0,0,0,[],[]⟩
 else ⟨0,-1062462200513,-171701781657,0,0,0,25744208546,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨1204402042462,-329881596034,0,0,19306468258,0,0,0,0,[],[]⟩
 else ⟨0,-962645093671,-150112423957,0,0,0,25744208546,0,0,[],[]⟩)
 else (if j < 588 then ⟨1096437458460,-234440983153,0,0,9770778766,6477697085,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-867204480790,-128523066258,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨1049471500597,-222074232588,0,1758986678,13335297139,9553665528,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-792976834184,-106933708558,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨1041276538565,-148838376780,0,0,15700998196,10794678850,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-722620190076,-85344350859,0,0,0,25744208546,0,0,[],[]⟩
 else (if j < 600 then ⟨1062865896264,-75818201241,0,0,9618537871,10794678850,0,0,0,[],[]⟩
 else ⟨0,-690000000000,-63754993159,0,0,0,25744208546,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-11624630022,0,288436498,3504823030,10794678850,0,0,0,[],[]⟩
 else ⟨1285920764098,-539906089798,0,5914721741,0,0,0,0,0,[],[⟨1,2,122,25430341306⟩]⟩)
 else (if j < 641 then ⟨0,-1061693832500,-185638484278,0,0,0,25744208546,0,0,[],[]⟩
 else (if j < 644 then ⟨1306123407686,-335477559796,0,0,0,0,0,0,0,[],[⟨1,2,122,18105163742⟩,⟨2,1,286,7721296119⟩]⟩
 else ⟨0,-959910390165,-161703950551,0,0,0,25744208546,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1245524679746,-268382047837,0,0,0,1432016483,0,0,0,[],[⟨2,1,286,16057869748⟩]⟩
 else ⟨0,-874465251277,-137769416823,0,0,0,25744208546,0,0,[],[]⟩)
 else (if j < 652 then ⟨1130316796560,-201286535877,0,0,0,7794678850,0,0,0,[],[⟨2,1,286,12876538565⟩]⟩
 else (if j < 653 then ⟨0,-804108607168,-113834883096,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨1139328040800,-158589197452,0,1854928484,0,7843787512,0,0,0,[],[⟨2,1,286,11484463141⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-733751963060,-89900349368,0,0,0,25744208546,0,0,[],[]⟩
 else ⟨1053683890748,-41365799565,0,0,0,4218336647,0,0,0,[],[⟨2,1,286,13097696115⟩]⟩)
 else (if j < 661 then ⟨0,-720000000000,-65965815641,0,0,0,25744208546,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-60299897820,0,0,0,6067243948,0,0,0,[],[⟨2,1,286,15387683087⟩]⟩
 else ⟨1271497554421,-335477559796,0,0,0,0,0,0,0,[],[⟨1,1,162,33547755980⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨1293086912120,-268382047837,0,0,0,0,0,0,0,[],[⟨1,1,162,33547755980⟩]⟩
 else ⟨1314676269820,-201286535877,0,0,0,0,0,0,0,[],[⟨1,1,162,33547755980⟩]⟩)
 else (if j < 717 then ⟨1248177190638,-134191023918,0,0,30953705138,0,0,0,0,[],[⟨1,1,162,2594050842⟩]⟩
 else (if j < 721 then ⟨1087382443359,-155354480811,0,0,44662314033,0,0,0,0,[],[]⟩
 else ⟨0,-147321468367,0,0,25437100700,1367351753,0,0,0,[],[⟨1,1,162,20915853987⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-407442085461,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨1223835205590,-441511314163,0,0,0,0,0,0,0,[],[⟨1,2,186,50860682612⟩]⟩
 else ⟨1201537627824,-433814680042,0,378350709,0,0,0,0,0,[],[⟨1,2,186,55968198836⟩]⟩))
 else (if j < 777 then ⟨1178507283973,-427034003529,0,756701418,0,0,0,0,0,[],[⟨1,2,186,61167310821⟩]⟩
 else (if j < 781 then ⟨1194457361420,-389478696614,0,1216443516,0,0,0,0,0,[],[⟨1,2,186,61412478755⟩]⟩
 else ⟨0,-303861970126,0,0,0,384184007,0,0,0,[],[⟨1,2,186,58017722653⟩]⟩))))))))

def p33_thin : Book := ⟨33,true,false,11180992905133,-12423555716205,688026396130,0,703909578070,43057344541790,10794678850,3000000000,⟨30,14,8,1,0,0,0,0⟩,p33_thinRates⟩
def p33_thinRoot : AcrossRates := ⟨0,4531054824,143666428379,-14003864553,-45310548240,144993754367,6,20⟩

theorem p33_thin_upper : weightedUpper p33_thin = -1252416038177 := by decide +kernel

theorem p33_thin_private : PrivOK p33_thin := by
  have a : groups.all (fun p => (p33_thin.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_thinKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_thinTest0 : p33_thinKeys0.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_thinTest2 : p33_thinKeys2.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_thinTest4 : p33_thinKeys4.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_thinTest6 : p33_thinKeys6.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_thinTest8 : p33_thinKeys8.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_thinTest10 : p33_thinKeys10.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_thinTest12 : p33_thinKeys12.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_thinTest14 : p33_thinKeys14.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_thinTest16 : p33_thinKeys16.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_thinTest18 : p33_thinKeys18.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_thinTest20 : p33_thinKeys20.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_thinTest22 : p33_thinKeys22.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_thinTest24 : p33_thinKeys24.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_thinTest26 : p33_thinKeys26.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_thinTest28 : p33_thinKeys28.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_thinTest30 : p33_thinKeys30.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_thinTest32 : p33_thinKeys32.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_thinTest34 : p33_thinKeys34.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_thinTest36 : p33_thinKeys36.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_thinTest38 : p33_thinKeys38.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_thinTest40 : p33_thinKeys40.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_thinTest42 : p33_thinKeys42.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_thinTest44 : p33_thinKeys44.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_thinTest46 : p33_thinKeys46.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_thinTest48 : p33_thinKeys48.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_thinTest50 : p33_thinKeys50.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_thinTest52 : p33_thinKeys52.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_thinTest54 : p33_thinKeys54.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_thinTest56 : p33_thinKeys56.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_thinTest58 : p33_thinKeys58.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_thinTest60 : p33_thinKeys60.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_thinTest62 : p33_thinKeys62.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_thinTest64 : p33_thinKeys64.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_thinTest66 : p33_thinKeys66.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_thinTest68 : p33_thinKeys68.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_thinTest70 : p33_thinKeys70.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_thinTest72 : p33_thinKeys72.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_thinTest74 : p33_thinKeys74.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_thinTest76 : p33_thinKeys76.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_thinTest78 : p33_thinKeys78.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_thinTest80 : p33_thinKeys80.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_thinTest82 : p33_thinKeys82.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_thinTest84 : p33_thinKeys84.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_thinTest86 : p33_thinKeys86.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_thinTest88 : p33_thinKeys88.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_thinTest90 : p33_thinKeys90.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_thinTest92 : p33_thinKeys92.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_thinTest94 : p33_thinKeys94.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_thinTest96 : p33_thinKeys96.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_thinTest98 : p33_thinKeys98.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_thinTest100 : p33_thinKeys100.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_thinTest102 : p33_thinKeys102.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_thinTest104 : p33_thinKeys104.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_thinTest106 : p33_thinKeys106.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_thinTest108 : p33_thinKeys108.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_thinTest110 : p33_thinKeys110.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_thinTest112 : p33_thinKeys112.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_thinTest114 : p33_thinKeys114.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_thinTest116 : p33_thinKeys116.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_thinTest118 : p33_thinKeys118.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_thinTest120 : p33_thinKeys120.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_thinTest122 : p33_thinKeys122.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_thinTest124 : p33_thinKeys124.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_thinTest126 : p33_thinKeys126.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_thinTest128 : p33_thinKeys128.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_thinTest130 : p33_thinKeys130.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_thinTest132 : p33_thinKeys132.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_thinTest134 : p33_thinKeys134.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_thinTest136 : p33_thinKeys136.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_thinTest138 : p33_thinKeys138.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_thinTest140 : p33_thinKeys140.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_thinTest142 : p33_thinKeys142.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_thinTest144 : p33_thinKeys144.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_thinTest146 : p33_thinKeys146.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_thinTest148 : p33_thinKeys148.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_thinTest150 : p33_thinKeys150.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_thinTest152 : p33_thinKeys152.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_thinTest154 : p33_thinKeys154.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_thinTest156 : p33_thinKeys156.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_thinTest158 : p33_thinKeys158.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel
private def p33_thinKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_thinTest160 : p33_thinKeys160.all (thinTest p33_thin p33_thinRoot 15000000000) = true := by decide +kernel

theorem p33_thin_checked : ThinChecked p33_thin p33_thinRoot 15000000000 := by
  apply thin_of_test
  rw [show groups = p33_thinKeys0 ++ p33_thinKeys2 ++ p33_thinKeys4 ++ p33_thinKeys6 ++ p33_thinKeys8 ++ p33_thinKeys10 ++ p33_thinKeys12 ++ p33_thinKeys14 ++ p33_thinKeys16 ++ p33_thinKeys18 ++ p33_thinKeys20 ++ p33_thinKeys22 ++ p33_thinKeys24 ++ p33_thinKeys26 ++ p33_thinKeys28 ++ p33_thinKeys30 ++ p33_thinKeys32 ++ p33_thinKeys34 ++ p33_thinKeys36 ++ p33_thinKeys38 ++ p33_thinKeys40 ++ p33_thinKeys42 ++ p33_thinKeys44 ++ p33_thinKeys46 ++ p33_thinKeys48 ++ p33_thinKeys50 ++ p33_thinKeys52 ++ p33_thinKeys54 ++ p33_thinKeys56 ++ p33_thinKeys58 ++ p33_thinKeys60 ++ p33_thinKeys62 ++ p33_thinKeys64 ++ p33_thinKeys66 ++ p33_thinKeys68 ++ p33_thinKeys70 ++ p33_thinKeys72 ++ p33_thinKeys74 ++ p33_thinKeys76 ++ p33_thinKeys78 ++ p33_thinKeys80 ++ p33_thinKeys82 ++ p33_thinKeys84 ++ p33_thinKeys86 ++ p33_thinKeys88 ++ p33_thinKeys90 ++ p33_thinKeys92 ++ p33_thinKeys94 ++ p33_thinKeys96 ++ p33_thinKeys98 ++ p33_thinKeys100 ++ p33_thinKeys102 ++ p33_thinKeys104 ++ p33_thinKeys106 ++ p33_thinKeys108 ++ p33_thinKeys110 ++ p33_thinKeys112 ++ p33_thinKeys114 ++ p33_thinKeys116 ++ p33_thinKeys118 ++ p33_thinKeys120 ++ p33_thinKeys122 ++ p33_thinKeys124 ++ p33_thinKeys126 ++ p33_thinKeys128 ++ p33_thinKeys130 ++ p33_thinKeys132 ++ p33_thinKeys134 ++ p33_thinKeys136 ++ p33_thinKeys138 ++ p33_thinKeys140 ++ p33_thinKeys142 ++ p33_thinKeys144 ++ p33_thinKeys146 ++ p33_thinKeys148 ++ p33_thinKeys150 ++ p33_thinKeys152 ++ p33_thinKeys154 ++ p33_thinKeys156 ++ p33_thinKeys158 ++ p33_thinKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_thinTest0, p33_thinTest2, p33_thinTest4, p33_thinTest6, p33_thinTest8, p33_thinTest10, p33_thinTest12, p33_thinTest14, p33_thinTest16, p33_thinTest18, p33_thinTest20, p33_thinTest22, p33_thinTest24, p33_thinTest26, p33_thinTest28, p33_thinTest30, p33_thinTest32, p33_thinTest34, p33_thinTest36, p33_thinTest38, p33_thinTest40, p33_thinTest42, p33_thinTest44, p33_thinTest46, p33_thinTest48, p33_thinTest50, p33_thinTest52, p33_thinTest54, p33_thinTest56, p33_thinTest58, p33_thinTest60, p33_thinTest62, p33_thinTest64, p33_thinTest66, p33_thinTest68, p33_thinTest70, p33_thinTest72, p33_thinTest74, p33_thinTest76, p33_thinTest78, p33_thinTest80, p33_thinTest82, p33_thinTest84, p33_thinTest86, p33_thinTest88, p33_thinTest90, p33_thinTest92, p33_thinTest94, p33_thinTest96, p33_thinTest98, p33_thinTest100, p33_thinTest102, p33_thinTest104, p33_thinTest106, p33_thinTest108, p33_thinTest110, p33_thinTest112, p33_thinTest114, p33_thinTest116, p33_thinTest118, p33_thinTest120, p33_thinTest122, p33_thinTest124, p33_thinTest126, p33_thinTest128, p33_thinTest130, p33_thinTest132, p33_thinTest134, p33_thinTest136, p33_thinTest138, p33_thinTest140, p33_thinTest142, p33_thinTest144, p33_thinTest146, p33_thinTest148, p33_thinTest150, p33_thinTest152, p33_thinTest154, p33_thinTest156, p33_thinTest158, p33_thinTest160]

end Erdos151.Order67.Master
