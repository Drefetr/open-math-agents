import order67_lean.master.MiddleRows

/-! Integer prices for H = 30, with 34 ≤ E ≤ 88. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p30_e34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,368193785,0,1160772115,0,0,[(10,158484492)],[]⟩
 else ⟨0,0,0,0,1842726927,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-1280183745,295382325,368193785,0,663576110,0,568779523,[(10,323080874)],[]⟩
 else (if j < 57 then ⟨0,0,-859073479,0,368193785,0,1192074646,0,0,[(8,126412261)],[]⟩
 else ⟨-159543976994,0,0,0,368193785,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-919823110,0,-1513940723,182839209,368193785,0,663576110,0,0,[(9,400838781)],[]⟩
 else ⟨0,-48907864395,0,0,368193785,0,810563104,0,0,[(9,176093880)],[]⟩)
 else (if j < 62 then ⟨0,-161016752135,0,0,368193785,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-22832562569,-1240370926,257928253,405647857,0,663576110,0,568779523,[(9,429463247)],[]⟩
 else ⟨-767634602,0,-1718146958,0,368193785,0,1243330728,0,0,[(9,48639027)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-71071988497,0,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-3130693202,0,-3934488187,295382325,368193785,0,840586177,0,0,[(8,377484069)],[]⟩)
 else (if j < 117 then ⟨0,-41572388898,-859073479,0,368193785,0,860244724,0,0,[(8,126412261)],[]⟩
 else (if j < 118 then ⟨0,-143616752135,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-1955890679,-30362462807,-2942063867,295382325,368193785,0,663576110,0,568779523,[(8,432508568)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-19555674479,0,0,368193785,0,1036345031,0,0,[(8,198105615)],[]⟩
 else ⟨0,-72544763638,0,0,368193785,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-21752978774,-996062567,196913638,458656874,0,663576110,0,560773925,[(5,2594691),(8,584266011)],[]⟩
 else (if j < 169 then ⟨-2078159766,0,-2940816490,0,368193785,0,1176422948,0,0,[(7,32542923)],[]⟩
 else ⟨-41581325665,0,0,0,368193785,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-4441218366,0,-5261640408,295382325,368193785,0,941317906,0,0,[(7,381903641)],[]⟩
 else ⟨-903357242,-33501912399,-1863585379,0,368193785,0,792260429,0,0,[(3,194396556)],[]⟩)
 else (if j < 174 then ⟨-903357242,-124410037650,0,0,368193785,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-3266415843,-34852349482,-4269216088,295382325,368193785,0,663576110,0,0,[(7,479228636)],[]⟩
 else ⟨-91438877,-28301406748,-859073479,0,429536739,0,807132713,0,0,[(7,179524272)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-63844763638,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-1492348168,-24489078432,-2527710328,220474181,443101929,0,696602382,0,568779523,[(7,627723086)],[]⟩)
 else (if j < 181 then ⟨0,-19200320792,0,0,429536739,0,963835576,0,0,[(7,261459534)],[]⟩
 else (if j < 182 then ⟨0,-43054100806,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨0,-20990784920,-910246752,151707792,511868318,0,663576110,0,568779523,[(7,778144764)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-3388684930,0,-4163486023,0,368193785,0,1010911025,0,0,[(11,1622698)],[]⟩
 else ⟨-26835994248,0,0,0,368193785,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-5751743530,0,-6588792628,295382325,368193785,0,1154273313,0,0,[],[]⟩
 else (if j < 229 then ⟨-4576941007,-31019836422,-7089447547,295382325,368193785,0,986656985,0,0,[],[]⟩
 else ⟨-2213882406,-102175104915,0,0,368193785,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-4576941007,-31019836422,-5596368309,295382325,368193785,0,896566692,0,0,[(6,501342231)],[]⟩
 else ⟨-1712918584,-23934621121,-2851322177,84229838,411803778,0,904736378,0,0,[(5,113229742)],[]⟩)
 else (if j < 234 then ⟨-1039079883,-54105683755,0,0,368193785,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-3247684650,-27815610688,-4410876697,276075596,387500515,0,741400653,0,568779523,[(6,640630364)],[]⟩
 else ⟨-500734342,-21764216152,-1727363917,79557123,488239343,0,973214495,0,0,[(6,207661839)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-177212144,-37195030091,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-1266175398,-23631718742,-2410068967,175237255,480556001,0,696335752,0,560996669,[(6,843258916)],[]⟩)
 else (if j < 241 then ⟨0,-18844967104,0,0,414316481,0,691767701,0,0,[(6,294889284)],[]⟩
 else (if j < 242 then ⟨0,-28308769390,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨0,-20922399283,-1275925170,159490646,504085464,0,687462622,0,568779523,[(6,299194363)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-5308608883,0,-6635761104,76174849,587401262,0,1112797150,0,0,[(8,24906657)],[]⟩
 else ⟨-17988795399,0,0,0,368193785,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-4245217788,-30044214859,-5516026289,90101277,545302973,0,848370243,0,540607663,[(5,149162595)],[]⟩
 else (if j < 288 then ⟨-3524407571,-77319121853,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-2926222647,-27151196457,-4229707545,72077200,579665249,0,715957671,0,432463200,[(5,270699313)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-2349605047,-42920356068,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-1784201313,-24649760648,-3111353533,76174849,587401262,0,663576110,0,457049092,[(5,328267969)],[]⟩)
 else (if j < 294 then ⟨-1279278133,-30601248717,0,0,368193785,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-2388464859,-25825725826,-3564551194,151707792,511868318,0,702152255,0,568779523,[(10,284504730)],[]⟩
 else ⟨-542890562,-21947926017,-1853415726,67861320,587401262,0,663576110,0,407167922,[(5,347453786)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-542890562,-23823046749,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨-1039279029,-22866487003,-2410027076,129909879,533666232,0,663576110,0,568779523,[(10,323080874)],[]⟩)
 else (if j < 301 then ⟨0,-19216805523,-727192107,72719211,538615556,0,673785088,0,436315264,[(5,395131032)],[]⟩
 else (if j < 302 then ⟨0,-19461570540,0,0,368193785,0,0,0,0,[],[]⟩
 else ⟨0,-20855279946,-1673639505,167363951,496212160,0,663576110,0,568779523,[(10,323080874)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-134919462,0,-21213745859,986656985,0,334070090,986656985,0,0,[],[]⟩
 else ⟨-10943157589,0,0,94796587,0,368193785,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4280912873,-24848496662,-10363631333,501084442,485572543,368193785,1973361618,0,0,[],[]⟩
 else (if j < 344 then ⟨7531215709,-104787799218,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨4863662340,-24186027943,-9904502277,562894647,423762338,368193785,1466319813,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8608446820,-51519141547,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨8434159148,-16801127707,-6072933569,251236435,735420550,368193785,1524355322,0,0,[],[]⟩)
 else (if j < 352 then ⟨9659358444,-33018448763,0,94796587,0,368193785,0,0,0,[],[]⟩
 else (if j < 353 then ⟨9788671383,-14679473883,-4774962509,216576295,770080690,368193785,1357463390,0,0,[],[]⟩
 else ⟨10529430457,-23152226753,0,94796587,0,368193785,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨11074377319,-12127513728,-2949031887,190516942,693645125,368193785,1156868938,0,0,[(4,785465024)],[]⟩
 else ⟨11265818027,-16857727853,0,94796587,0,368193785,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7408121777,-112069782,0,716310159,368193785,986656985,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-12415932730,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨4454040616,0,-23473696817,928343464,58313521,0,986656985,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-7008755498,0,0,94796587,0,368193785,0,0,0,[],[]⟩
 else (if j < 397 then ⟨3715710556,-24437247424,-10857644068,418901040,567755945,368193785,2384790059,0,0,[],[]⟩
 else ⟨6308546176,-88385340683,0,94796587,0,368193785,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4135474452,-24112109092,-10509069754,501084442,485572543,368193785,1698309655,0,0,[(2,72719211)],[]⟩
 else (if j < 404 then ⟨7332282813,-44334126416,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨6278035191,-19940065011,-8100176608,367918238,618738747,368193785,1520110125,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨8348217419,-28957494528,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨8818083030,-15001982143,-5913442828,175325150,811331835,368193785,1455310048,0,0,[],[]⟩)
 else (if j < 412 then ⟨9265531168,-20687245638,0,94796587,0,368193785,0,0,0,[],[]⟩
 else (if j < 413 then ⟨9895408986,-13069732089,-4374412900,185084997,731782185,368178433,1242947622,0,0,[],[]⟩
 else ⟨10089476970,-15320823626,0,94796587,0,368193785,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨10900772684,-8205029588,-1317816358,0,724046172,368193785,881735238,0,0,[(3,1412894615)],[]⟩
 else ⟨10900772684,-11466452003,0,94796587,0,368193785,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6671734206,-112069782,0,716310159,368193785,1026984552,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-8481530639,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨9914797014,-22419495072,-11231984518,227569112,759087873,0,2932109640,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨10976977210,-66591992801,0,94796587,0,0,0,0,0,[],[]⟩
 else ⟨9277401753,-20055877329,-10087223298,282100229,704556756,79898590,2084863981,0,0,[(6,24616285)],[]⟩)
 else (if j < 460 then ⟨6795016405,-35640994055,0,94796587,0,328699495,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6178158670,-19013811920,-8585234070,227569112,759087873,368193785,1525775401,0,0,[(2,931188093)],[]⟩
 else ⟨6817395593,-24819405609,0,147664496,0,368193785,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨7691638720,-16241975335,-7207779103,173037994,813618990,368193785,1315033968,0,0,[(2,1165141835)],[]⟩
 else ⟨7951029034,-17539712034,0,94796587,0,368193785,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨8762324749,-14007204662,-5954241264,149486159,837170826,368193785,1233660117,0,0,[(2,1337137013)],[]⟩
 else (if j < 472 then ⟨8762324749,-13222896277,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨9573620463,-12878475169,-4866387545,202495176,760735261,368193785,1089750122,0,0,[(2,1379437034)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9573620463,-10074587202,0,94796587,0,368193785,0,0,0,[],[]⟩
 else ⟨10384916178,-9569528519,-3474057053,0,986656985,368193785,837292275,0,0,[(2,1908545390)],[]⟩)
 else (if j < 480 then ⟨-27001126663,-2253132966,0,94796587,0,368193785,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6899662499,-1184992364,0,836849642,368193785,1136178377,0,0,[],[]⟩
 else ⟨0,-4535364905,0,0,94796587,368193785,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-16573653432,-9085809265,0,0,0,986656985,0,0,[],[]⟩
 else ⟨1788703036,-44440546945,0,1225151056,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-13677485177,-7698519015,0,0,0,986656985,0,0,[],[]⟩
 else (if j < 520 then ⟨9556604727,-15847624811,0,0,0,194408617,0,0,0,[],[]⟩
 else ⟨0,-10972607050,-6311228765,0,0,0,986656985,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9131462566,-11377226063,0,0,0,263711046,0,0,0,[],[]⟩
 else ⟨0,-8267728922,-4923938515,0,0,0,986656985,0,0,[],[]⟩)
 else (if j < 528 then ⟨7435172528,-8887769471,0,0,0,368193785,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-6058983262,-3790110861,0,0,0,986656985,0,0,[],[]⟩
 else ⟨8246468243,-6818389519,0,0,0,368193785,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-4221200746,-2766374224,0,0,0,986656985,0,0,[],[]⟩
 else ⟨-1322536186,-1997524241,0,0,0,360936889,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-3183012072,-2029986653,0,0,0,986656985,0,0,[],[]⟩
 else (if j < 540 then ⟨-13225382103,-736387571,0,0,0,368193785,0,0,0,[],[]⟩
 else ⟨0,-2446624502,-1293599082,0,0,0,986656985,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-2287695312,0,0,0,368193785,0,0,0,[],[]⟩
 else ⟨580049667,-47630191788,0,1358052925,996754373,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-12941097607,-8079552898,0,0,0,986656985,0,0,[],[]⟩
 else (if j < 580 then ⟨12252269857,-12640802341,0,33679290,932365863,0,0,0,0,[],[]⟩
 else ⟨0,-10236219479,-6692262648,0,0,0,986656985,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10149969482,-9013985502,0,49346437,477488670,190887144,0,0,0,[],[]⟩
 else ⟨0,-7531341352,-5304972398,0,0,0,986656985,0,0,[],[]⟩)
 else (if j < 588 then ⟨6919316022,-6422622773,0,0,367509853,368193785,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-5322595692,-4093526445,0,0,0,986656985,0,0,[],[]⟩
 else ⟨7918975950,-4159432778,0,0,162654623,360345276,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-3484813175,-3357138874,0,0,0,986656985,0,0,[],[]⟩
 else ⟨8541907451,-2390940304,0,0,0,368193785,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2446624502,-2620751303,0,0,0,986656985,0,0,[],[]⟩
 else (if j < 600 then ⟨-6147940347,-2399914570,0,0,550697473,368193785,0,0,0,[],[]⟩
 else ⟨0,-1710236931,-1884363732,0,0,0,986656985,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-498925781,0,0,0,368193785,0,0,0,[],[]⟩
 else ⟨12973890599,-14902742448,0,81539485,0,0,0,0,0,[],[⟨1,2,122,27501082⟩,⟨2,1,286,510148917⟩]⟩)
 else (if j < 641 then ⟨0,-9647254818,-7073296531,0,0,0,986656985,0,0,[],[]⟩
 else (if j < 644 then ⟨14880569355,-10319601854,0,0,0,0,0,0,0,[],[⟨1,2,122,142421872⟩,⟨3,1,435,296512771⟩]⟩
 else ⟨0,-6915652709,-5686006281,0,0,0,986656985,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨14526894281,-8255681484,0,0,0,88672798,0,0,0,[],[⟨2,1,286,471643693⟩]⟩
 else ⟨0,-4586208121,-4684291095,0,0,0,986656985,0,0,[],[]⟩)
 else (if j < 652 then ⟨8168765258,-6025202823,0,0,0,368193785,0,0,0,[],[⟨2,1,286,318003343⟩]⟩
 else (if j < 653 then ⟨0,-2748425604,-3947903524,0,0,0,986656985,0,0,[],[]⟩
 else ⟨9310202719,-6085644156,0,0,0,363465832,0,0,0,[],[⟨2,1,286,390226967⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1851961490,-3211515953,0,0,0,986656985,0,0,[],[]⟩
 else ⟨-1841355124,-2251875259,0,0,0,368193785,0,0,0,[],[⟨2,1,286,263012127⟩]⟩)
 else (if j < 661 then ⟨0,-1115573919,-2475128383,0,0,0,986656985,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-5497333871,0,0,0,368193785,0,0,0,[],[⟨2,1,286,492122639⟩]⟩
 else ⟨14146863142,-10319601854,0,0,560316492,0,0,0,0,[],[⟨1,1,162,471643693⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨14994391372,-8992462428,0,0,706442631,0,0,0,0,[],[⟨1,1,162,399195648⟩]⟩
 else ⟨16273836512,-5877163513,0,0,213787456,0,0,0,0,[],[⟨1,1,162,765739796⟩]⟩)
 else (if j < 717 then ⟨8548859287,-3620401456,0,0,0,368193785,0,0,0,[],[⟨1,1,162,519332424⟩]⟩
 else (if j < 721 then ⟨8321490153,-5363750424,0,0,795354062,368193785,0,0,0,[],[]⟩
 else ⟨0,-7944688703,0,123057892,997607269,368193785,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨12042939230,-15281892303,0,66883273,0,0,0,0,0,[],[⟨1,2,186,1367669376⟩]⟩
 else (if j < 769 then ⟨12622149019,-14413264959,0,124367804,0,0,0,0,0,[],[⟨1,2,186,1374109364⟩]⟩
 else ⟨14003612029,-10670242692,0,0,0,0,0,0,0,[],[⟨1,2,186,1409045575⟩]⟩))
 else (if j < 777 then ⟨13845920341,-9578173089,0,0,0,0,0,0,0,[],[⟨1,2,186,1473434085⟩]⟩
 else (if j < 781 then ⟨10597809397,-9883314254,0,0,0,194839502,0,0,0,[],[⟨1,2,186,1442783863⟩]⟩
 else ⟨0,-10669630323,0,0,0,192091480,0,0,0,[],[⟨1,2,186,1644090800⟩]⟩))))))))

def p30_e34 : Book := ⟨30,true,false,-122696577579,-221127231235,0,4501132626,14873867374,279850000000,368193785,94796587,⟨132,21,13,1,0,2,0,0⟩,p30_e34Rates⟩
def p30_e34Root : RootRates := ⟨0,0,88⟩

theorem p30_e34_upper : weightedUpper p30_e34 = -40445082715 := by decide +kernel

theorem p30_e34_private : PrivOK p30_e34 := by
  have a : groups.all (fun p => (p30_e34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p30_e34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p30_e34Test0 : p30_e34Keys0.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p30_e34Test2 : p30_e34Keys2.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p30_e34Test4 : p30_e34Keys4.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p30_e34Test6 : p30_e34Keys6.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p30_e34Test8 : p30_e34Keys8.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p30_e34Test10 : p30_e34Keys10.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p30_e34Test12 : p30_e34Keys12.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p30_e34Test14 : p30_e34Keys14.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p30_e34Test16 : p30_e34Keys16.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p30_e34Test18 : p30_e34Keys18.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p30_e34Test20 : p30_e34Keys20.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p30_e34Test22 : p30_e34Keys22.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p30_e34Test24 : p30_e34Keys24.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p30_e34Test26 : p30_e34Keys26.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p30_e34Test28 : p30_e34Keys28.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p30_e34Test30 : p30_e34Keys30.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p30_e34Test32 : p30_e34Keys32.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p30_e34Test34 : p30_e34Keys34.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p30_e34Test36 : p30_e34Keys36.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p30_e34Test38 : p30_e34Keys38.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p30_e34Test40 : p30_e34Keys40.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p30_e34Test42 : p30_e34Keys42.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p30_e34Test44 : p30_e34Keys44.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p30_e34Test46 : p30_e34Keys46.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p30_e34Test48 : p30_e34Keys48.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p30_e34Test50 : p30_e34Keys50.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p30_e34Test52 : p30_e34Keys52.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p30_e34Test54 : p30_e34Keys54.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p30_e34Test56 : p30_e34Keys56.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p30_e34Test58 : p30_e34Keys58.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p30_e34Test60 : p30_e34Keys60.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p30_e34Test62 : p30_e34Keys62.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p30_e34Test64 : p30_e34Keys64.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p30_e34Test66 : p30_e34Keys66.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p30_e34Test68 : p30_e34Keys68.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p30_e34Test70 : p30_e34Keys70.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p30_e34Test72 : p30_e34Keys72.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p30_e34Test74 : p30_e34Keys74.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p30_e34Test76 : p30_e34Keys76.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p30_e34Test78 : p30_e34Keys78.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p30_e34Test80 : p30_e34Keys80.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p30_e34Test82 : p30_e34Keys82.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p30_e34Test84 : p30_e34Keys84.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p30_e34Test86 : p30_e34Keys86.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p30_e34Test88 : p30_e34Keys88.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p30_e34Test90 : p30_e34Keys90.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p30_e34Test92 : p30_e34Keys92.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p30_e34Test94 : p30_e34Keys94.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p30_e34Test96 : p30_e34Keys96.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p30_e34Test98 : p30_e34Keys98.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p30_e34Test100 : p30_e34Keys100.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p30_e34Test102 : p30_e34Keys102.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p30_e34Test104 : p30_e34Keys104.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p30_e34Test106 : p30_e34Keys106.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p30_e34Test108 : p30_e34Keys108.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p30_e34Test110 : p30_e34Keys110.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p30_e34Test112 : p30_e34Keys112.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p30_e34Test114 : p30_e34Keys114.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p30_e34Test116 : p30_e34Keys116.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p30_e34Test118 : p30_e34Keys118.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p30_e34Test120 : p30_e34Keys120.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p30_e34Test122 : p30_e34Keys122.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p30_e34Test124 : p30_e34Keys124.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p30_e34Test126 : p30_e34Keys126.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p30_e34Test128 : p30_e34Keys128.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p30_e34Test130 : p30_e34Keys130.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p30_e34Test132 : p30_e34Keys132.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p30_e34Test134 : p30_e34Keys134.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p30_e34Test136 : p30_e34Keys136.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p30_e34Test138 : p30_e34Keys138.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p30_e34Test140 : p30_e34Keys140.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p30_e34Test142 : p30_e34Keys142.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p30_e34Test144 : p30_e34Keys144.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p30_e34Test146 : p30_e34Keys146.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p30_e34Test148 : p30_e34Keys148.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p30_e34Test150 : p30_e34Keys150.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p30_e34Test152 : p30_e34Keys152.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p30_e34Test154 : p30_e34Keys154.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p30_e34Test156 : p30_e34Keys156.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p30_e34Test158 : p30_e34Keys158.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel
private def p30_e34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p30_e34Test160 : p30_e34Keys160.all (middleTest p30_e34 p30_e34Root) = true := by decide +kernel

theorem p30_e34_checked : MiddleChecked p30_e34 p30_e34Root := by
  apply middle_of_test
  rw [show groups = p30_e34Keys0 ++ p30_e34Keys2 ++ p30_e34Keys4 ++ p30_e34Keys6 ++ p30_e34Keys8 ++ p30_e34Keys10 ++ p30_e34Keys12 ++ p30_e34Keys14 ++ p30_e34Keys16 ++ p30_e34Keys18 ++ p30_e34Keys20 ++ p30_e34Keys22 ++ p30_e34Keys24 ++ p30_e34Keys26 ++ p30_e34Keys28 ++ p30_e34Keys30 ++ p30_e34Keys32 ++ p30_e34Keys34 ++ p30_e34Keys36 ++ p30_e34Keys38 ++ p30_e34Keys40 ++ p30_e34Keys42 ++ p30_e34Keys44 ++ p30_e34Keys46 ++ p30_e34Keys48 ++ p30_e34Keys50 ++ p30_e34Keys52 ++ p30_e34Keys54 ++ p30_e34Keys56 ++ p30_e34Keys58 ++ p30_e34Keys60 ++ p30_e34Keys62 ++ p30_e34Keys64 ++ p30_e34Keys66 ++ p30_e34Keys68 ++ p30_e34Keys70 ++ p30_e34Keys72 ++ p30_e34Keys74 ++ p30_e34Keys76 ++ p30_e34Keys78 ++ p30_e34Keys80 ++ p30_e34Keys82 ++ p30_e34Keys84 ++ p30_e34Keys86 ++ p30_e34Keys88 ++ p30_e34Keys90 ++ p30_e34Keys92 ++ p30_e34Keys94 ++ p30_e34Keys96 ++ p30_e34Keys98 ++ p30_e34Keys100 ++ p30_e34Keys102 ++ p30_e34Keys104 ++ p30_e34Keys106 ++ p30_e34Keys108 ++ p30_e34Keys110 ++ p30_e34Keys112 ++ p30_e34Keys114 ++ p30_e34Keys116 ++ p30_e34Keys118 ++ p30_e34Keys120 ++ p30_e34Keys122 ++ p30_e34Keys124 ++ p30_e34Keys126 ++ p30_e34Keys128 ++ p30_e34Keys130 ++ p30_e34Keys132 ++ p30_e34Keys134 ++ p30_e34Keys136 ++ p30_e34Keys138 ++ p30_e34Keys140 ++ p30_e34Keys142 ++ p30_e34Keys144 ++ p30_e34Keys146 ++ p30_e34Keys148 ++ p30_e34Keys150 ++ p30_e34Keys152 ++ p30_e34Keys154 ++ p30_e34Keys156 ++ p30_e34Keys158 ++ p30_e34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p30_e34Test0, p30_e34Test2, p30_e34Test4, p30_e34Test6, p30_e34Test8, p30_e34Test10, p30_e34Test12, p30_e34Test14, p30_e34Test16, p30_e34Test18, p30_e34Test20, p30_e34Test22, p30_e34Test24, p30_e34Test26, p30_e34Test28, p30_e34Test30, p30_e34Test32, p30_e34Test34, p30_e34Test36, p30_e34Test38, p30_e34Test40, p30_e34Test42, p30_e34Test44, p30_e34Test46, p30_e34Test48, p30_e34Test50, p30_e34Test52, p30_e34Test54, p30_e34Test56, p30_e34Test58, p30_e34Test60, p30_e34Test62, p30_e34Test64, p30_e34Test66, p30_e34Test68, p30_e34Test70, p30_e34Test72, p30_e34Test74, p30_e34Test76, p30_e34Test78, p30_e34Test80, p30_e34Test82, p30_e34Test84, p30_e34Test86, p30_e34Test88, p30_e34Test90, p30_e34Test92, p30_e34Test94, p30_e34Test96, p30_e34Test98, p30_e34Test100, p30_e34Test102, p30_e34Test104, p30_e34Test106, p30_e34Test108, p30_e34Test110, p30_e34Test112, p30_e34Test114, p30_e34Test116, p30_e34Test118, p30_e34Test120, p30_e34Test122, p30_e34Test124, p30_e34Test126, p30_e34Test128, p30_e34Test130, p30_e34Test132, p30_e34Test134, p30_e34Test136, p30_e34Test138, p30_e34Test140, p30_e34Test142, p30_e34Test144, p30_e34Test146, p30_e34Test148, p30_e34Test150, p30_e34Test152, p30_e34Test154, p30_e34Test156, p30_e34Test158, p30_e34Test160]

end Erdos151.Order67.Master
