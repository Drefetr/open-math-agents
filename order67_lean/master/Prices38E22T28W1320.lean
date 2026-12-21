import order67_lean.master.Width38

/-! Integer prices for H = 38 at 22 ≤ E ≤ 28. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p38_e22T28W1320Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,26377945198,0,108719365128,0,0,[(4,65271338461)],[]⟩
 else ⟨0,0,0,0,26377945198,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,26377945198,0,43156926542,275048461734,0,[(10,130833777048)],[]⟩
 else (if j < 57 then ⟨0,0,-86896053335,0,26377945198,0,173990703589,0,0,[],[]⟩
 else ⟨0,0,0,0,26377945198,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-52755890395,0,26377945198,0,100058707849,0,0,[(9,82007087995)],[]⟩
 else ⟨0,-10380546143808,0,0,26377945198,0,86962252308,0,0,[(3,87028451281)],[]⟩)
 else (if j < 62 then ⟨0,-10275034363017,0,0,26377945198,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10380546143808,0,0,26377945198,0,33406269342,231970599486,0,[(9,140584434248)],[]⟩
 else ⟨-52755890395,0,-434877460513,0,26377945198,0,173990703589,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-52755890395,0,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨-52755890395,0,-105511780790,0,26377945198,0,167890480963,0,0,[(11,40258025016)],[]⟩)
 else (if j < 117 then ⟨0,-11436069849200,-86896053335,0,26377945198,0,173990703589,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-11436069849200,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-11436069849200,-52755890395,0,26377945198,0,84798302745,0,0,[(8,92257973995)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10327790253413,0,0,26377945198,0,150255671422,0,0,[(11,23735032168)],[]⟩
 else ⟨0,-10275034363017,0,0,26377945198,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10327790253413,0,0,26377945198,0,27666061886,137307824883,0,[(8,146324641703)],[]⟩
 else (if j < 169 then ⟨-105511780790,0,-782858867692,0,26377945198,0,446034596432,0,0,[],[]⟩
 else ⟨-105511780790,0,0,0,26377945198,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-105511780790,0,-158267671185,0,26377945198,0,261373167673,0,0,[(9,16401417599)],[]⟩
 else ⟨-52755890395,-12597105335382,-434877460513,0,26377945198,0,173990703589,0,0,[],[]⟩)
 else (if j < 174 then ⟨-52755890395,-12597105335382,0,0,26377945198,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-52755890395,-12597105335382,-105511780790,0,26377945198,0,144421487942,0,0,[(11,40258025016)],[]⟩
 else ⟨0,-11436069849200,-86896053335,0,26377945198,0,173990703589,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-11436069849200,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-11436069849200,-52755890395,0,26377945198,0,64021856911,31718134793,0,[(7,109968846679)],[]⟩)
 else (if j < 181 then ⟨0,-10275034363017,0,0,26377945198,0,150255671422,0,0,[(11,23735032168)],[]⟩
 else (if j < 182 then ⟨0,-10275034363017,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-10275034363017,0,0,26377945198,0,26377945198,0,0,[(7,147612758392)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-158267671185,0,-1130840274871,0,26377945198,0,173990703589,0,0,[],[]⟩
 else ⟨-158267671185,0,0,0,26377945198,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-158267671185,0,-211023561580,0,26377945198,0,428028903889,147612758392,0,[],[]⟩
 else (if j < 229 then ⟨-105511780790,-13177623078473,-782858867692,0,26377945198,0,386253852019,0,0,[],[]⟩
 else ⟨-105511780790,-13177623078473,0,0,26377945198,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-105511780790,-13177623078473,-158267671185,0,26377945198,0,265364133931,0,0,[(9,16401417599)],[]⟩
 else ⟨-52755890395,-12597105335382,-434877460513,0,26377945198,0,173990703589,0,0,[],[]⟩)
 else (if j < 234 then ⟨-52755890395,-12597105335382,0,0,26377945198,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-52755890395,-12597105335382,-105511780790,0,26377945198,0,124242794586,0,0,[(7,63262610739)],[]⟩
 else ⟨0,-11436069849200,-86896053335,0,26377945198,0,173990703589,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-11436069849200,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-11436069849200,-52755890395,0,26377945198,0,47066856202,23479292362,0,[(6,126923847387)],[]⟩)
 else (if j < 241 then ⟨0,-10275034363017,0,0,26377945198,0,173990703589,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-10275034363017,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-10275034363017,0,0,26377945198,0,26377945198,0,0,[(6,172214884790)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-211023561580,0,-1478821682049,0,26377945198,0,572207031514,0,0,[],[]⟩
 else ⟨-211023561580,0,0,0,26377945198,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-158267671185,-13758140821564,-1130840274871,0,26377945198,0,407246970086,0,0,[],[]⟩
 else (if j < 288 then ⟨-158267671185,-13758140821564,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨-105511780790,-13177623078473,-782858867692,0,26377945198,0,274508194112,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-105511780790,-13177623078473,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨-52755890395,-12597105335382,-434877460513,0,26377945198,0,173990703589,0,0,[],[]⟩)
 else (if j < 294 then ⟨-52755890395,-12597105335382,0,0,26377945198,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-52755890395,-12597105335382,-105511780790,0,26377945198,0,88377395220,413294808517,0,[(10,85613308369)],[]⟩
 else ⟨0,-11436069849200,-86896053335,0,26377945198,0,173990703589,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-11436069849200,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-11436069849200,-52755890395,0,26377945198,0,26377945198,738063791959,0,[(10,147612758392)],[]⟩)
 else (if j < 301 then ⟨0,-10365932006859,0,0,26377945198,0,108719365128,0,0,[(4,65271338461)],[]⟩
 else (if j < 302 then ⟨0,-10365932006859,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨0,-10365932006859,0,0,26377945198,0,26377945198,442838275175,0,[(10,147612758392)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4482514005665,0,-2692792276176,72454818652,0,0,443217325330,0,0,[],[]⟩
 else ⟨-1138897768035,0,0,26377945198,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4826605264614,-9954058392446,-1620550582865,36037897583,71814308325,0,173990703589,0,0,[],[]⟩
 else (if j < 344 then ⟨-1461551494687,-3021539439965,0,26377945198,0,0,0,0,0,[],[]⟩
 else ⟨4840399800938,-8490441911475,-614146680673,0,143890103491,20454033421,271676076301,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-1976739030888,-3414150130234,0,74714009944,0,0,0,0,0,[],[]⟩
 else ⟨4798373102908,-7819659177332,-313841244239,0,148108690855,26377945198,173842658260,0,0,[(9,148045330)],[]⟩)
 else (if j < 352 then ⟨9896829650701,-15824960752303,0,45448821921,0,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨4851128993303,-7341694149630,-261085353844,0,173990703589,26377945198,26377945198,0,0,[(2,76241140541),(3,71371617851)],[]⟩
 else ⟨10064010801437,-10296262357962,0,26377945198,0,0,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨4903884883698,-6522869824676,-208329463449,0,173990703589,26377945198,26377945198,0,0,[(4,146016984441),(11,1595773951)],[]⟩
 else ⟨10275034363017,-5637501163418,0,0,26377945198,0,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5779523395465,-155573573054,0,173990703589,26377945198,26377945198,0,0,[(4,173123544369)],[]⟩
 else (if j < 392 then ⟨0,-4618115013713,0,26377945198,0,26377945198,0,0,0,[],[]⟩
 else ⟨4429758115270,0,-3040773683355,72454818652,0,0,853392871604,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨1409550430320,0,0,26377945198,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4765693103714,-10709563762380,-1984844531055,37057431396,70794774512,0,568220357347,0,0,[],[]⟩
 else ⟨569592887079,-10539415561655,0,334777967727,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5114908445279,-9223517537520,-1043944221536,0,143890103491,0,413039510169,0,0,[],[]⟩
 else (if j < 404 then ⟨9791317869911,-24001266885040,0,45448821921,0,0,0,0,0,[],[]⟩
 else ⟨4745617212513,-8552734803377,-590451033567,0,143890103491,26377945198,251408945828,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨9844073760306,-14179383255647,0,45448821921,0,0,0,0,0,[],[]⟩
 else ⟨4798373102908,-7881952069234,-313841244239,0,154032602632,26377945198,144123219408,0,0,[(2,25988601019),(5,3878883163)],[]⟩)
 else (if j < 412 then ⟨9536451897486,-9467362550382,0,26377945198,0,26377945198,0,0,0,[],[]⟩
 else (if j < 413 then ⟨4851128993303,-7341694149630,-261085353844,0,173990703589,26377945198,26639977789,0,0,[(2,75455042767),(3,71895683034)],[]⟩
 else ⟨9589207787881,-6547986434163,0,26377945198,0,26377945198,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨4903884883698,-6537771422366,-208329463449,0,173990703589,26377945198,35340573091,0,0,[(3,176515218685)],[]⟩
 else ⟨10275034363017,-3091448047103,0,0,26377945198,0,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5916535342371,-155573573054,0,173990703589,26377945198,41647854129,0,0,[(3,182528180058)],[]⟩
 else (if j < 452 then ⟨0,-2194143906187,0,0,26377945198,26377945198,0,0,0,[],[]⟩
 else ⟨4429758115270,-12488885224838,-3036695548102,72454818652,1019533813,0,868423933752,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨2832421251722,-9043721922888,0,233470273872,31540233387,0,0,0,0,[],[]⟩
 else ⟨5062152554884,-10049060772576,-1536077219047,0,71814308325,0,384265498356,0,0,[],[]⟩)
 else (if j < 460 then ⟨9105491294775,-21342034475649,0,71826767119,0,26377945198,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5114908445279,-9501490835840,-1043944221536,0,173990703589,0,465058320753,0,0,[],[]⟩
 else ⟨9158247185170,-12867926398161,0,71826767119,0,26377945198,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨4745617212513,-8800284931344,-590451033567,0,172971169776,26377945198,257636246262,0,0,[],[]⟩
 else ⟨9483696007091,-8137281784048,0,26377945198,0,26377945198,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨4798373102908,-8056518474584,-313841244239,0,173990703589,26377945198,138304894664,0,0,[(2,35685808925)],[]⟩
 else (if j < 472 then ⟨9536451897486,-5613024177254,0,26377945198,0,26377945198,0,0,0,[],[]⟩
 else ⟨4851128993303,-7341694149630,-261085353844,0,173990703589,26377945198,26377945198,0,0,[(2,183298567317)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10222278472622,-3110343489868,0,0,26377945198,0,0,0,0,[],[]⟩
 else ⟨4903884883698,-6544516749549,-208329463449,0,172971169776,26377945198,101782912065,0,0,[(2,231793531884)],[]⟩)
 else (if j < 480 then ⟨9747475459066,-2019520243761,0,0,26377945198,26377945198,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6143779451976,-155573573054,0,173990703589,26377945198,26377945198,0,0,[(2,201337451434)],[]⟩
 else ⟨0,-1135023726105,0,0,26377945198,26377945198,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10978844940888,-2171315859527,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨-6696783234171,-53913757255092,0,2093272487332,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10277936136282,-1823334452348,0,0,0,173990703589,0,0,[],[]⟩
 else (if j < 520 then ⟨9738561979516,-11342716481545,0,45448821921,0,0,0,0,0,[],[]⟩
 else ⟨0,-9577027331677,-1475353045170,0,0,0,173990703589,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9791317869911,-7447319305572,0,45448821921,0,0,0,0,0,[],[]⟩
 else ⟨0,-8876118527072,-1127371637991,0,0,0,173990703589,0,0,[],[]⟩)
 else (if j < 528 then ⟨10116766691832,-4497054194473,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8175209722466,-779390230812,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨9641963678276,-3167218640934,0,0,0,26377945198,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7474300917861,-431408823634,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨9694719568671,-2132611719157,0,0,0,26377945198,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6773392113255,-208329463449,0,0,0,173990703589,0,0,[],[]⟩
 else (if j < 540 then ⟨4519320441115,-344436966130,0,0,0,26377945198,0,0,0,[],[]⟩
 else ⟨0,-6160000000000,-155573573054,0,0,0,173990703589,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-375743007635,0,0,0,26377945198,0,0,0,[],[]⟩
 else ⟨-19891904607696,-93733903584816,0,3742662659023,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10506811499988,-1823334452348,0,0,0,173990703589,0,0,[],[]⟩
 else (if j < 580 then ⟨6139218527154,-15097893046847,0,495366753466,0,0,0,0,0,[],[]⟩
 else ⟨0,-9805902695383,-1475353045170,0,0,0,173990703589,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9101057433257,-2690396213226,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9104993890778,-1127371637991,0,0,0,173990703589,0,0,[],[]⟩)
 else (if j < 588 then ⟨8919320537426,-2019613479083,0,0,0,26377945198,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8404085086172,-779390230812,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨9641963678276,-1623958835086,0,0,0,26377945198,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7703176281567,-431408823634,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨9687983400966,-1008082851711,0,1684041926,0,26377945198,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7002267476961,-208329463449,0,0,0,173990703589,0,0,[],[]⟩
 else (if j < 600 then ⟨9747475459066,-590505134875,0,0,268874622240,26377945198,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-155573573054,0,0,0,173990703589,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-189767837301,0,0,240724456518,26377945198,0,0,0,[],[]⟩
 else ⟨9206377147318,-8678399976768,0,237837521723,0,0,0,0,0,[],[⟨1,2,122,167820794369⟩]⟩)
 else (if j < 641 then ⟨0,-10034778059089,-1475353045170,0,0,0,173990703589,0,0,[],[]⟩
 else (if j < 644 then ⟨10542966704811,-4050814007414,0,75956577026,0,0,0,0,0,[],[⟨1,2,122,165951812624⟩]⟩
 else ⟨0,-9333869254483,-1127371637991,0,0,0,173990703589,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10987182097356,-1653514002014,0,0,0,0,0,0,0,[],[⟨1,2,122,178832709821⟩]⟩
 else ⟨0,-8632960449878,-779390230812,0,0,0,173990703589,0,0,[],[]⟩)
 else (if j < 652 then ⟨11045662164072,-983014428920,0,0,0,0,0,0,0,[],[⟨1,2,122,163835738153⟩]⟩
 else (if j < 653 then ⟨0,-7932051645273,-431408823634,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨10457570439493,-356806615606,0,1596790325,0,3054124211,0,0,0,[],[⟨1,2,122,147311704381⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7231142840667,-208329463449,0,0,0,173990703589,0,0,[],[]⟩
 else ⟨10300244783382,264736001559,0,0,0,0,0,0,0,[],[⟨1,2,122,174324983945⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-155573573054,0,0,0,173990703589,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-501251921891,0,12467943465,0,22421417901,0,0,0,[],[⟨2,1,286,132316942212⟩]⟩
 else ⟨11225046287619,-3059092101940,0,0,0,0,0,0,0,[],[⟨1,2,156,290258871546⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11277802178014,-2322070972364,0,0,0,0,0,0,0,[],[⟨1,2,156,290258871546⟩]⟩
 else ⟨10750040325318,-1741553229273,0,0,0,0,0,0,0,[],[⟨1,1,162,290258871546⟩]⟩)
 else (if j < 717 then ⟨10878758640942,-1753399511459,0,6272050530,0,0,0,0,0,[],[⟨1,1,162,347056235749⟩]⟩
 else (if j < 721 then ⟨10036240923256,-2088246433199,0,64872589457,255601942188,0,0,0,0,[],[⟨1,1,162,94644816026⟩]⟩
 else ⟨0,-1224153484605,0,31146445951,277228623770,0,0,0,0,[],[⟨1,1,162,58162743301⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3504163092404,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10466273059993,-3186510081330,0,7450798845,0,0,0,0,0,[],[⟨1,2,186,375961363632⟩]⟩
 else ⟨10280921197365,-3220020409994,0,39800933109,0,0,0,0,0,[],[⟨1,2,186,365614703085⟩]⟩))
 else (if j < 777 then ⟨10073379200968,-3362561509838,0,71614203533,0,0,0,0,0,[],[⟨1,2,186,368510564788⟩]⟩
 else (if j < 781 then ⟨8593092240811,-3473958280220,0,113418148040,0,0,0,0,0,[],[⟨1,2,186,375961363632⟩]⟩
 else ⟨0,-3109401746320,0,117391104575,0,2953422722,0,0,0,[],[⟨1,2,186,347500979581⟩]⟩))))))))

def p38_e22T28W1320 : Book := ⟨38,true,false,98441554574198,-127520632887944,19334239173952,772203954898,4604507362052,-45659800329319,26377945198,26377945198,⟨73,16,8,0,0,0,0,15⟩,p38_e22T28W1320Rates⟩
def p38_e22T28W1320Root : AcrossRates := ⟨0,0,-281911428356,517821733548,-3163553836924,3163553836924,1,28⟩
def p38_e22T28W1320Exterior : FrontRates := ⟨20000000000,3163553836924,0,13369709830667⟩

theorem p38_e22T28W1320_upper : weightedUpper p38_e22T28W1320 = -8644119724483 := by decide +kernel

theorem p38_e22T28W1320_private : PrivOK p38_e22T28W1320 := by
  have a : groups.all (fun p => (p38_e22T28W1320.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_e22T28W1320Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_e22T28W1320Test0 : p38_e22T28W1320Keys0.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_e22T28W1320Test2 : p38_e22T28W1320Keys2.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_e22T28W1320Test4 : p38_e22T28W1320Keys4.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_e22T28W1320Test6 : p38_e22T28W1320Keys6.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_e22T28W1320Test8 : p38_e22T28W1320Keys8.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_e22T28W1320Test10 : p38_e22T28W1320Keys10.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_e22T28W1320Test12 : p38_e22T28W1320Keys12.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_e22T28W1320Test14 : p38_e22T28W1320Keys14.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_e22T28W1320Test16 : p38_e22T28W1320Keys16.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_e22T28W1320Test18 : p38_e22T28W1320Keys18.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_e22T28W1320Test20 : p38_e22T28W1320Keys20.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_e22T28W1320Test22 : p38_e22T28W1320Keys22.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_e22T28W1320Test24 : p38_e22T28W1320Keys24.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_e22T28W1320Test26 : p38_e22T28W1320Keys26.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_e22T28W1320Test28 : p38_e22T28W1320Keys28.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_e22T28W1320Test30 : p38_e22T28W1320Keys30.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_e22T28W1320Test32 : p38_e22T28W1320Keys32.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_e22T28W1320Test34 : p38_e22T28W1320Keys34.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_e22T28W1320Test36 : p38_e22T28W1320Keys36.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_e22T28W1320Test38 : p38_e22T28W1320Keys38.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_e22T28W1320Test40 : p38_e22T28W1320Keys40.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_e22T28W1320Test42 : p38_e22T28W1320Keys42.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_e22T28W1320Test44 : p38_e22T28W1320Keys44.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_e22T28W1320Test46 : p38_e22T28W1320Keys46.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_e22T28W1320Test48 : p38_e22T28W1320Keys48.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_e22T28W1320Test50 : p38_e22T28W1320Keys50.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_e22T28W1320Test52 : p38_e22T28W1320Keys52.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_e22T28W1320Test54 : p38_e22T28W1320Keys54.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_e22T28W1320Test56 : p38_e22T28W1320Keys56.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_e22T28W1320Test58 : p38_e22T28W1320Keys58.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_e22T28W1320Test60 : p38_e22T28W1320Keys60.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_e22T28W1320Test62 : p38_e22T28W1320Keys62.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_e22T28W1320Test64 : p38_e22T28W1320Keys64.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_e22T28W1320Test66 : p38_e22T28W1320Keys66.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_e22T28W1320Test68 : p38_e22T28W1320Keys68.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_e22T28W1320Test70 : p38_e22T28W1320Keys70.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_e22T28W1320Test72 : p38_e22T28W1320Keys72.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_e22T28W1320Test74 : p38_e22T28W1320Keys74.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_e22T28W1320Test76 : p38_e22T28W1320Keys76.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_e22T28W1320Test78 : p38_e22T28W1320Keys78.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_e22T28W1320Test80 : p38_e22T28W1320Keys80.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_e22T28W1320Test82 : p38_e22T28W1320Keys82.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_e22T28W1320Test84 : p38_e22T28W1320Keys84.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_e22T28W1320Test86 : p38_e22T28W1320Keys86.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_e22T28W1320Test88 : p38_e22T28W1320Keys88.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_e22T28W1320Test90 : p38_e22T28W1320Keys90.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_e22T28W1320Test92 : p38_e22T28W1320Keys92.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_e22T28W1320Test94 : p38_e22T28W1320Keys94.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_e22T28W1320Test96 : p38_e22T28W1320Keys96.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_e22T28W1320Test98 : p38_e22T28W1320Keys98.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_e22T28W1320Test100 : p38_e22T28W1320Keys100.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_e22T28W1320Test102 : p38_e22T28W1320Keys102.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_e22T28W1320Test104 : p38_e22T28W1320Keys104.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_e22T28W1320Test106 : p38_e22T28W1320Keys106.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_e22T28W1320Test108 : p38_e22T28W1320Keys108.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_e22T28W1320Test110 : p38_e22T28W1320Keys110.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_e22T28W1320Test112 : p38_e22T28W1320Keys112.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_e22T28W1320Test114 : p38_e22T28W1320Keys114.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_e22T28W1320Test116 : p38_e22T28W1320Keys116.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_e22T28W1320Test118 : p38_e22T28W1320Keys118.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_e22T28W1320Test120 : p38_e22T28W1320Keys120.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_e22T28W1320Test122 : p38_e22T28W1320Keys122.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_e22T28W1320Test124 : p38_e22T28W1320Keys124.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_e22T28W1320Test126 : p38_e22T28W1320Keys126.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_e22T28W1320Test128 : p38_e22T28W1320Keys128.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_e22T28W1320Test130 : p38_e22T28W1320Keys130.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_e22T28W1320Test132 : p38_e22T28W1320Keys132.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_e22T28W1320Test134 : p38_e22T28W1320Keys134.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_e22T28W1320Test136 : p38_e22T28W1320Keys136.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_e22T28W1320Test138 : p38_e22T28W1320Keys138.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_e22T28W1320Test140 : p38_e22T28W1320Keys140.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_e22T28W1320Test142 : p38_e22T28W1320Keys142.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_e22T28W1320Test144 : p38_e22T28W1320Keys144.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_e22T28W1320Test146 : p38_e22T28W1320Keys146.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_e22T28W1320Test148 : p38_e22T28W1320Keys148.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_e22T28W1320Test150 : p38_e22T28W1320Keys150.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_e22T28W1320Test152 : p38_e22T28W1320Keys152.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_e22T28W1320Test154 : p38_e22T28W1320Keys154.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_e22T28W1320Test156 : p38_e22T28W1320Keys156.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_e22T28W1320Test158 : p38_e22T28W1320Keys158.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel
private def p38_e22T28W1320Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_e22T28W1320Test160 : p38_e22T28W1320Keys160.all (width38Test p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000) = true := by decide +kernel

theorem p38_e22T28W1320_checked : Width38Checked p38_e22T28W1320 p38_e22T28W1320Root p38_e22T28W1320Exterior 1320 700000000000 := by
  apply width38_of_test
  rw [show groups = p38_e22T28W1320Keys0 ++ p38_e22T28W1320Keys2 ++ p38_e22T28W1320Keys4 ++ p38_e22T28W1320Keys6 ++ p38_e22T28W1320Keys8 ++ p38_e22T28W1320Keys10 ++ p38_e22T28W1320Keys12 ++ p38_e22T28W1320Keys14 ++ p38_e22T28W1320Keys16 ++ p38_e22T28W1320Keys18 ++ p38_e22T28W1320Keys20 ++ p38_e22T28W1320Keys22 ++ p38_e22T28W1320Keys24 ++ p38_e22T28W1320Keys26 ++ p38_e22T28W1320Keys28 ++ p38_e22T28W1320Keys30 ++ p38_e22T28W1320Keys32 ++ p38_e22T28W1320Keys34 ++ p38_e22T28W1320Keys36 ++ p38_e22T28W1320Keys38 ++ p38_e22T28W1320Keys40 ++ p38_e22T28W1320Keys42 ++ p38_e22T28W1320Keys44 ++ p38_e22T28W1320Keys46 ++ p38_e22T28W1320Keys48 ++ p38_e22T28W1320Keys50 ++ p38_e22T28W1320Keys52 ++ p38_e22T28W1320Keys54 ++ p38_e22T28W1320Keys56 ++ p38_e22T28W1320Keys58 ++ p38_e22T28W1320Keys60 ++ p38_e22T28W1320Keys62 ++ p38_e22T28W1320Keys64 ++ p38_e22T28W1320Keys66 ++ p38_e22T28W1320Keys68 ++ p38_e22T28W1320Keys70 ++ p38_e22T28W1320Keys72 ++ p38_e22T28W1320Keys74 ++ p38_e22T28W1320Keys76 ++ p38_e22T28W1320Keys78 ++ p38_e22T28W1320Keys80 ++ p38_e22T28W1320Keys82 ++ p38_e22T28W1320Keys84 ++ p38_e22T28W1320Keys86 ++ p38_e22T28W1320Keys88 ++ p38_e22T28W1320Keys90 ++ p38_e22T28W1320Keys92 ++ p38_e22T28W1320Keys94 ++ p38_e22T28W1320Keys96 ++ p38_e22T28W1320Keys98 ++ p38_e22T28W1320Keys100 ++ p38_e22T28W1320Keys102 ++ p38_e22T28W1320Keys104 ++ p38_e22T28W1320Keys106 ++ p38_e22T28W1320Keys108 ++ p38_e22T28W1320Keys110 ++ p38_e22T28W1320Keys112 ++ p38_e22T28W1320Keys114 ++ p38_e22T28W1320Keys116 ++ p38_e22T28W1320Keys118 ++ p38_e22T28W1320Keys120 ++ p38_e22T28W1320Keys122 ++ p38_e22T28W1320Keys124 ++ p38_e22T28W1320Keys126 ++ p38_e22T28W1320Keys128 ++ p38_e22T28W1320Keys130 ++ p38_e22T28W1320Keys132 ++ p38_e22T28W1320Keys134 ++ p38_e22T28W1320Keys136 ++ p38_e22T28W1320Keys138 ++ p38_e22T28W1320Keys140 ++ p38_e22T28W1320Keys142 ++ p38_e22T28W1320Keys144 ++ p38_e22T28W1320Keys146 ++ p38_e22T28W1320Keys148 ++ p38_e22T28W1320Keys150 ++ p38_e22T28W1320Keys152 ++ p38_e22T28W1320Keys154 ++ p38_e22T28W1320Keys156 ++ p38_e22T28W1320Keys158 ++ p38_e22T28W1320Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_e22T28W1320Test0, p38_e22T28W1320Test2, p38_e22T28W1320Test4, p38_e22T28W1320Test6, p38_e22T28W1320Test8, p38_e22T28W1320Test10, p38_e22T28W1320Test12, p38_e22T28W1320Test14, p38_e22T28W1320Test16, p38_e22T28W1320Test18, p38_e22T28W1320Test20, p38_e22T28W1320Test22, p38_e22T28W1320Test24, p38_e22T28W1320Test26, p38_e22T28W1320Test28, p38_e22T28W1320Test30, p38_e22T28W1320Test32, p38_e22T28W1320Test34, p38_e22T28W1320Test36, p38_e22T28W1320Test38, p38_e22T28W1320Test40, p38_e22T28W1320Test42, p38_e22T28W1320Test44, p38_e22T28W1320Test46, p38_e22T28W1320Test48, p38_e22T28W1320Test50, p38_e22T28W1320Test52, p38_e22T28W1320Test54, p38_e22T28W1320Test56, p38_e22T28W1320Test58, p38_e22T28W1320Test60, p38_e22T28W1320Test62, p38_e22T28W1320Test64, p38_e22T28W1320Test66, p38_e22T28W1320Test68, p38_e22T28W1320Test70, p38_e22T28W1320Test72, p38_e22T28W1320Test74, p38_e22T28W1320Test76, p38_e22T28W1320Test78, p38_e22T28W1320Test80, p38_e22T28W1320Test82, p38_e22T28W1320Test84, p38_e22T28W1320Test86, p38_e22T28W1320Test88, p38_e22T28W1320Test90, p38_e22T28W1320Test92, p38_e22T28W1320Test94, p38_e22T28W1320Test96, p38_e22T28W1320Test98, p38_e22T28W1320Test100, p38_e22T28W1320Test102, p38_e22T28W1320Test104, p38_e22T28W1320Test106, p38_e22T28W1320Test108, p38_e22T28W1320Test110, p38_e22T28W1320Test112, p38_e22T28W1320Test114, p38_e22T28W1320Test116, p38_e22T28W1320Test118, p38_e22T28W1320Test120, p38_e22T28W1320Test122, p38_e22T28W1320Test124, p38_e22T28W1320Test126, p38_e22T28W1320Test128, p38_e22T28W1320Test130, p38_e22T28W1320Test132, p38_e22T28W1320Test134, p38_e22T28W1320Test136, p38_e22T28W1320Test138, p38_e22T28W1320Test140, p38_e22T28W1320Test142, p38_e22T28W1320Test144, p38_e22T28W1320Test146, p38_e22T28W1320Test148, p38_e22T28W1320Test150, p38_e22T28W1320Test152, p38_e22T28W1320Test154, p38_e22T28W1320Test156, p38_e22T28W1320Test158, p38_e22T28W1320Test160]

end Erdos151.Order67.Master
