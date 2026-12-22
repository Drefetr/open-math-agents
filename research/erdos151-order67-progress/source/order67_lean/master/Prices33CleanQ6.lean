import order67_lean.master.CleanCheck

/-! Integer prices for H = 33 at 18 ≤ E ≤ 20. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean6Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-236985950920,0,3584510573,0,32255313494,0,0,[(10,64011335665)],[]⟩
 else ⟨0,0,0,0,48123938303,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,3584510573,0,3584510573,0,0,[(10,16614145481)],[]⟩
 else (if j < 57 then ⟨0,0,-244154972065,0,3584510573,0,34748465621,0,0,[(10,60688506569)],[]⟩
 else ⟨-5333804460441,0,0,0,3584510573,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-7169021145,0,3584510573,0,3584510573,16614145481,0,[(9,16614145481)],[]⟩
 else ⟨0,-701404975594,-236985950920,0,3584510573,0,30737415838,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5380142502732,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-701404975594,0,0,3584510573,0,3640252530,0,0,[(9,16702051013)],[]⟩
 else ⟨-7169021145,0,-251323993211,0,3584510573,0,37573760505,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2394202230220,0,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-7169021145,0,-14338042291,0,3584510573,0,3584510573,33228290963,0,[(8,16614145481)],[]⟩)
 else (if j < 117 then ⟨0,-753988105491,-244154972065,0,3584510573,0,32225697501,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-4866742502732,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-87016026230,-753988105491,-7169021145,0,3584510573,0,5562385035,0,0,[(8,14636271019)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-1631957793453,-236985950920,0,3584510573,0,3584510573,0,0,[(9,16614145481)],[]⟩
 else ⟨0,-2472540272511,0,0,3584510573,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-695033888701,0,0,3584510573,0,3798425069,0,0,[(8,16811932928)],[]⟩
 else (if j < 169 then ⟨-14338042291,0,-258493014356,0,3584510573,0,40747597139,0,0,[],[]⟩
 else ⟨-1414334820147,0,0,0,3584510573,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-14338042291,0,-21507063436,0,3584510573,0,15932669195,0,0,[(7,9493797418)],[]⟩
 else ⟨-7169021145,-828188105491,-251323993211,0,3584510573,0,33122867686,0,0,[],[]⟩)
 else (if j < 174 then ⟨-1762577198620,-828188105491,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-7169021145,-828188105491,-14338042291,0,3584510573,0,9730161964,0,0,[(7,11980268170)],[]⟩
 else ⟨0,-753988105491,-244154972065,0,3584510573,0,27732504195,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2231840272511,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-753988105491,-7169021145,0,3584510573,0,5762020695,0,0,[(7,14466738923)],[]⟩)
 else (if j < 181 then ⟨0,-688662801808,-236985950920,0,3584510573,0,24132771851,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-1524672862438,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-688662801808,0,0,3584510573,0,3584510573,0,0,[(7,16933332055)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-21507063436,0,-265662035501,0,3584510573,0,44219692573,0,0,[],[]⟩
 else ⟨-924401115110,0,0,0,3584510573,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-21507063436,0,-28676084581,0,3584510573,0,24581162613,0,0,[(8,4153536370)],[]⟩
 else (if j < 229 then ⟨-14338042291,-902388105491,-258493014356,0,3584510573,0,33165024181,0,0,[],[]⟩
 else ⟨-14338042291,-3796928375860,0,0,3584510573,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-14338042291,-902388105491,-21507063436,0,3584510573,0,14963403233,0,0,[(7,7233369461)],[]⟩
 else ⟨-7169021145,-828188105491,-251323993211,0,3584510573,0,25024746174,0,0,[],[]⟩)
 else (if j < 234 then ⟨-7169021145,-1983971251366,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-7169021145,-828188105491,-14338042291,0,3584510573,0,8318874539,3239807598,0,[(6,11879781515)],[]⟩
 else ⟨0,-753988105491,-244154972065,0,3584510573,0,19798858552,0,0,[(9,399797502)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1374872862438,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-753988105491,-7169021145,0,3584510573,0,4696448170,7569070542,0,[(6,15502207884)],[]⟩)
 else (if j < 241 then ⟨0,-688662801808,-236985950920,0,3584510573,0,16715648592,0,0,[(9,3483007462)],[]⟩
 else (if j < 242 then ⟨0,-1066739157401,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-688662801808,0,0,3584510573,0,3584510573,0,0,[(6,16614145481)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-28676084581,0,-272831056647,0,3584510573,0,47745761422,0,0,[],[]⟩
 else ⟨-630440892088,0,0,0,3584510573,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-21507063436,-976588105491,-265662035501,0,3584510573,0,31288534220,0,0,[],[]⟩
 else (if j < 288 then ⟨-21507063436,-3240514248988,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-14338042291,-902388105491,-258493014356,0,3584510573,0,18774305773,0,0,[(9,1424350281)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-14338042291,-1728933209075,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-7169021145,-828188105491,-251323993211,0,3584510573,0,10203076084,0,0,[(9,9995579970)],[]⟩)
 else (if j < 294 then ⟨-595327135420,-828188105491,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-7169021145,-828188105491,-14338042291,0,3584510573,0,5835339273,91417282011,0,[(10,14363316781)],[]⟩
 else ⟨0,-753988105491,-244154972065,0,3584510573,0,5574845150,0,0,[(9,14623810904)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-833604207640,-753988105491,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-753988105491,-7169021145,0,3584510573,0,3584510573,99684872888,0,[(10,16614145481)],[]⟩)
 else (if j < 301 then ⟨0,-688662801808,-236985950920,0,3584510573,0,3584510573,0,0,[(9,16614145481)],[]⟩
 else (if j < 302 then ⟨0,-804778934379,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-688662801808,0,0,3584510573,0,4136446751,101334532249,0,[(10,16062209303)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨491228447650,0,-526936156821,20198656054,0,0,76276160275,0,0,[(10,28455228417)],[]⟩
 else ⟨1774474246,0,0,398967126,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨441045299632,-641298740450,-519767135676,20198656054,0,3584510573,50089097090,0,0,[],[]⟩
 else (if j < 344 then ⟨586700637269,-3214527716497,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨448214320778,-584926828958,-512598114531,20198656054,0,3584510573,29794530053,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨593869658415,-1474087269716,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨455383341923,-540297951229,-505429093385,20198656054,0,3584510573,12132324658,0,0,[(9,8066331396)],[]⟩)
 else (if j < 352 then ⟨601038679560,-867827773359,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else (if j < 353 then ⟨548747805513,-279329971549,-412064629795,9424225748,10704858636,3584510573,15476394481,0,0,[(9,4722261573)],[]⟩
 else ⟨608207700705,-555780181275,0,398967126,0,3584510573,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨555916826658,-239841604625,-404895608650,9424225748,10704858636,3584510573,10193354351,0,0,[(9,10005301703)],[]⟩
 else ⟨615376721851,-365684017566,0,398967126,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-183854995463,-389067650121,7981069518,12148014867,3584510573,8000000000,0,0,[(10,21044873926)],[]⟩
 else (if j < 392 then ⟨0,-236563568045,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨484059426504,0,-534105177967,20198656054,0,0,115784635978,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨156306144296,0,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else (if j < 397 then ⟨491228447650,-713485248743,-526936156821,20198656054,0,0,71648192968,0,0,[],[]⟩
 else ⟨566789442338,-2764057844334,0,3584510573,0,3584510573,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨441045299632,-642051315665,-519767135676,20198656054,0,3584510573,38233246878,0,0,[],[]⟩
 else (if j < 404 then ⟨586700637269,-1243351463761,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨466441337298,-532190266512,-494371098010,17920278989,2278377065,3584510573,16722405934,0,0,[(9,3476250120)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨593869658415,-750783250153,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨541022211012,-319031757362,-419790224297,9493797418,10704858636,3584510573,17362983693,0,0,[(9,2835672361)],[]⟩)
 else (if j < 412 then ⟨601038679560,-484914632776,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else (if j < 413 then ⟨560849628714,-252198124070,-403127405733,7911497848,12287158206,3584510573,11447258788,0,0,[(9,8751397266)],[]⟩
 else ⟨608207700705,-318259187225,0,398967126,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨559534875231,-212709757146,-395958384588,7911497848,12287158206,3584510573,7347373200,0,0,[(9,12851282854)],[]⟩
 else ⟨615376721851,-204765883143,0,398967126,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-155787325166,-388789363443,6666207487,13532448567,3584510573,6140931893,0,0,[(10,17447601525)],[]⟩
 else (if j < 452 then ⟨0,-121650945614,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨484059426504,-785671757036,-534105177967,20198656054,0,0,113527992940,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-487614148835,-3700692483052,0,141657852971,0,0,0,0,0,[],[]⟩
 else ⟨491228447650,-714237823958,-526936156821,20198656054,0,0,50860917795,0,0,[],[]⟩)
 else (if j < 460 then ⟨566789442338,-1072343049039,0,3584510573,0,3584510573,0,0,0,[],[]⟩
 else (if j < 461 then ⟨565260741946,-406652244166,-436340967584,9770385042,10428271012,1035180934,36006832903,0,0,[],[]⟩
 else ⟨573958463483,-656471045697,0,3584510573,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨546511586424,-329944281830,-417465448024,7911497848,12287158206,3584510573,22829290722,0,0,[],[]⟩
 else ⟨593869658415,-405131240371,0,398967126,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨553680607569,-285315404101,-410296426879,7911497848,12287158206,3584510573,11715360522,0,0,[(9,8483295532)],[]⟩
 else (if j < 472 then ⟨601038679560,-280766748426,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨560849628714,-245827037177,-403127405733,7911497848,12287158206,3584510573,4261368945,0,0,[(9,15937287109)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨608207700705,-186578524525,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else ⟨615376721851,-101163240143,-395958384588,398967126,19799688928,3584510573,8000000000,0,0,[(9,12198656054)],[]⟩)
 else (if j < 480 then ⟨56959729010,-32907645292,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-56089333454,-388789363443,0,20198656054,3584510573,23646568448,0,0,[(9,17860392565)],[]⟩
 else ⟨0,-55466478790,0,398967126,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-305551083901,-438972511460,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨12802947070,-2192035281880,0,78765778955,0,169968514,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-257984750647,-431803490315,0,0,0,20198656054,0,0,[],[]⟩
 else (if j < 520 then ⟨652817696082,-492470912869,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-210418417394,-424634469169,0,0,0,20198656054,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨659986717227,-308443370397,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-162852084141,-417465448024,0,0,0,20198656054,0,0,[],[]⟩)
 else (if j < 528 then ⟨593869658415,-229740034502,0,398967126,0,3584510573,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-115285750888,-410296426879,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨601038679560,-149350318635,0,0,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-79750783874,-403127405733,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨608207700705,-87391330976,0,0,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-48698477717,-395958384588,0,0,0,20198656054,0,0,[],[]⟩
 else (if j < 540 then ⟨527298360519,-28120039778,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨0,-28676084581,-388789363443,0,0,0,20198656054,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨192436748826,-1662044940500,0,56651490764,339937028,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-250815729502,-431803490315,0,0,0,20198656054,0,0,[],[]⟩
 else (if j < 580 then ⟨636661213857,-279444675766,0,2019560278,2539948610,0,0,0,0,[],[]⟩
 else ⟨0,-203249396249,-424634469169,0,0,0,20198656054,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨659986717227,-181742332813,0,0,11658636405,0,0,0,0,[],[]⟩
 else ⟨0,-155683062996,-417465448024,0,0,0,20198656054,0,0,[],[]⟩)
 else (if j < 588 then ⟨632135190963,-151686273264,0,0,17194018125,1751027370,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-108116729742,-410296426879,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨601038679560,-122454772033,0,0,15695062184,3584510573,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-72581762729,-403127405733,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨608207700705,-85292095758,0,0,16221337473,3584510573,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-41529456572,-395958384588,0,0,0,20198656054,0,0,[],[]⟩
 else (if j < 600 then ⟨615376721851,-41452454753,0,0,12863544163,3584510573,0,0,0,[],[]⟩
 else ⟨0,-21507063436,-388789363443,0,0,0,20198656054,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-11029913021,0,0,11941642506,3584510573,0,0,0,[],[]⟩
 else ⟨731576033554,-299987356631,0,78976214,0,0,0,0,0,[],[⟨1,2,122,12151345416⟩,⟨2,1,286,5118923667⟩]⟩)
 else (if j < 641 then ⟨0,-196080375104,-424634469169,0,0,0,20198656054,0,0,[],[]⟩
 else (if j < 644 then ⟨747112020910,-211000000000,0,0,0,0,0,0,0,[],[⟨1,2,122,10900000000⟩,⟨1,1,136,10200000000⟩]⟩
 else ⟨0,-148514041850,-417465448024,0,0,0,20198656054,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨691540634574,-130052779742,0,0,0,0,0,0,0,[],[⟨2,1,286,8128298734⟩]⟩
 else ⟨0,-100947708597,-410296426879,0,0,0,20198656054,0,0,[],[]⟩)
 else (if j < 652 then ⟨631539406552,-97539584806,0,0,0,3185543447,0,0,0,[],[⟨1,2,122,293096652⟩,⟨2,1,286,6388978685⟩]⟩
 else (if j < 653 then ⟨0,-65412741584,-403127405733,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨646189950188,-86414028900,0,0,0,3033626279,0,0,0,[],[⟨2,1,286,8456231704⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-34360435427,-395958384588,0,0,0,20198656054,0,0,[],[]⟩
 else ⟨631846587992,-64719328643,0,0,0,2617480503,0,0,0,[],[⟨2,1,286,9848479181⟩]⟩)
 else (if j < 661 then ⟨0,-14338042291,-388789363443,0,0,0,20198656054,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-47744951056,0,0,0,3584510573,0,0,0,[],[⟨2,1,286,8945585031⟩,⟨1,1,136,838758230⟩]⟩
 else ⟨715112020910,-211000000000,0,0,0,0,0,0,0,[],[⟨1,2,156,10900000000⟩,⟨1,1,162,10200000000⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨719229740557,-168800000000,0,0,0,0,0,0,0,[],[⟨1,2,156,7848698502⟩,⟨1,1,162,13251301498⟩]⟩
 else ⟨717874961973,-141687614885,0,0,0,0,0,0,0,[],[⟨1,1,162,21775101228⟩]⟩)
 else (if j < 717 then ⟨622171017989,-140626556977,0,0,24797659153,1924996545,0,0,0,[],[]⟩
 else (if j < 721 then ⟨465063019366,-64719328643,0,0,21279257931,1035180934,0,0,0,[],[]⟩
 else ⟨0,-103217119305,0,0,26879822238,1306133508,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨651112020910,-371000000000,0,0,0,0,0,0,0,[],[⟨1,2,186,37100000000⟩]⟩
 else (if j < 769 then ⟨647967500054,-341691927502,0,0,0,0,0,0,0,[],[⟨1,2,186,38389192750⟩]⟩
 else ⟨619750069627,-312383855004,0,0,0,0,0,0,0,[],[⟨1,2,186,39678385500⟩]⟩))
 else (if j < 777 then ⟨567150299798,-310686753681,0,36350579,0,0,0,0,0,[],[⟨1,2,186,43648704094⟩]⟩
 else (if j < 781 then ⟨494946282261,-232822149260,0,206319093,0,0,0,0,0,[],[⟨1,2,186,37916978121⟩]⟩
 else ⟨0,-204401546310,0,376287607,0,0,0,0,0,[],[⟨1,2,186,35716966539⟩]⟩))))))))

def p33_clean6 : Book := ⟨33,true,false,5882893437882,-6352359856032,0,-236985950920,371849932301,10266685005000,3584510573,398967126,⟨86,16,6,0,0,0,0,0⟩,p33_clean6Rates⟩
def p33_clean6Root : AcrossRates := ⟨8000000000,0,0,85333333333,-289007667183,349475275641,6,20⟩

theorem p33_clean6_upper : weightedUpper p33_clean6 = -45133334686 := by decide +kernel

theorem p33_clean6_private : PrivOK p33_clean6 := by
  have a : groups.all (fun p => (p33_clean6.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean6Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean6Test0 : p33_clean6Keys0.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean6Test2 : p33_clean6Keys2.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean6Test4 : p33_clean6Keys4.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean6Test6 : p33_clean6Keys6.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean6Test8 : p33_clean6Keys8.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean6Test10 : p33_clean6Keys10.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean6Test12 : p33_clean6Keys12.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean6Test14 : p33_clean6Keys14.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean6Test16 : p33_clean6Keys16.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean6Test18 : p33_clean6Keys18.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean6Test20 : p33_clean6Keys20.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean6Test22 : p33_clean6Keys22.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean6Test24 : p33_clean6Keys24.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean6Test26 : p33_clean6Keys26.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean6Test28 : p33_clean6Keys28.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean6Test30 : p33_clean6Keys30.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean6Test32 : p33_clean6Keys32.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean6Test34 : p33_clean6Keys34.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean6Test36 : p33_clean6Keys36.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean6Test38 : p33_clean6Keys38.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean6Test40 : p33_clean6Keys40.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean6Test42 : p33_clean6Keys42.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean6Test44 : p33_clean6Keys44.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean6Test46 : p33_clean6Keys46.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean6Test48 : p33_clean6Keys48.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean6Test50 : p33_clean6Keys50.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean6Test52 : p33_clean6Keys52.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean6Test54 : p33_clean6Keys54.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean6Test56 : p33_clean6Keys56.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean6Test58 : p33_clean6Keys58.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean6Test60 : p33_clean6Keys60.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean6Test62 : p33_clean6Keys62.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean6Test64 : p33_clean6Keys64.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean6Test66 : p33_clean6Keys66.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean6Test68 : p33_clean6Keys68.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean6Test70 : p33_clean6Keys70.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean6Test72 : p33_clean6Keys72.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean6Test74 : p33_clean6Keys74.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean6Test76 : p33_clean6Keys76.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean6Test78 : p33_clean6Keys78.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean6Test80 : p33_clean6Keys80.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean6Test82 : p33_clean6Keys82.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean6Test84 : p33_clean6Keys84.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean6Test86 : p33_clean6Keys86.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean6Test88 : p33_clean6Keys88.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean6Test90 : p33_clean6Keys90.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean6Test92 : p33_clean6Keys92.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean6Test94 : p33_clean6Keys94.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean6Test96 : p33_clean6Keys96.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean6Test98 : p33_clean6Keys98.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean6Test100 : p33_clean6Keys100.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean6Test102 : p33_clean6Keys102.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean6Test104 : p33_clean6Keys104.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean6Test106 : p33_clean6Keys106.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean6Test108 : p33_clean6Keys108.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean6Test110 : p33_clean6Keys110.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean6Test112 : p33_clean6Keys112.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean6Test114 : p33_clean6Keys114.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean6Test116 : p33_clean6Keys116.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean6Test118 : p33_clean6Keys118.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean6Test120 : p33_clean6Keys120.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean6Test122 : p33_clean6Keys122.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean6Test124 : p33_clean6Keys124.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean6Test126 : p33_clean6Keys126.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean6Test128 : p33_clean6Keys128.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean6Test130 : p33_clean6Keys130.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean6Test132 : p33_clean6Keys132.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean6Test134 : p33_clean6Keys134.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean6Test136 : p33_clean6Keys136.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean6Test138 : p33_clean6Keys138.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean6Test140 : p33_clean6Keys140.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean6Test142 : p33_clean6Keys142.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean6Test144 : p33_clean6Keys144.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean6Test146 : p33_clean6Keys146.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean6Test148 : p33_clean6Keys148.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean6Test150 : p33_clean6Keys150.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean6Test152 : p33_clean6Keys152.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean6Test154 : p33_clean6Keys154.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean6Test156 : p33_clean6Keys156.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean6Test158 : p33_clean6Keys158.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel
private def p33_clean6Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean6Test160 : p33_clean6Keys160.all (cleanTest p33_clean6 p33_clean6Root) = true := by decide +kernel

theorem p33_clean6_checked : CleanChecked p33_clean6 p33_clean6Root := by
  apply clean_of_test
  rw [show groups = p33_clean6Keys0 ++ p33_clean6Keys2 ++ p33_clean6Keys4 ++ p33_clean6Keys6 ++ p33_clean6Keys8 ++ p33_clean6Keys10 ++ p33_clean6Keys12 ++ p33_clean6Keys14 ++ p33_clean6Keys16 ++ p33_clean6Keys18 ++ p33_clean6Keys20 ++ p33_clean6Keys22 ++ p33_clean6Keys24 ++ p33_clean6Keys26 ++ p33_clean6Keys28 ++ p33_clean6Keys30 ++ p33_clean6Keys32 ++ p33_clean6Keys34 ++ p33_clean6Keys36 ++ p33_clean6Keys38 ++ p33_clean6Keys40 ++ p33_clean6Keys42 ++ p33_clean6Keys44 ++ p33_clean6Keys46 ++ p33_clean6Keys48 ++ p33_clean6Keys50 ++ p33_clean6Keys52 ++ p33_clean6Keys54 ++ p33_clean6Keys56 ++ p33_clean6Keys58 ++ p33_clean6Keys60 ++ p33_clean6Keys62 ++ p33_clean6Keys64 ++ p33_clean6Keys66 ++ p33_clean6Keys68 ++ p33_clean6Keys70 ++ p33_clean6Keys72 ++ p33_clean6Keys74 ++ p33_clean6Keys76 ++ p33_clean6Keys78 ++ p33_clean6Keys80 ++ p33_clean6Keys82 ++ p33_clean6Keys84 ++ p33_clean6Keys86 ++ p33_clean6Keys88 ++ p33_clean6Keys90 ++ p33_clean6Keys92 ++ p33_clean6Keys94 ++ p33_clean6Keys96 ++ p33_clean6Keys98 ++ p33_clean6Keys100 ++ p33_clean6Keys102 ++ p33_clean6Keys104 ++ p33_clean6Keys106 ++ p33_clean6Keys108 ++ p33_clean6Keys110 ++ p33_clean6Keys112 ++ p33_clean6Keys114 ++ p33_clean6Keys116 ++ p33_clean6Keys118 ++ p33_clean6Keys120 ++ p33_clean6Keys122 ++ p33_clean6Keys124 ++ p33_clean6Keys126 ++ p33_clean6Keys128 ++ p33_clean6Keys130 ++ p33_clean6Keys132 ++ p33_clean6Keys134 ++ p33_clean6Keys136 ++ p33_clean6Keys138 ++ p33_clean6Keys140 ++ p33_clean6Keys142 ++ p33_clean6Keys144 ++ p33_clean6Keys146 ++ p33_clean6Keys148 ++ p33_clean6Keys150 ++ p33_clean6Keys152 ++ p33_clean6Keys154 ++ p33_clean6Keys156 ++ p33_clean6Keys158 ++ p33_clean6Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean6Test0, p33_clean6Test2, p33_clean6Test4, p33_clean6Test6, p33_clean6Test8, p33_clean6Test10, p33_clean6Test12, p33_clean6Test14, p33_clean6Test16, p33_clean6Test18, p33_clean6Test20, p33_clean6Test22, p33_clean6Test24, p33_clean6Test26, p33_clean6Test28, p33_clean6Test30, p33_clean6Test32, p33_clean6Test34, p33_clean6Test36, p33_clean6Test38, p33_clean6Test40, p33_clean6Test42, p33_clean6Test44, p33_clean6Test46, p33_clean6Test48, p33_clean6Test50, p33_clean6Test52, p33_clean6Test54, p33_clean6Test56, p33_clean6Test58, p33_clean6Test60, p33_clean6Test62, p33_clean6Test64, p33_clean6Test66, p33_clean6Test68, p33_clean6Test70, p33_clean6Test72, p33_clean6Test74, p33_clean6Test76, p33_clean6Test78, p33_clean6Test80, p33_clean6Test82, p33_clean6Test84, p33_clean6Test86, p33_clean6Test88, p33_clean6Test90, p33_clean6Test92, p33_clean6Test94, p33_clean6Test96, p33_clean6Test98, p33_clean6Test100, p33_clean6Test102, p33_clean6Test104, p33_clean6Test106, p33_clean6Test108, p33_clean6Test110, p33_clean6Test112, p33_clean6Test114, p33_clean6Test116, p33_clean6Test118, p33_clean6Test120, p33_clean6Test122, p33_clean6Test124, p33_clean6Test126, p33_clean6Test128, p33_clean6Test130, p33_clean6Test132, p33_clean6Test134, p33_clean6Test136, p33_clean6Test138, p33_clean6Test140, p33_clean6Test142, p33_clean6Test144, p33_clean6Test146, p33_clean6Test148, p33_clean6Test150, p33_clean6Test152, p33_clean6Test154, p33_clean6Test156, p33_clean6Test158, p33_clean6Test160]

end Erdos151.Order67.Master
