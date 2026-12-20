import order67_lean.master.AcrossCheck

/-! Integer prices for H = 34 at 18 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_e42Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,98045211,0,141990666,0,0,[(9,607068245)],[]⟩
 else ⟨0,0,0,0,1547231853,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,34055009,107935658,0,141990666,19247681,121706286,[(10,514926124)],[]⟩
 else (if j < 57 then ⟨0,0,-229235985,0,98045211,0,141990666,0,0,[(8,551863401)],[]⟩
 else ⟨-179689383379,0,0,0,98045211,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-196409891,0,-296349269,35537600,98045211,0,141990666,585089125,0,[(9,514926124)],[]⟩
 else ⟨0,-11903573369,-13364669,0,98045211,0,141990666,0,0,[(9,564578804)],[]⟩)
 else (if j < 62 then ⟨0,-180081564222,0,0,98045211,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-12782482483,-152188572,43945456,98045211,0,141990666,0,121706286,[(9,518715292)],[]⟩
 else ⟨-196090422,0,-513217318,0,98045211,0,168210281,0,0,[(7,488706509)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-81144691689,0,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨-470496875,0,-567962666,34300807,98045211,0,141990666,1092594487,0,[(8,514926124)],[]⟩)
 else (if j < 117 then ⟨0,-13914672853,-297346002,0,98045211,0,141990666,0,0,[(7,583892513)],[]⟩
 else (if j < 118 then ⟨-196409891,-162485154331,0,35537600,98045211,0,0,0,0,[],[]⟩
 else ⟨-196409891,-14696500058,-352091350,35537600,98045211,0,141990666,430376475,113298430,[(8,514926124)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-11748051709,-81474686,0,98045211,0,141990666,0,0,[(8,589645099)],[]⟩
 else ⟨0,-81536872533,0,0,98045211,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-12540197626,-179059131,41058303,100932363,0,141990666,3849536,121706286,[(8,536229352)],[]⟩
 else (if j < 169 then ⟨-480071754,0,-797198651,0,98045211,0,252419470,0,0,[(6,404497320)],[]⟩
 else ⟨-48296461126,0,0,0,98045211,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-594264669,0,-851943999,14274114,98045211,0,141990666,1287093533,0,[(7,514926124)],[]⟩
 else ⟨-196090422,-16270853889,-581327335,0,98045211,0,141990666,0,0,[(6,511196924),(7,3729200)],[]⟩)
 else (if j < 174 then ⟨-196090422,-144889383379,0,0,98045211,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-480391223,-17052681094,-636072683,35537600,98045211,0,141990666,6481756402,0,[(7,1305848096)],[]⟩
 else ⟨0,-13847177752,-365456019,0,98045211,0,141990666,0,0,[(7,532562949)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-206304239,-72733720413,0,36774394,98045211,0,0,0,0,[],[]⟩
 else ⟨-206304239,-14656214416,-420201367,36774394,98045211,0,141990666,2176858053,114535224,[(7,779813506)],[]⟩)
 else (if j < 181 then ⟨0,-11599283438,-149584703,0,98045211,0,141990666,0,0,[(7,621873193)],[]⟩
 else (if j < 182 then ⟨0,-48688641969,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨0,-12390301640,-263672734,43945456,98045211,0,141990666,0,121706286,[(7,552698158)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-764053087,0,-1081179984,0,98045211,0,307633872,0,0,[(4,349282918)],[]⟩
 else ⟨-31872345845,0,0,0,98045211,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-764053087,0,-1135925332,0,98045211,0,807064552,0,0,[(8,185921836)],[]⟩
 else (if j < 229 then ⟨-831635400,-18808441272,-1039630237,43945456,98045211,0,341140613,0,0,[(5,315776177)],[]⟩
 else ⟨-480071754,-126441348959,0,0,98045211,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-764372556,-18623468452,-920054016,35537600,98045211,0,141990666,20347893528,0,[(6,514926124)],[]⟩
 else ⟨-277673663,-16427712703,-649437352,10197905,98045211,0,225755949,0,0,[(6,431160841)],[]⟩)
 else (if j < 234 then ⟨-224774669,-63912097864,0,3585531,98045211,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-490285572,-17012395452,-704182700,36774394,98045211,0,141990666,8824183893,0,[(6,1846028023)],[]⟩
 else ⟨-43026371,-13937446012,-433566036,7171062,98045211,0,141990666,0,0,[(6,546306577)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-16815711,-42883036732,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨-218622755,-14528892839,-488311384,34055009,98045211,0,141990666,1965277532,111815838,[(6,817202810)],[]⟩)
 else (if j < 241 then ⟨0,-11578974839,-217694720,0,98045211,0,450420959,0,0,[(6,654564458)],[]⟩
 else (if j < 242 then ⟨0,-32264526688,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨0,-12178136804,-303340400,35908248,106082418,0,141990666,0,121706286,[(6,596938791)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1399598066,0,-1672460956,43945456,98045211,0,656916790,0,0,[],[]⟩
 else ⟨-22017876676,0,0,0,98045211,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-976980679,-20474025840,-1149290001,22126457,116003179,0,295011265,0,0,[(2,361905526)],[]⟩
 else (if j < 288 then ⟨-764053087,-107425351872,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨-561654996,-17998500060,-933418685,10197905,98045211,0,267638591,0,0,[(4,389278200)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-480071754,-54716764901,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨-283981333,-16363538055,-717547369,0,141990666,0,141990666,0,0,[(4,211906416),(5,303019708)],[]⟩)
 else (if j < 294 then ⟨-283981333,-36899321081,0,0,98045211,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-502604088,-16885073875,-772292717,34055009,98045211,0,265925344,2001827384,111815838,[(10,390991447)],[]⟩
 else ⟨-215269252,-14372325191,-501676053,26908657,115082010,0,141990666,0,121706286,[(5,514926124)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-87890911,-27892553960,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨-246065543,-14441616844,-556421401,30758193,111232474,0,141990666,2545980185,121706286,[(10,514926124)],[]⟩)
 else (if j < 301 then ⟨0,-11965971967,-307510400,27871041,114119626,0,141990666,0,121706286,[(5,534573584)],[]⟩
 else (if j < 302 then ⟨0,-22410057519,0,0,98045211,0,0,0,0,[],[]⟩
 else ⟨0,-11965971967,-343008067,27871041,114119626,0,141990666,2405397984,121706286,[(10,514926124)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5524493050,0,-8371560548,431606110,153222781,98045211,656916790,0,0,[],[]⟩
 else ⟨-9820077964,0,0,20284381,0,98045211,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5502939564,-17465487769,-8012829786,462830202,116034413,98045211,656916790,0,0,[],[]⟩
 else (if j < 344 then ⟨8502453890,-103041835628,0,87890911,0,98045211,0,0,0,[],[]⟩
 else ⟨5378894224,-16624463504,-8224946274,506865776,150051014,98045211,534962277,0,0,[(3,121954514)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8955463659,-47793732297,0,23661075,0,98045211,0,0,0,[],[]⟩
 else ⟨6931333304,-11017002736,-6670582426,341340798,315575993,98045211,141990666,0,0,[(4,579553896)],[]⟩)
 else (if j < 352 then ⟨9158307468,-29190644239,0,20284381,0,98045211,0,0,0,[],[]⟩
 else (if j < 353 then ⟨7228797062,-8860724100,-6371193900,332687734,324229056,98045211,644629139,0,0,[(4,692780483)],[]⟩
 else ⟨9354397889,-19799496734,0,20284381,0,98045211,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨8389904348,-5406999593,-5303912604,216079230,420521509,98045211,516993077,0,0,[(4,885427441)],[]⟩
 else ⟨9550488311,-14086372062,0,20284381,0,98045211,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-3724728774,-5071433361,197884819,441086670,98045211,442754107,0,0,[(4,939415551)],[]⟩
 else (if j < 392 then ⟨0,-10212258807,0,20284381,0,98045211,0,0,0,[],[]⟩
 else ⟨5006749647,0,-14295436979,656916790,0,0,656916790,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5945016012,0,0,20284381,0,98045211,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6859462808,-19143128151,-9575281802,453857552,116034413,0,656916790,0,0,[],[]⟩
 else ⟨8394254380,-94289438919,0,65918184,0,98045211,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5830898331,-16617581228,-7700945434,414867596,206050828,98045211,656916790,0,0,[],[]⟩
 else (if j < 404 then ⟨8558195972,-43722318028,0,73955391,0,98045211,0,0,0,[],[]⟩
 else ⟨6910201219,-12383241718,-6691714511,308484642,348432149,98045211,1131380211,0,0,[(3,457127259)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨8955463659,-26251776796,0,23661075,0,98045211,0,0,0,[],[]⟩
 else ⟨7784207312,-8895007545,-5923408047,227763786,429153004,98045211,141990666,0,0,[(3,686247325)],[]⟩)
 else (if j < 412 then ⟨9158307468,-17664689465,0,20284381,0,98045211,0,0,0,[],[]⟩
 else (if j < 413 then ⟨8107915893,-7028627081,-5571286010,215830120,441086670,98045211,141990666,0,0,[(3,819036195)],[]⟩
 else ⟨9354397889,-12456962415,0,20284381,0,98045211,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨8611288690,-4796836141,-5355414694,181438427,466978680,98045211,402052268,0,0,[(3,954068793)],[]⟩
 else ⟨9550488311,-8919780909,0,20284381,0,98045211,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-3017125761,-5139543378,153381936,491220056,98045211,362955812,0,0,[(3,1031842506)],[]⟩
 else (if j < 452 then ⟨0,-6337196855,0,20284381,0,98045211,0,0,0,[],[]⟩
 else ⟨5110186445,-25435813548,-14204253652,637019430,19897360,0,2862035040,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨10044066841,-84813703191,0,20284381,0,0,0,0,0,[],[]⟩
 else ⟨7912555580,-16268650600,-7889161746,315253195,280466333,0,656916790,0,0,[],[]⟩)
 else (if j < 460 then ⟨10272306092,-38069535930,0,20284381,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6889069134,-13749480700,-6778558908,275628486,381288305,98045211,1442266102,0,0,[(2,236477076)],[]⟩
 else ⟨8613938053,-23726177169,0,60019871,0,98045211,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8366150692,-8582214272,-6071138659,119523197,537393593,98045211,770772500,0,0,[(2,987522449)],[]⟩
 else ⟨8777879644,-16035749090,0,68057078,0,98045211,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨7965428100,-8284232104,-5855267343,198143428,458773362,98045211,347368071,0,0,[(2,802061631)],[]⟩
 else (if j < 472 then ⟨9158307468,-10749116600,0,20284381,0,98045211,0,0,0,[],[]⟩
 else ⟨7956745398,-6999536383,-5639396027,227758672,429158118,98045211,141990666,0,0,[(2,168226502),(4,346699622)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9354397889,-7561939537,0,20284381,0,98045211,0,0,0,[],[]⟩
 else ⟨8779998538,-4330959342,-5423524711,153381936,503534854,98045211,141990666,0,0,[(2,1055666340)],[]⟩)
 else (if j < 480 then ⟨-14660995880,-1552860432,0,5630502,14653879,98045211,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-3127799212,-5207653396,153381936,503534854,98045211,141990666,0,0,[(2,1100953463)],[]⟩
 else ⟨0,-3177345629,0,0,20284381,98045211,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10839217538,-6786862623,0,0,0,656916790,0,0,[],[]⟩
 else ⟨-16340390747,-89703687334,0,3311373819,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-8917425058,-6570991308,0,0,0,656916790,0,0,[],[]⟩
 else (if j < 520 then ⟨10378839058,-19346500172,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-6995632579,-6355119992,0,0,0,656916790,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10607078310,-12200464429,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-5442235323,-6139248676,0,0,0,656916790,0,0,[],[]⟩)
 else (if j < 528 then ⟨8955463659,-9018212396,0,23661075,0,98045211,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-3888838067,-5923377360,0,0,0,656916790,0,0,[],[]⟩
 else ⟨5787608199,-4149119342,0,0,0,98045211,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-2578407966,-5707506044,0,0,0,656916790,0,0,[],[]⟩
 else ⟨6435024683,-2970588809,0,0,0,98045211,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-1399877434,-5491634729,0,0,0,656916790,0,0,[],[]⟩
 else (if j < 540 then ⟨6822347241,-1892325048,0,0,0,98045211,0,0,0,[],[]⟩
 else ⟨0,-225790022,-5275763413,0,0,0,656916790,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-967603776,0,0,0,98045211,0,0,0,[],[]⟩
 else ⟨-29442809704,-128966881132,0,4942208429,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-8917425058,-6639101325,0,0,0,656916790,0,0,[],[]⟩
 else (if j < 580 then ⟨10323096977,-8917425058,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-6995632579,-6423230009,0,0,0,656916790,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8766126625,-6995632579,0,0,0,98045211,0,0,0,[],[]⟩
 else ⟨0,-5442235323,-6207358693,0,0,0,656916790,0,0,[],[]⟩)
 else (if j < 588 then ⟨9523329453,-5442235323,0,0,360316762,74384136,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-3888838067,-5991487377,0,0,0,656916790,0,0,[],[]⟩
 else ⟨10004202952,-4001080470,0,0,530554521,60144982,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-2689081417,-5775616061,0,0,0,656916790,0,0,[],[]⟩
 else ⟨9982968628,-2743318081,0,0,632287193,53542327,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1510550884,-5559744746,0,0,0,656916790,0,0,[],[]⟩
 else (if j < 600 then ⟨9303525049,-1524385807,0,0,684239541,39771671,0,0,0,[],[]⟩
 else ⟨0,-425469239,-5343873430,0,0,0,656916790,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-1414821457,0,20499053,579340503,98045211,0,0,0,[],[]⟩
 else ⟨10437570566,-18096004496,0,387893976,0,0,0,0,0,[],[⟨1,2,122,545561246⟩]⟩)
 else (if j < 641 then ⟨0,-6995632579,-6491340026,0,0,0,656916790,0,0,[],[]⟩
 else (if j < 644 then ⟨13497557589,-6908395616,0,0,0,0,0,0,0,[],[⟨1,2,122,585437113⟩]⟩
 else ⟨0,-5442235323,-6275468710,0,0,0,656916790,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11080660846,-6553129834,0,0,0,49821966,0,0,0,[],[⟨2,1,286,384659632⟩]⟩
 else ⟨0,-3978285400,-6059597394,0,0,0,656916790,0,0,[],[]⟩)
 else (if j < 652 then ⟨10060238698,-4195996186,0,0,0,98045211,0,0,0,[],[⟨2,1,286,300643743⟩]⟩
 else (if j < 653 then ⟨0,-2799754867,-5843726079,0,0,0,656916790,0,0,[],[]⟩
 else ⟨10483501645,-2636909462,0,0,0,45580680,0,0,0,[],[⟨2,1,286,333475654⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1703412218,-5627854763,0,0,0,656916790,0,0,[],[]⟩
 else ⟨10320505858,-2028140319,0,0,0,38804494,0,0,0,[],[⟨2,1,286,384582902⟩]⟩)
 else (if j < 661 then ⟨0,-625148456,-5411983447,0,0,0,656916790,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-771353700,0,0,0,0,0,0,0,[],[⟨2,1,286,388349314⟩]⟩
 else ⟨11630443251,-8932235348,0,0,0,0,0,0,0,[],[⟨1,1,162,893223535⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12235029139,-6553129834,0,0,35672319,0,0,0,0,[],[⟨1,1,162,783468911⟩]⟩
 else ⟨11927157120,-4914847375,0,0,0,33747550,0,0,0,[],[⟨1,1,162,785393679⟩]⟩)
 else (if j < 717 then ⟨10059584063,-3991813030,0,0,908547243,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨6813204360,-3607809119,0,0,1011681051,10899280,0,0,0,[],[]⟩
 else ⟨0,-2613329819,0,0,960896240,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨11107974886,-8489432339,0,0,0,0,0,0,0,[],[⟨1,2,186,848943234⟩]⟩
 else (if j < 769 then ⟨11338138906,-6791545871,0,0,0,0,0,0,0,[],[⟨1,2,186,848943234⟩]⟩
 else ⟨11009343493,-7191270397,0,0,0,0,0,0,0,[],[⟨1,2,186,1058704333⟩]⟩))
 else (if j < 777 then ⟨9762787763,-7341586538,0,0,0,0,0,0,0,[],[⟨1,2,186,1243524594⟩]⟩
 else (if j < 781 then ⟨2740016801,-4515968403,0,61581586,0,0,0,0,0,[],[⟨1,2,186,982955622⟩]⟩
 else ⟨0,-3643909731,0,41684226,0,0,0,0,0,[],[⟨1,2,186,943405556⟩]⟩))))))))

def p34_e42 : Book := ⟨34,true,false,-152366466165,-210423532043,0,35497667,18599914286,515457440223,98045211,20284381,⟨68,17,12,1,0,0,1,14220830499⟩,p34_e42Rates⟩
def p34_e42Root : AcrossRates := ⟨0,0,0,0,0,0,5,52⟩

theorem p34_e42_upper : weightedUpper p34_e42 = -1 := by decide +kernel

theorem p34_e42_private : PrivOK p34_e42 := by
  have a : groups.all (fun p => (p34_e42.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_e42Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_e42Test0 : p34_e42Keys0.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_e42Test2 : p34_e42Keys2.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_e42Test4 : p34_e42Keys4.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_e42Test6 : p34_e42Keys6.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_e42Test8 : p34_e42Keys8.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_e42Test10 : p34_e42Keys10.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_e42Test12 : p34_e42Keys12.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_e42Test14 : p34_e42Keys14.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_e42Test16 : p34_e42Keys16.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_e42Test18 : p34_e42Keys18.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_e42Test20 : p34_e42Keys20.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_e42Test22 : p34_e42Keys22.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_e42Test24 : p34_e42Keys24.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_e42Test26 : p34_e42Keys26.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_e42Test28 : p34_e42Keys28.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_e42Test30 : p34_e42Keys30.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_e42Test32 : p34_e42Keys32.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_e42Test34 : p34_e42Keys34.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_e42Test36 : p34_e42Keys36.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_e42Test38 : p34_e42Keys38.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_e42Test40 : p34_e42Keys40.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_e42Test42 : p34_e42Keys42.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_e42Test44 : p34_e42Keys44.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_e42Test46 : p34_e42Keys46.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_e42Test48 : p34_e42Keys48.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_e42Test50 : p34_e42Keys50.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_e42Test52 : p34_e42Keys52.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_e42Test54 : p34_e42Keys54.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_e42Test56 : p34_e42Keys56.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_e42Test58 : p34_e42Keys58.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_e42Test60 : p34_e42Keys60.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_e42Test62 : p34_e42Keys62.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_e42Test64 : p34_e42Keys64.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_e42Test66 : p34_e42Keys66.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_e42Test68 : p34_e42Keys68.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_e42Test70 : p34_e42Keys70.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_e42Test72 : p34_e42Keys72.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_e42Test74 : p34_e42Keys74.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_e42Test76 : p34_e42Keys76.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_e42Test78 : p34_e42Keys78.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_e42Test80 : p34_e42Keys80.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_e42Test82 : p34_e42Keys82.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_e42Test84 : p34_e42Keys84.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_e42Test86 : p34_e42Keys86.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_e42Test88 : p34_e42Keys88.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_e42Test90 : p34_e42Keys90.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_e42Test92 : p34_e42Keys92.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_e42Test94 : p34_e42Keys94.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_e42Test96 : p34_e42Keys96.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_e42Test98 : p34_e42Keys98.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_e42Test100 : p34_e42Keys100.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_e42Test102 : p34_e42Keys102.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_e42Test104 : p34_e42Keys104.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_e42Test106 : p34_e42Keys106.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_e42Test108 : p34_e42Keys108.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_e42Test110 : p34_e42Keys110.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_e42Test112 : p34_e42Keys112.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_e42Test114 : p34_e42Keys114.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_e42Test116 : p34_e42Keys116.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_e42Test118 : p34_e42Keys118.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_e42Test120 : p34_e42Keys120.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_e42Test122 : p34_e42Keys122.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_e42Test124 : p34_e42Keys124.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_e42Test126 : p34_e42Keys126.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_e42Test128 : p34_e42Keys128.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_e42Test130 : p34_e42Keys130.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_e42Test132 : p34_e42Keys132.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_e42Test134 : p34_e42Keys134.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_e42Test136 : p34_e42Keys136.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_e42Test138 : p34_e42Keys138.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_e42Test140 : p34_e42Keys140.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_e42Test142 : p34_e42Keys142.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_e42Test144 : p34_e42Keys144.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_e42Test146 : p34_e42Keys146.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_e42Test148 : p34_e42Keys148.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_e42Test150 : p34_e42Keys150.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_e42Test152 : p34_e42Keys152.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_e42Test154 : p34_e42Keys154.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_e42Test156 : p34_e42Keys156.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_e42Test158 : p34_e42Keys158.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel
private def p34_e42Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_e42Test160 : p34_e42Keys160.all (acrossTest p34_e42 p34_e42Root) = true := by decide +kernel

theorem p34_e42_checked : AcrossChecked p34_e42 p34_e42Root := by
  apply across_of_test
  rw [show groups = p34_e42Keys0 ++ p34_e42Keys2 ++ p34_e42Keys4 ++ p34_e42Keys6 ++ p34_e42Keys8 ++ p34_e42Keys10 ++ p34_e42Keys12 ++ p34_e42Keys14 ++ p34_e42Keys16 ++ p34_e42Keys18 ++ p34_e42Keys20 ++ p34_e42Keys22 ++ p34_e42Keys24 ++ p34_e42Keys26 ++ p34_e42Keys28 ++ p34_e42Keys30 ++ p34_e42Keys32 ++ p34_e42Keys34 ++ p34_e42Keys36 ++ p34_e42Keys38 ++ p34_e42Keys40 ++ p34_e42Keys42 ++ p34_e42Keys44 ++ p34_e42Keys46 ++ p34_e42Keys48 ++ p34_e42Keys50 ++ p34_e42Keys52 ++ p34_e42Keys54 ++ p34_e42Keys56 ++ p34_e42Keys58 ++ p34_e42Keys60 ++ p34_e42Keys62 ++ p34_e42Keys64 ++ p34_e42Keys66 ++ p34_e42Keys68 ++ p34_e42Keys70 ++ p34_e42Keys72 ++ p34_e42Keys74 ++ p34_e42Keys76 ++ p34_e42Keys78 ++ p34_e42Keys80 ++ p34_e42Keys82 ++ p34_e42Keys84 ++ p34_e42Keys86 ++ p34_e42Keys88 ++ p34_e42Keys90 ++ p34_e42Keys92 ++ p34_e42Keys94 ++ p34_e42Keys96 ++ p34_e42Keys98 ++ p34_e42Keys100 ++ p34_e42Keys102 ++ p34_e42Keys104 ++ p34_e42Keys106 ++ p34_e42Keys108 ++ p34_e42Keys110 ++ p34_e42Keys112 ++ p34_e42Keys114 ++ p34_e42Keys116 ++ p34_e42Keys118 ++ p34_e42Keys120 ++ p34_e42Keys122 ++ p34_e42Keys124 ++ p34_e42Keys126 ++ p34_e42Keys128 ++ p34_e42Keys130 ++ p34_e42Keys132 ++ p34_e42Keys134 ++ p34_e42Keys136 ++ p34_e42Keys138 ++ p34_e42Keys140 ++ p34_e42Keys142 ++ p34_e42Keys144 ++ p34_e42Keys146 ++ p34_e42Keys148 ++ p34_e42Keys150 ++ p34_e42Keys152 ++ p34_e42Keys154 ++ p34_e42Keys156 ++ p34_e42Keys158 ++ p34_e42Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_e42Test0, p34_e42Test2, p34_e42Test4, p34_e42Test6, p34_e42Test8, p34_e42Test10, p34_e42Test12, p34_e42Test14, p34_e42Test16, p34_e42Test18, p34_e42Test20, p34_e42Test22, p34_e42Test24, p34_e42Test26, p34_e42Test28, p34_e42Test30, p34_e42Test32, p34_e42Test34, p34_e42Test36, p34_e42Test38, p34_e42Test40, p34_e42Test42, p34_e42Test44, p34_e42Test46, p34_e42Test48, p34_e42Test50, p34_e42Test52, p34_e42Test54, p34_e42Test56, p34_e42Test58, p34_e42Test60, p34_e42Test62, p34_e42Test64, p34_e42Test66, p34_e42Test68, p34_e42Test70, p34_e42Test72, p34_e42Test74, p34_e42Test76, p34_e42Test78, p34_e42Test80, p34_e42Test82, p34_e42Test84, p34_e42Test86, p34_e42Test88, p34_e42Test90, p34_e42Test92, p34_e42Test94, p34_e42Test96, p34_e42Test98, p34_e42Test100, p34_e42Test102, p34_e42Test104, p34_e42Test106, p34_e42Test108, p34_e42Test110, p34_e42Test112, p34_e42Test114, p34_e42Test116, p34_e42Test118, p34_e42Test120, p34_e42Test122, p34_e42Test124, p34_e42Test126, p34_e42Test128, p34_e42Test130, p34_e42Test132, p34_e42Test134, p34_e42Test136, p34_e42Test138, p34_e42Test140, p34_e42Test142, p34_e42Test144, p34_e42Test146, p34_e42Test148, p34_e42Test150, p34_e42Test152, p34_e42Test154, p34_e42Test156, p34_e42Test158, p34_e42Test160]

end Erdos151.Order67.Master
