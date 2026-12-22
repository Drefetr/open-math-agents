import order67_lean.master.AcrossCheck

/-! Integer prices for H = 34 at 54 ≤ E ≤ 82. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_e54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-3082821458,295699175,1990260580,0,3582352941,0,1774195049,[],[]⟩
 else ⟨0,0,0,0,3056358177,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,3016799057,565553884,0,3582352941,10520605723,3070588235,[],[]⟩
 else (if j < 57 then ⟨0,0,-11419889327,687484147,1271592179,0,3582352941,0,1447311620,[],[]⟩
 else ⟨-321349383930,0,0,0,565553884,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-16227334230,0,-7164705882,2715900925,565553884,0,3582352941,3960849375,2769690103,[],[]⟩
 else ⟨0,-56243266213,-2931168872,248848740,1756008404,0,3582352941,0,1493092437,[],[]⟩)
 else (if j < 62 then ⟨0,-323611599465,0,0,565553884,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-99330511276,-6033598115,2938656662,565553884,0,3582352941,4407696240,2992445840,[],[]⟩
 else ⟨-14436455069,0,-30978685751,2014413165,1363054310,0,3582352941,0,2865702769,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-151974691965,0,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨-18548372846,0,-14329411765,2528402887,565553884,0,3582352941,0,0,[(5,247621170)],[]⟩)
 else (if j < 117 then ⟨-1670202962,-66473409788,-13601849976,835101481,1329995766,0,3582352941,0,1653332541,[],[]⟩
 else (if j < 118 then ⟨-1374968293,-304836631171,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨-17446267180,-116684963177,-13198303997,2807109508,565553884,0,3582352941,0,2860898686,[(8,7860992)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-50824047127,-355536635,0,1704919823,0,3582352941,0,0,[],[]⟩
 else ⟨0,-154236907500,0,0,565553884,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-98541050438,-12067196230,2955739009,565553884,0,3582352941,0,3009528187,[(1,102025819)],[]⟩
 else (if j < 169 then ⟨-15772271050,0,-30886523541,1703762296,1508074038,0,3582352941,0,2700071628,[],[]⟩
 else ⟨-95516461310,0,0,0,565553884,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-21760824316,0,-21494117647,2452331455,565553884,0,3582352941,0,0,[(5,1019988360)],[]⟩
 else ⟨-7089647936,-76640766113,-19635131256,1034904237,1475015494,0,3582352941,0,1998155025,[],[]⟩)
 else (if j < 174 then ⟨-5293120945,-278225357574,0,0,565553884,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-19687390469,-105827788418,-20363009880,2609622054,565553884,0,3582352941,0,2663411231,[],[]⟩
 else ⟨-4001647753,-69462579282,-15996128101,1000411938,1475015494,0,3582352941,0,1963662726,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2749936587,-144161939207,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨-18412815618,-104808604920,-19231902112,2866770027,565553884,0,3582352941,0,2920559205,[],[]⟩)
 else (if j < 181 then ⟨0,-52246615823,-766089273,0,2130532567,0,3582352941,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-97778676845,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨0,-98673257835,-18100794344,3016799057,565553884,0,3582352941,0,3070588235,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-22545405527,0,-40503880967,2072776240,1264708293,0,3582352941,0,0,[],[]⟩
 else ⟨-67287345982,0,0,0,565553884,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-25591578771,0,-28658823529,2453547896,565553884,0,4686603925,0,0,[(7,1147760467)],[]⟩
 else (if j < 229 then ⟨-15762056900,-93349489932,-29812463170,1569025031,1586976678,0,3582352941,0,2644237004,[],[]⟩
 else ⟨-9211273598,-243777778672,0,0,565553884,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-22300033352,-106791042537,-27527715762,2458574548,565553884,0,3582352941,11287497024,0,[(11,1953429313)],[]⟩
 else ⟨-10498247082,-81400383669,-22275420503,1220715621,1586976678,0,3582352941,0,2295927593,[],[]⟩)
 else (if j < 234 then ⟨-6668089239,-130168818261,0,0,565553884,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-20377075267,-106378944819,-26396607994,2634674617,565553884,0,3582352941,0,2688463795,[(11,895888667)],[]⟩
 else ⟨-5725065860,-65855886251,-12863492519,705146253,1810454454,0,3582352941,0,2003836001,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-4124904880,-90603708552,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨-19150580017,-105554105255,-25265500227,2897832541,565553884,0,3582352941,0,2951621719,[],[]⟩)
 else (if j < 241 then ⟨0,-51742695298,-2972106641,149622061,1836071612,0,3911723485,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-69549561518,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨0,-98461835823,-24134392459,3006227957,565553884,0,3582352941,0,3060017135,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-28246303595,0,-48512883780,2307760633,1021342548,0,3582352941,0,2817338475,[],[]⟩
 else ⟨-50349876786,0,0,0,565553884,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-23652488746,-107594191005,-42070207749,2093696362,1150486308,0,3582352941,0,2732417964,[],[]⟩
 else (if j < 288 then ⟨-13129426250,-201493894466,0,69421383,565553884,0,0,0,0,[],[]⟩
 else ⟨-16057242370,-81955322828,-23641597149,1020573476,1698937863,0,3582352941,0,2207746633,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-10586241891,-112257544664,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨-9489484229,-65225072714,-13496657836,454939346,1698937863,0,3582352941,0,1642112502,[],[]⟩)
 else (if j < 294 then ⟨-8043057532,-80816638490,0,0,565553884,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-22869790634,-108197481124,-32430206109,2717335358,565553884,0,3582352941,0,2771124536,[],[]⟩
 else ⟨-5499873173,-55489002990,-7747875848,244632144,1665879319,0,3582352941,0,1398746757,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-5499873173,-63824593224,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨-24134392459,-108409301654,-31299098342,3016799057,565553884,0,3582352941,0,3070588235,[],[]⟩)
 else (if j < 301 then ⟨0,-47975666509,-1973586577,32199336,1632820775,0,3582352941,0,193196014,[],[]⟩
 else (if j < 302 then ⟨0,-52612092321,0,0,565553884,0,0,0,0,[],[]⟩
 else ⟨0,-98673257835,-30167990574,3016799057,565553884,0,3582352941,0,3070588235,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨2492668476,0,-44695042543,2472991848,960730960,565553884,3582352941,0,0,[],[]⟩
 else ⟨-4510722425,0,0,511764706,0,565553884,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨13934960780,-58902941368,-26074682340,1450910504,1465169223,565553884,3582352941,0,0,[],[]⟩
 else (if j < 344 then ⟨21448127161,-140722013283,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨18900064798,-50638723933,-19655934421,1238477695,1593225341,565553884,3582352941,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨24713768712,-69376747624,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨28153386648,-30888620732,-6975326102,490017658,1678664872,565553884,3600998580,0,0,[],[]⟩)
 else (if j < 352 then ⟨27979410263,-43071662422,0,511764706,0,565553884,0,0,0,[],[]⟩
 else (if j < 353 then ⟨33696958909,-19919744666,-465568641,205276319,1612547785,565553884,3582352941,0,0,[],[]⟩
 else ⟨31245051814,-28286299045,0,511764706,0,565553884,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨36495371764,-15980360122,2037511716,263679906,1574196199,565553884,3582352941,0,0,[],[]⟩
 else ⟨34510693365,-18108824399,0,511764706,0,565553884,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-15047868636,3826490778,429198687,1678664872,565553884,3582352941,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-10235294118,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨7106305527,0,-53924575881,2611139956,971212985,0,3582352941,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-53431418776,0,0,9047247726,0,565553884,0,0,0,[],[]⟩
 else (if j < 397 then ⟨3256589902,-82350849902,-46280050778,2449280544,1133072397,525639529,3582352941,0,0,[],[]⟩
 else ⟨27166949079,-123868562523,0,511764706,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨15187817341,-54007632394,-25098946183,1286253599,1429731894,565553884,3582352941,0,0,[],[]⟩
 else (if j < 404 then ⟨21383728490,-67641186433,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨21569731124,-42885403562,-17561225956,896719571,1817341876,565553884,3582352941,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨24649370041,-44459417835,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨26407788605,-35033038867,-12148385552,700167579,1850400419,565553884,4074876381,0,0,[],[]⟩)
 else (if j < 412 then ⟨27915011592,-30976036048,0,511764706,0,565553884,0,0,0,[],[]⟩
 else (if j < 413 then ⟨32025725419,-23506617231,-5736998442,406130671,1722344301,565553884,3897600645,0,0,[(3,271910314)],[]⟩
 else ⟨31180653142,-21579750356,0,511764706,0,565553884,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨34481683680,-20226447456,-3338215105,507341082,1651172429,565553884,3959611449,0,0,[(1,559792346)],[]⟩
 else ⟨34446294693,-14227012711,0,511764706,0,565553884,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-18224399608,-2477148377,642361602,1625529329,565553884,3837566384,0,0,[(3,68362035)],[]⟩
 else (if j < 452 then ⟨0,-6141176471,0,383823529,127941176,565553884,0,0,0,[],[]⟩
 else ⟨6491941743,-90163977711,-56550047176,2679885595,902467346,0,9661042154,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨23836908857,-118452755600,0,511764706,0,0,0,0,0,[],[]⟩
 else ⟨15462552973,-70431893155,-44392938612,1966764385,1615588556,0,7336554815,0,0,[],[]⟩)
 else (if j < 460 then ⟨27102550408,-59182261718,0,511764706,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨18671260532,-47463365493,-24340716877,1014361161,1657644421,479759987,5306511917,0,0,[],[]⟩
 else ⟨21319329819,-43280910817,0,511764706,0,565553884,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨21087158605,-41762165707,-20078235424,900261813,1799827023,565553884,5038225437,0,0,[],[]⟩
 else ⟨24584971369,-32000752940,0,511764706,0,565553884,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨26104535381,-33266584821,-14133891537,730024398,1637967611,565553884,4475927974,0,0,[],[]⟩
 else (if j < 472 then ⟨27850612920,-23718660224,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨31392076712,-23613973710,-10502920987,457003465,1752159999,565553884,4208908077,0,0,[(5,130640694)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨31116254471,-17108717896,0,511764706,0,565553884,0,0,0,[],[]⟩
 else ⟨34594008656,-19214687689,-9773724367,434858298,1905654014,565553884,4558043174,0,0,[],[]⟩)
 else (if j < 480 then ⟨26682040955,-10354310781,0,511764706,0,565553884,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-18870636225,-8320297009,625279256,1774158829,565553884,3890194840,0,0,[(5,23640639)],[]⟩
 else ⟨0,0,0,0,511764706,565553884,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-28414240922,-26076500338,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨-1172824271,-109450994643,0,3629931513,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-24227196754,-22719170593,0,0,0,3582352941,0,0,[],[]⟩
 else (if j < 520 then ⟨30555296677,-31465157804,0,72121588,0,0,0,0,0,[],[]⟩
 else ⟨0,-20515152832,-19929842405,0,0,0,3582352941,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨34397910935,-20179283115,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-16803108911,-18798734637,0,0,0,3582352941,0,0,[],[]⟩)
 else (if j < 528 then ⟨28152342746,-18219205336,0,0,0,565553884,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-13091064989,-17667626869,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨31506955336,-13478512552,0,27613528,0,565553884,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-9379021067,-16536519102,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨32221366317,-12369698670,0,365575891,0,565553884,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6679068250,-15405411334,0,0,0,3582352941,0,0,[],[]⟩
 else (if j < 540 then ⟨35328658827,-8079197458,0,385369521,0,565553884,0,0,0,[],[]⟩
 else ⟨0,-4524431070,-14274303567,0,0,0,3582352941,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,565553884,0,0,0,[],[]⟩
 else ⟨3505710574,-95317978380,0,3037064824,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-23854266240,-27094548287,0,0,0,3582352941,0,0,[],[]⟩
 else (if j < 580 then ⟨29551516205,-23114563326,0,189544313,334113851,0,0,0,0,[],[]⟩
 else ⟨0,-19384045065,-25963440519,0,0,0,3582352941,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨33825651812,-16207138826,0,12023170,1202608741,25729693,0,0,0,[],[]⟩
 else ⟨0,-15672001143,-24832332752,0,0,0,3582352941,0,0,[],[]⟩)
 else (if j < 588 then ⟨35716616607,-12278677840,0,0,1242175043,117658575,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-11959957221,-23701224984,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨32952225443,-13489092545,0,140857864,1354549190,424106688,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8247913299,-22570117217,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨30562192476,-12988579339,0,341624221,1144281958,565553884,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5547960482,-21439009449,0,0,0,3582352941,0,0,[],[]⟩
 else (if j < 600 then ⟨31318755620,-5083899620,0,0,1264809894,565553884,0,0,0,[],[]⟩
 else ⟨0,-4160970361,-20307901682,0,0,0,3582352941,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-2569497847,0,0,1290468077,565553884,0,0,0,[],[]⟩
 else ⟨35380635968,-24192577315,0,144575135,0,0,0,0,0,[],[⟨1,2,122,1299835065⟩]⟩)
 else (if j < 641 then ⟨0,-19294291559,-31997038634,0,0,0,3582352941,0,0,[],[]⟩
 else (if j < 644 then ⟨36665418227,-19707420501,0,0,0,0,0,0,0,[],[⟨1,2,122,417298780⟩,⟨2,1,286,719252445⟩]⟩
 else ⟨0,-14614866133,-30865930867,0,0,0,3582352941,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨38033710482,-16478704520,0,0,0,0,0,0,0,[],[⟨2,1,286,1029919033⟩]⟩
 else ⟨0,-10828849454,-29734823099,0,0,0,3582352941,0,0,[],[]⟩)
 else (if j < 652 then ⟨27458137294,-12359028390,0,0,0,544496789,0,0,0,[],[⟨2,1,286,757670638⟩]⟩
 else (if j < 653 then ⟨0,-7116805532,-28603715331,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨31806516802,-6863619128,0,0,0,370649190,0,0,0,[],[⟨2,1,286,671110561⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-5184499773,-27472607564,0,0,0,3582352941,0,0,[],[]⟩
 else ⟨29199358903,-6914034159,0,0,0,565553884,0,0,0,[],[⟨2,1,286,738424694⟩]⟩)
 else (if j < 661 then ⟨0,-3797509653,-26341499796,0,0,0,3582352941,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-4279697076,0,0,0,565553884,0,0,0,[],[⟨2,1,286,700696980⟩]⟩
 else ⟨33052305734,-21431496195,0,0,0,0,0,0,0,[],[⟨1,2,156,845218504⟩,⟨1,1,162,1297931115⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨36450181459,-17145196956,0,0,0,0,0,0,0,[],[⟨1,2,156,1866138629⟩,⟨1,1,162,277010990⟩]⟩
 else ⟨34494385386,-13692013262,0,0,0,0,0,0,0,[],[⟨1,1,162,2226461174⟩]⟩)
 else (if j < 717 then ⟨22833305487,-9572337132,0,0,0,565553884,0,0,0,[],[⟨1,1,162,1485906179⟩]⟩
 else (if j < 721 then ⟨20992600897,-10466090360,0,0,1829650374,565553884,0,0,0,[],[]⟩
 else ⟨0,-7718568220,0,0,1656375837,565553884,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨26613671297,-24340109546,0,0,0,0,0,0,0,[],[⟨1,2,186,2434010955⟩]⟩
 else (if j < 769 then ⟨26240038942,-26005360849,0,3209016,0,0,0,0,0,[],[⟨1,2,186,3022106174⟩]⟩
 else ⟨28114665692,-20851694611,0,0,0,0,0,0,0,[],[⟨1,2,186,2814621525⟩]⟩))
 else (if j < 777 then ⟨28554422666,-19995832840,0,47892143,0,0,0,0,0,[],[⟨1,2,186,2968728348⟩]⟩
 else (if j < 781 then ⟨12544658778,-8714925268,0,0,0,0,0,0,0,[],[⟨1,2,186,2217683114⟩]⟩
 else ⟨0,-7631909103,0,47892143,0,0,0,0,0,[],[⟨1,2,186,2085590939⟩]⟩))))))))

def p34_e54 : Book := ⟨34,true,false,-81946887341,-415664712123,29083791719,27245258208,46974411595,5078298861950,565553884,511764706,⟨89,22,14,0,0,0,1,39⟩,p34_e54Rates⟩
def p34_e54Root : AcrossRates := ⟨0,259676712,-11819130261,14935250802,-2077413694,7790301353,5,82⟩

theorem p34_e54_upper : weightedUpper p34_e54 = -198368995564 := by decide +kernel

theorem p34_e54_private : PrivOK p34_e54 := by
  have a : groups.all (fun p => (p34_e54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_e54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_e54Test0 : p34_e54Keys0.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_e54Test2 : p34_e54Keys2.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_e54Test4 : p34_e54Keys4.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_e54Test6 : p34_e54Keys6.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_e54Test8 : p34_e54Keys8.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_e54Test10 : p34_e54Keys10.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_e54Test12 : p34_e54Keys12.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_e54Test14 : p34_e54Keys14.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_e54Test16 : p34_e54Keys16.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_e54Test18 : p34_e54Keys18.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_e54Test20 : p34_e54Keys20.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_e54Test22 : p34_e54Keys22.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_e54Test24 : p34_e54Keys24.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_e54Test26 : p34_e54Keys26.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_e54Test28 : p34_e54Keys28.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_e54Test30 : p34_e54Keys30.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_e54Test32 : p34_e54Keys32.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_e54Test34 : p34_e54Keys34.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_e54Test36 : p34_e54Keys36.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_e54Test38 : p34_e54Keys38.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_e54Test40 : p34_e54Keys40.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_e54Test42 : p34_e54Keys42.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_e54Test44 : p34_e54Keys44.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_e54Test46 : p34_e54Keys46.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_e54Test48 : p34_e54Keys48.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_e54Test50 : p34_e54Keys50.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_e54Test52 : p34_e54Keys52.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_e54Test54 : p34_e54Keys54.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_e54Test56 : p34_e54Keys56.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_e54Test58 : p34_e54Keys58.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_e54Test60 : p34_e54Keys60.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_e54Test62 : p34_e54Keys62.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_e54Test64 : p34_e54Keys64.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_e54Test66 : p34_e54Keys66.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_e54Test68 : p34_e54Keys68.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_e54Test70 : p34_e54Keys70.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_e54Test72 : p34_e54Keys72.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_e54Test74 : p34_e54Keys74.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_e54Test76 : p34_e54Keys76.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_e54Test78 : p34_e54Keys78.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_e54Test80 : p34_e54Keys80.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_e54Test82 : p34_e54Keys82.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_e54Test84 : p34_e54Keys84.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_e54Test86 : p34_e54Keys86.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_e54Test88 : p34_e54Keys88.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_e54Test90 : p34_e54Keys90.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_e54Test92 : p34_e54Keys92.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_e54Test94 : p34_e54Keys94.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_e54Test96 : p34_e54Keys96.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_e54Test98 : p34_e54Keys98.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_e54Test100 : p34_e54Keys100.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_e54Test102 : p34_e54Keys102.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_e54Test104 : p34_e54Keys104.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_e54Test106 : p34_e54Keys106.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_e54Test108 : p34_e54Keys108.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_e54Test110 : p34_e54Keys110.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_e54Test112 : p34_e54Keys112.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_e54Test114 : p34_e54Keys114.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_e54Test116 : p34_e54Keys116.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_e54Test118 : p34_e54Keys118.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_e54Test120 : p34_e54Keys120.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_e54Test122 : p34_e54Keys122.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_e54Test124 : p34_e54Keys124.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_e54Test126 : p34_e54Keys126.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_e54Test128 : p34_e54Keys128.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_e54Test130 : p34_e54Keys130.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_e54Test132 : p34_e54Keys132.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_e54Test134 : p34_e54Keys134.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_e54Test136 : p34_e54Keys136.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_e54Test138 : p34_e54Keys138.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_e54Test140 : p34_e54Keys140.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_e54Test142 : p34_e54Keys142.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_e54Test144 : p34_e54Keys144.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_e54Test146 : p34_e54Keys146.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_e54Test148 : p34_e54Keys148.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_e54Test150 : p34_e54Keys150.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_e54Test152 : p34_e54Keys152.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_e54Test154 : p34_e54Keys154.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_e54Test156 : p34_e54Keys156.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_e54Test158 : p34_e54Keys158.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel
private def p34_e54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_e54Test160 : p34_e54Keys160.all (acrossTest p34_e54 p34_e54Root) = true := by decide +kernel

theorem p34_e54_checked : AcrossChecked p34_e54 p34_e54Root := by
  apply across_of_test
  rw [show groups = p34_e54Keys0 ++ p34_e54Keys2 ++ p34_e54Keys4 ++ p34_e54Keys6 ++ p34_e54Keys8 ++ p34_e54Keys10 ++ p34_e54Keys12 ++ p34_e54Keys14 ++ p34_e54Keys16 ++ p34_e54Keys18 ++ p34_e54Keys20 ++ p34_e54Keys22 ++ p34_e54Keys24 ++ p34_e54Keys26 ++ p34_e54Keys28 ++ p34_e54Keys30 ++ p34_e54Keys32 ++ p34_e54Keys34 ++ p34_e54Keys36 ++ p34_e54Keys38 ++ p34_e54Keys40 ++ p34_e54Keys42 ++ p34_e54Keys44 ++ p34_e54Keys46 ++ p34_e54Keys48 ++ p34_e54Keys50 ++ p34_e54Keys52 ++ p34_e54Keys54 ++ p34_e54Keys56 ++ p34_e54Keys58 ++ p34_e54Keys60 ++ p34_e54Keys62 ++ p34_e54Keys64 ++ p34_e54Keys66 ++ p34_e54Keys68 ++ p34_e54Keys70 ++ p34_e54Keys72 ++ p34_e54Keys74 ++ p34_e54Keys76 ++ p34_e54Keys78 ++ p34_e54Keys80 ++ p34_e54Keys82 ++ p34_e54Keys84 ++ p34_e54Keys86 ++ p34_e54Keys88 ++ p34_e54Keys90 ++ p34_e54Keys92 ++ p34_e54Keys94 ++ p34_e54Keys96 ++ p34_e54Keys98 ++ p34_e54Keys100 ++ p34_e54Keys102 ++ p34_e54Keys104 ++ p34_e54Keys106 ++ p34_e54Keys108 ++ p34_e54Keys110 ++ p34_e54Keys112 ++ p34_e54Keys114 ++ p34_e54Keys116 ++ p34_e54Keys118 ++ p34_e54Keys120 ++ p34_e54Keys122 ++ p34_e54Keys124 ++ p34_e54Keys126 ++ p34_e54Keys128 ++ p34_e54Keys130 ++ p34_e54Keys132 ++ p34_e54Keys134 ++ p34_e54Keys136 ++ p34_e54Keys138 ++ p34_e54Keys140 ++ p34_e54Keys142 ++ p34_e54Keys144 ++ p34_e54Keys146 ++ p34_e54Keys148 ++ p34_e54Keys150 ++ p34_e54Keys152 ++ p34_e54Keys154 ++ p34_e54Keys156 ++ p34_e54Keys158 ++ p34_e54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_e54Test0, p34_e54Test2, p34_e54Test4, p34_e54Test6, p34_e54Test8, p34_e54Test10, p34_e54Test12, p34_e54Test14, p34_e54Test16, p34_e54Test18, p34_e54Test20, p34_e54Test22, p34_e54Test24, p34_e54Test26, p34_e54Test28, p34_e54Test30, p34_e54Test32, p34_e54Test34, p34_e54Test36, p34_e54Test38, p34_e54Test40, p34_e54Test42, p34_e54Test44, p34_e54Test46, p34_e54Test48, p34_e54Test50, p34_e54Test52, p34_e54Test54, p34_e54Test56, p34_e54Test58, p34_e54Test60, p34_e54Test62, p34_e54Test64, p34_e54Test66, p34_e54Test68, p34_e54Test70, p34_e54Test72, p34_e54Test74, p34_e54Test76, p34_e54Test78, p34_e54Test80, p34_e54Test82, p34_e54Test84, p34_e54Test86, p34_e54Test88, p34_e54Test90, p34_e54Test92, p34_e54Test94, p34_e54Test96, p34_e54Test98, p34_e54Test100, p34_e54Test102, p34_e54Test104, p34_e54Test106, p34_e54Test108, p34_e54Test110, p34_e54Test112, p34_e54Test114, p34_e54Test116, p34_e54Test118, p34_e54Test120, p34_e54Test122, p34_e54Test124, p34_e54Test126, p34_e54Test128, p34_e54Test130, p34_e54Test132, p34_e54Test134, p34_e54Test136, p34_e54Test138, p34_e54Test140, p34_e54Test142, p34_e54Test144, p34_e54Test146, p34_e54Test148, p34_e54Test150, p34_e54Test152, p34_e54Test154, p34_e54Test156, p34_e54Test158, p34_e54Test160]

end Erdos151.Order67.Master
