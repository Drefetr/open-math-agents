import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 18 ≤ E ≤ 20. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_q13Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,823013939,0,823912553,0,0,[(10,1249406979)],[]⟩
 else ⟨0,0,0,0,4933485216,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,898614,823013939,0,823912553,0,5391682,[(10,1316418694)],[]⟩
 else (if j < 57 then ⟨0,0,-1646027878,0,823013939,0,823912553,0,0,[(8,1333845583)],[]⟩
 else ⟨-485704708439,0,0,0,823013939,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-1647825105,0,823013939,0,823912553,564912016,0,[(9,1249406979)],[]⟩
 else ⟨0,-64364312450,0,0,823013939,0,823912553,0,0,[(9,323464468),(10,925942511)],[]⟩)
 else (if j < 62 then ⟨0,-497875890092,0,0,823013939,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-64364312450,-1797227,0,823013939,0,834845774,0,0,[(9,1353287940)],[]⟩
 else ⟨-1647825105,0,-3293852984,0,823013939,0,905898003,0,0,[(7,1167421529)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-214413604140,0,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨-1647825105,0,-3295650211,0,823013939,0,1370497776,0,0,[(8,1022617105)],[]⟩)
 else (if j < 117 then ⟨0,-68799297460,-1646027878,0,823013939,0,823912553,0,0,[(7,1381427734)],[]⟩
 else (if j < 118 then ⟨0,-442972478596,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨0,-68799297460,-1649622333,0,823013939,0,1055035122,0,0,[(8,1210097188)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-63598476655,0,0,823013939,0,823912553,0,0,[(7,441411664),(10,807995316)],[]⟩
 else ⟨0,-228558874456,0,0,823013939,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-63598476655,-3594454,0,823013939,0,845790974,0,0,[(8,1397577271)],[]⟩
 else (if j < 169 then ⟨-3295650211,0,-4941678089,0,823013939,0,1127796741,0,0,[(6,945522791)],[]⟩
 else ⟨-123983236041,0,0,0,823013939,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-3295650211,0,-4943475316,0,823013939,0,1710976665,0,0,[(7,811731840)],[]⟩
 else ⟨-1647825105,-74322126380,-3293852984,0,823013939,0,878122835,0,0,[(6,1195196697)],[]⟩)
 else (if j < 174 then ⟨-157096282813,-73876501473,0,0,823013939,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1647825105,-74322126380,-3297447438,0,823013939,0,1273803354,0,0,[(7,1025994792)],[]⟩
 else ⟨0,-68576485007,-1646027878,0,823013939,0,823912553,0,0,[(6,1444870603)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-202094213039,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨0,-68576485007,-1651419560,0,823013939,0,973223918,0,0,[(7,1240257744)],[]⟩)
 else (if j < 181 then ⟨0,-62839829770,0,0,823013939,0,2249939331,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-140102595019,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨0,-62850613133,-5391682,898614,823013939,0,823912553,0,5391682,[(7,1445005771)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-4943475316,0,-6589503194,0,823013939,0,1438454975,0,0,[(5,634864557)],[]⟩
 else ⟨-78768051991,0,0,0,823013939,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-4943475316,0,-6591300422,0,823013939,0,2361075367,0,0,[(8,397913615)],[]⟩
 else (if j < 229 then ⟨-3295650211,-78004012327,-4941678089,0,823013939,0,1138846288,0,0,[(5,934473244)],[]⟩
 else ⟨-3295650211,-323278704972,0,0,823013939,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-3295650211,-78004012327,-4945272544,0,823013939,0,1741174958,0,0,[(6,780524931)],[]⟩
 else ⟨-1647825105,-74099313927,-3293852984,0,823013939,0,839237600,0,0,[(5,1234081932)],[]⟩)
 else (if j < 234 then ⟨-1647825105,-173981726517,0,0,823013939,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-1647825105,-74099313927,-3299244665,0,823013939,0,823912553,17597674472,0,[(6,3963444120)],[]⟩
 else ⟨0,-68353672553,-1646027878,0,823013939,0,1868511864,0,0,[(6,1277476440)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-123117516961,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨0,-68353672553,-1653216787,0,823013939,0,823912553,4872378607,0,[(6,2091935844)],[]⟩)
 else (if j < 241 then ⟨0,-62617017316,0,0,823013939,0,1789904166,0,0,[(6,1448278050)],[]⟩
 else (if j < 242 then ⟨0,-96861499631,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨0,-62617017316,-7188909,0,823013939,0,830884615,0,0,[(6,1450674353)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-6591300422,0,-8237328300,0,823013939,0,1848149923,0,0,[(3,225169609)],[]⟩
 else ⟨-51638941561,0,0,0,823013939,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-4943475316,-82941487054,-6589503194,0,823013939,0,1348802111,0,0,[(3,724517421)],[]⟩
 else (if j < 288 then ⟨-4943475316,-258488342843,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨-3295650211,-78004012327,-4941678089,0,823013939,0,1155420607,0,0,[(4,917898925)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-3295650211,-144221414889,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨-1647825105,-73881893155,-3295650211,0,823912553,0,823912553,0,0,[(4,1075598534),(5,173808445)],[]⟩)
 else (if j < 294 then ⟨-1647825105,-105033888834,0,0,823013939,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1647825105,-73876501473,-3301041893,0,823013939,0,1052961261,5023160207,0,[(10,1020358271)],[]⟩
 else ⟨0,-68136251782,-1647825105,0,823912553,0,823912553,0,0,[(5,1249406979)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-65941412613,-68130860100,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨-7188909,-68150629600,-1655014014,898614,823013939,0,823912553,6247034897,5391682,[(10,1249406979)],[]⟩)
 else (if j < 301 then ⟨0,-62396361536,-1797227,179723,823013939,0,872939530,0,1078336,[(5,1200380002)],[]⟩
 else (if j < 302 then ⟨0,-71706477863,0,0,823013939,0,0,0,0,[],[]⟩
 else ⟨0,-62404988226,-8986136,898614,823013939,0,823912553,6486418657,5391682,[(10,1249406979)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨28743208704,0,-27902612453,1531624149,541695384,823013939,1933756467,0,0,[(2,139563065)],[]⟩
 else ⟨-14050440701,0,0,898614,0,823013939,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨30396425491,-54914962411,-26247598439,1530725535,542593997,823013939,1181140294,0,0,[(2,892179238)],[]⟩
 else (if j < 344 then ⟨48647682674,-296501943998,0,898614,0,380222056,0,0,0,[],[]⟩
 else ⟨33299522228,-47181890284,-23030234487,1373591928,699727605,823013939,1122180562,0,0,[(4,951138970)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨39673894277,-141823855469,0,898614,0,823013939,0,0,0,[],[]⟩
 else ⟨35860747945,-41497824538,-20467211542,1259192198,814127334,823013939,823912553,0,0,[(4,1420406575)],[]⟩)
 else (if j < 352 then ⟨41319922155,-88353409914,0,898614,0,823013939,0,0,0,[],[]⟩
 else (if j < 353 then ⟨40474044294,-30487126635,-15852117966,888283639,1185035893,823013939,1603879321,0,0,[(4,2121192514)],[]⟩
 else ⟨42965950033,-60542237768,0,898614,0,823013939,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨43532041802,-23165334094,-12737939900,711787435,1334340432,823013939,1348473614,0,0,[(4,2353863717)],[]⟩
 else ⟨44611977912,-43197123329,0,898614,0,823013939,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-18638272271,-11143060344,711607712,1361711820,823013939,823912553,0,0,[(3,1249406979)],[]⟩
 else (if j < 392 then ⟨0,-31085037744,0,898614,0,823013939,0,0,0,[],[]⟩
 else ⟨38974238391,0,-37966494676,1692974900,380344632,0,5949930548,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨12950173074,0,0,898614,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨31524989489,-59829118007,-29303616858,1530725535,542593997,649579481,2073319532,0,0,[],[]⟩
 else ⟨54156876563,-253296825575,0,898614,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨31653134904,-51458023048,-24678059592,1373591928,699727605,823013939,1638072225,0,0,[(3,435247307)],[]⟩
 else (if j < 404 then ⟨48647682674,-117353257915,0,898614,0,380222056,0,0,0,[],[]⟩
 else ⟨35190004565,-42140518612,-21139392704,1137236705,936082827,823013939,2074661881,0,0,[(3,1304848434)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨39673894277,-74608790478,0,898614,0,823013939,0,0,0,[],[]⟩
 else ⟨40241064382,-31935523568,-16086535660,711607712,1361711820,823013939,1653084527,0,0,[(3,2230886601)],[]⟩)
 else (if j < 412 then ⟨41319922155,-51803244725,0,898614,0,823013939,0,0,0,[],[]⟩
 else (if j < 413 then ⟨41897827965,-27243801981,-14438710555,711607712,1361711820,822342958,1318778257,0,0,[(3,2304772142)],[]⟩
 else ⟨42965950033,-37259157778,0,898614,0,823013939,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨43533120138,-22784911335,-12790885449,711607712,1361711820,823013939,823912553,0,0,[(2,1923799528),(3,978701636)],[]⟩
 else ⟨44611977912,-27014423854,0,898614,0,823013939,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-17928005282,-10850587622,662862259,1410457273,823013939,823912553,0,0,[(2,2655635067),(3,303265573)],[]⟩
 else (if j < 452 then ⟨0,-19226463086,0,898614,0,823013939,0,0,0,[],[]⟩
 else ⟨41335682809,-60827996084,-33951639390,1397569695,658970344,0,5487945323,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-55563389150,-350207271274,0,13509953690,0,0,0,0,0,[],[]⟩
 else ⟨49253778526,-38887513680,-21495045975,613561215,1459758317,0,4273390526,0,0,[],[]⟩)
 else (if j < 460 then ⟨54155079336,-96732351353,0,898614,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨42728281580,-36295553568,-19102432969,664982229,1408337303,485009795,2645345500,0,0,[(2,976366334)],[]⟩
 else ⟨54004229769,-57521201131,0,898614,0,112304840,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨43320942569,-31143099809,-16557802795,515514717,1557804815,625578981,1393926349,0,0,[(2,2094238996)],[]⟩
 else ⟨39673894277,-41988302313,0,898614,0,823013939,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨41620149239,-30018952703,-15741315139,654070959,1419248573,765477186,823912553,0,0,[(2,2209093197)],[]⟩
 else (if j < 472 then ⟨41319922155,-31498064149,0,898614,0,823013939,0,0,0,[],[]⟩
 else ⟨45966305157,-22554041665,-13171375848,500385261,1572934271,661207923,823912553,0,0,[(2,1818832971)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨42965950033,-23382178336,0,898614,0,823013939,0,0,0,[],[]⟩
 else ⟨47604185939,-18196763132,-11528942424,501283875,1572035657,661435555,984963221,0,0,[(2,1537969679)],[]⟩)
 else (if j < 480 then ⟨44611977912,-16865416131,0,898614,0,823013939,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-17711902644,-10854613512,663533240,1409786292,823013939,1528005903,0,0,[(2,1579807891)],[]⟩
 else ⟨0,-11566337507,0,898614,0,823013939,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-30747943946,-21403312466,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨-11035177864,-216617245733,0,7943702625,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-26282343484,-19757284588,0,0,0,2073319532,0,0,[],[]⟩
 else (if j < 520 then ⟨54160471018,-47821760458,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-21816743022,-18111256710,0,0,0,2073319532,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨55806498896,-30122476198,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-17351142561,-16465228832,0,0,0,2073319532,0,0,[],[]⟩)
 else (if j < 528 then ⟨39673894277,-24373923031,0,0,0,823013939,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-13004363619,-14819200953,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨39016427607,-17378000827,0,0,0,823013939,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-9035076098,-13173173075,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨41391134656,-13008549309,0,0,0,823013939,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5065788578,-11527145197,0,0,0,2073319532,0,0,[],[]⟩
 else (if j < 540 then ⟨39776352767,-8639097792,0,0,0,823013939,0,0,0,[],[]⟩
 else ⟨0,-1096501057,-9881117319,0,0,0,2073319532,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-5599475920,0,0,0,823013939,0,0,0,[],[]⟩
 else ⟨-17655997801,-236474313864,0,8771080464,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-25963382086,-19759081815,0,0,0,2073319532,0,0,[],[]⟩
 else (if j < 580 then ⟨48753305427,-37453872636,0,675671045,265204667,0,0,0,0,[],[]⟩
 else ⟨0,-21497781625,-18113053937,0,0,0,2073319532,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨54022202041,-17984215067,0,0,726744174,111406227,0,0,0,[],[]⟩
 else ⟨0,-17032181163,-16467026059,0,0,0,2073319532,0,0,[],[]⟩)
 else (if j < 588 then ⟨52946945291,-15113059036,0,0,1450301916,247470458,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-12566580702,-14820998181,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨54004361414,-11155635747,0,0,1535489620,276901046,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8100980240,-13174970302,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨53828739168,-8190593595,0,17951983,1585894019,364393155,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-3962582922,-11528942424,0,0,0,2073319532,0,0,[],[]⟩
 else (if j < 600 then ⟨47554859254,-5029125202,0,0,1629829427,463500509,0,0,0,[],[]⟩
 else ⟨0,0,-9882914546,0,0,0,2073319532,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-5692861699,0,0,1135754889,823013939,0,0,0,[],[]⟩
 else ⟨58360610383,-32690047299,0,450595546,0,0,0,0,0,[],[⟨1,2,122,1301416364⟩]⟩)
 else (if j < 641 then ⟨0,-21178820227,-18114851164,0,0,0,2073319532,0,0,[],[]⟩
 else (if j < 644 then ⟨58926303716,-22003804582,0,0,0,0,0,0,0,[],[⟨2,1,286,1041133092⟩]⟩
 else ⟨0,-16713219766,-16468823286,0,0,0,2073319532,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨58426816140,-15613294866,0,0,0,111406227,0,0,0,[],[⟨2,1,286,920127816⟩]⟩
 else ⟨0,-12247619304,-14822795408,0,0,0,2073319532,0,0,[],[]⟩)
 else (if j < 652 then ⟨54235343100,-11709971150,0,0,0,382917897,0,0,0,[],[⟨2,1,286,784371980⟩]⟩
 else (if j < 653 then ⟨0,-7782018843,-13176767530,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨56883507183,-6695387305,0,0,0,323417251,0,0,0,[],[⟨2,1,286,721746407⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-3316418381,-11530739651,0,0,0,2073319532,0,0,[],[]⟩
 else ⟨50264087408,-3343757407,0,0,0,393488830,0,0,0,[],[⟨2,1,286,709473237⟩]⟩)
 else (if j < 661 then ⟨0,0,-9884711773,0,0,0,2073319532,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1596672446,0,0,0,551602828,0,0,0,[],[⟨2,1,286,573216373⟩]⟩
 else ⟨58542716508,-22114320597,0,61157508,448320748,0,0,0,0,[],[⟨1,1,162,1616333293⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨61131770406,-15613294866,0,0,109344201,0,0,0,0,[],[⟨1,1,162,1842317657⟩]⟩
 else ⟨60992549290,-11715469884,0,0,0,111406227,0,0,0,[],[⟨1,1,162,1840942973⟩]⟩)
 else (if j < 717 then ⟨56858226897,-10272193219,0,25619089,1978196961,211205625,0,0,0,[],[]⟩
 else (if j < 721 then ⟨49862533675,-6644085627,0,0,2138066382,157133607,0,0,0,[],[]⟩
 else ⟨0,-5040257778,0,0,2069962601,232484684,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨56607476633,-24687373635,0,0,0,0,0,0,0,[],[⟨1,2,186,2468737363⟩]⟩
 else (if j < 769 then ⟨57345135050,-21693527381,0,0,0,0,0,0,0,[],[⟨1,2,186,2582283546⟩]⟩
 else ⟨56414871887,-20784583102,0,0,0,0,0,0,0,[],[⟨1,2,186,2904319926⟩]⟩))
 else (if j < 777 then ⟨55985736053,-19641573430,0,0,0,0,0,0,0,[],[⟨1,2,186,3163715390⟩]⟩
 else (if j < 781 then ⟨44421148775,-10858788860,0,0,0,0,0,0,0,[],[⟨1,2,186,2630512256⟩]⟩
 else ⟨0,-7145923526,0,0,0,0,0,0,0,[],[⟨1,2,186,2365307589⟩]⟩))))))))

def p33_q13 : Book := ⟨33,true,false,247438995287,-651220048557,38856190865,7188909,37729227488,2358146610780,823013939,898614,⟨435,15,10,1,0,0,0,0⟩,p33_q13Rates⟩
def p33_q13Root : AcrossRates := ⟨493522165,191806590,6905037235,-1716880151,-481171683,8252432537,6,20⟩

theorem p33_q13_upper : weightedUpper p33_q13 = -5351753841 := by decide +kernel

theorem p33_q13_private : PrivOK p33_q13 := by
  have a : groups.all (fun p => (p33_q13.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_q13Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_q13Test0 : p33_q13Keys0.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_q13Test2 : p33_q13Keys2.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_q13Test4 : p33_q13Keys4.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_q13Test6 : p33_q13Keys6.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_q13Test8 : p33_q13Keys8.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_q13Test10 : p33_q13Keys10.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_q13Test12 : p33_q13Keys12.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_q13Test14 : p33_q13Keys14.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_q13Test16 : p33_q13Keys16.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_q13Test18 : p33_q13Keys18.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_q13Test20 : p33_q13Keys20.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_q13Test22 : p33_q13Keys22.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_q13Test24 : p33_q13Keys24.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_q13Test26 : p33_q13Keys26.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_q13Test28 : p33_q13Keys28.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_q13Test30 : p33_q13Keys30.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_q13Test32 : p33_q13Keys32.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_q13Test34 : p33_q13Keys34.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_q13Test36 : p33_q13Keys36.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_q13Test38 : p33_q13Keys38.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_q13Test40 : p33_q13Keys40.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_q13Test42 : p33_q13Keys42.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_q13Test44 : p33_q13Keys44.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_q13Test46 : p33_q13Keys46.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_q13Test48 : p33_q13Keys48.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_q13Test50 : p33_q13Keys50.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_q13Test52 : p33_q13Keys52.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_q13Test54 : p33_q13Keys54.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_q13Test56 : p33_q13Keys56.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_q13Test58 : p33_q13Keys58.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_q13Test60 : p33_q13Keys60.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_q13Test62 : p33_q13Keys62.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_q13Test64 : p33_q13Keys64.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_q13Test66 : p33_q13Keys66.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_q13Test68 : p33_q13Keys68.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_q13Test70 : p33_q13Keys70.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_q13Test72 : p33_q13Keys72.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_q13Test74 : p33_q13Keys74.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_q13Test76 : p33_q13Keys76.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_q13Test78 : p33_q13Keys78.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_q13Test80 : p33_q13Keys80.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_q13Test82 : p33_q13Keys82.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_q13Test84 : p33_q13Keys84.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_q13Test86 : p33_q13Keys86.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_q13Test88 : p33_q13Keys88.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_q13Test90 : p33_q13Keys90.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_q13Test92 : p33_q13Keys92.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_q13Test94 : p33_q13Keys94.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_q13Test96 : p33_q13Keys96.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_q13Test98 : p33_q13Keys98.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_q13Test100 : p33_q13Keys100.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_q13Test102 : p33_q13Keys102.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_q13Test104 : p33_q13Keys104.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_q13Test106 : p33_q13Keys106.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_q13Test108 : p33_q13Keys108.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_q13Test110 : p33_q13Keys110.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_q13Test112 : p33_q13Keys112.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_q13Test114 : p33_q13Keys114.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_q13Test116 : p33_q13Keys116.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_q13Test118 : p33_q13Keys118.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_q13Test120 : p33_q13Keys120.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_q13Test122 : p33_q13Keys122.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_q13Test124 : p33_q13Keys124.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_q13Test126 : p33_q13Keys126.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_q13Test128 : p33_q13Keys128.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_q13Test130 : p33_q13Keys130.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_q13Test132 : p33_q13Keys132.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_q13Test134 : p33_q13Keys134.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_q13Test136 : p33_q13Keys136.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_q13Test138 : p33_q13Keys138.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_q13Test140 : p33_q13Keys140.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_q13Test142 : p33_q13Keys142.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_q13Test144 : p33_q13Keys144.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_q13Test146 : p33_q13Keys146.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_q13Test148 : p33_q13Keys148.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_q13Test150 : p33_q13Keys150.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_q13Test152 : p33_q13Keys152.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_q13Test154 : p33_q13Keys154.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_q13Test156 : p33_q13Keys156.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_q13Test158 : p33_q13Keys158.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel
private def p33_q13Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_q13Test160 : p33_q13Keys160.all (acrossTest p33_q13 p33_q13Root) = true := by decide +kernel

theorem p33_q13_checked : AcrossChecked p33_q13 p33_q13Root := by
  apply across_of_test
  rw [show groups = p33_q13Keys0 ++ p33_q13Keys2 ++ p33_q13Keys4 ++ p33_q13Keys6 ++ p33_q13Keys8 ++ p33_q13Keys10 ++ p33_q13Keys12 ++ p33_q13Keys14 ++ p33_q13Keys16 ++ p33_q13Keys18 ++ p33_q13Keys20 ++ p33_q13Keys22 ++ p33_q13Keys24 ++ p33_q13Keys26 ++ p33_q13Keys28 ++ p33_q13Keys30 ++ p33_q13Keys32 ++ p33_q13Keys34 ++ p33_q13Keys36 ++ p33_q13Keys38 ++ p33_q13Keys40 ++ p33_q13Keys42 ++ p33_q13Keys44 ++ p33_q13Keys46 ++ p33_q13Keys48 ++ p33_q13Keys50 ++ p33_q13Keys52 ++ p33_q13Keys54 ++ p33_q13Keys56 ++ p33_q13Keys58 ++ p33_q13Keys60 ++ p33_q13Keys62 ++ p33_q13Keys64 ++ p33_q13Keys66 ++ p33_q13Keys68 ++ p33_q13Keys70 ++ p33_q13Keys72 ++ p33_q13Keys74 ++ p33_q13Keys76 ++ p33_q13Keys78 ++ p33_q13Keys80 ++ p33_q13Keys82 ++ p33_q13Keys84 ++ p33_q13Keys86 ++ p33_q13Keys88 ++ p33_q13Keys90 ++ p33_q13Keys92 ++ p33_q13Keys94 ++ p33_q13Keys96 ++ p33_q13Keys98 ++ p33_q13Keys100 ++ p33_q13Keys102 ++ p33_q13Keys104 ++ p33_q13Keys106 ++ p33_q13Keys108 ++ p33_q13Keys110 ++ p33_q13Keys112 ++ p33_q13Keys114 ++ p33_q13Keys116 ++ p33_q13Keys118 ++ p33_q13Keys120 ++ p33_q13Keys122 ++ p33_q13Keys124 ++ p33_q13Keys126 ++ p33_q13Keys128 ++ p33_q13Keys130 ++ p33_q13Keys132 ++ p33_q13Keys134 ++ p33_q13Keys136 ++ p33_q13Keys138 ++ p33_q13Keys140 ++ p33_q13Keys142 ++ p33_q13Keys144 ++ p33_q13Keys146 ++ p33_q13Keys148 ++ p33_q13Keys150 ++ p33_q13Keys152 ++ p33_q13Keys154 ++ p33_q13Keys156 ++ p33_q13Keys158 ++ p33_q13Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_q13Test0, p33_q13Test2, p33_q13Test4, p33_q13Test6, p33_q13Test8, p33_q13Test10, p33_q13Test12, p33_q13Test14, p33_q13Test16, p33_q13Test18, p33_q13Test20, p33_q13Test22, p33_q13Test24, p33_q13Test26, p33_q13Test28, p33_q13Test30, p33_q13Test32, p33_q13Test34, p33_q13Test36, p33_q13Test38, p33_q13Test40, p33_q13Test42, p33_q13Test44, p33_q13Test46, p33_q13Test48, p33_q13Test50, p33_q13Test52, p33_q13Test54, p33_q13Test56, p33_q13Test58, p33_q13Test60, p33_q13Test62, p33_q13Test64, p33_q13Test66, p33_q13Test68, p33_q13Test70, p33_q13Test72, p33_q13Test74, p33_q13Test76, p33_q13Test78, p33_q13Test80, p33_q13Test82, p33_q13Test84, p33_q13Test86, p33_q13Test88, p33_q13Test90, p33_q13Test92, p33_q13Test94, p33_q13Test96, p33_q13Test98, p33_q13Test100, p33_q13Test102, p33_q13Test104, p33_q13Test106, p33_q13Test108, p33_q13Test110, p33_q13Test112, p33_q13Test114, p33_q13Test116, p33_q13Test118, p33_q13Test120, p33_q13Test122, p33_q13Test124, p33_q13Test126, p33_q13Test128, p33_q13Test130, p33_q13Test132, p33_q13Test134, p33_q13Test136, p33_q13Test138, p33_q13Test140, p33_q13Test142, p33_q13Test144, p33_q13Test146, p33_q13Test148, p33_q13Test150, p33_q13Test152, p33_q13Test154, p33_q13Test156, p33_q13Test158, p33_q13Test160]

end Erdos151.Order67.Master
