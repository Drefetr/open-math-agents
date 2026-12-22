import order67_lean.master.AcrossCheck

/-! Integer prices for H = 32, with 26 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p32_e26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,1526595267,0,1741727196,0,0,[(10,1020209883)],[]⟩
 else ⟨0,0,0,0,7005176477,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,215131929,1526595267,0,1741727196,0,1290791573,[(10,1414420417)],[]⟩
 else (if j < 57 then ⟨0,0,-3053190535,0,1526595267,0,2761937079,0,0,[],[]⟩
 else ⟨-608862804163,0,0,0,1526595267,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-1253477951,0,-3483454393,215131929,1526595267,0,1820528474,0,1290791573,[(9,1346799141)],[]⟩
 else ⟨0,-101818248005,0,0,1526595267,0,2761937079,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-647806927266,0,0,1526595267,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-105690622724,-430263858,215131929,1526595267,0,1741727196,0,1290791573,[(6,15411085),(9,1352216671)],[]⟩
 else ⟨-3053190535,0,-6297236459,0,1526595267,0,1741727196,0,0,[(2,1020209883)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-258233606723,0,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨-4736932344,0,-6966908785,215131929,1526595267,0,2088034604,0,0,[(8,1262272547)],[]⟩)
 else (if j < 117 then ⟨0,-106999585429,-3053190535,0,1526595267,0,2761937079,0,0,[],[]⟩
 else (if j < 118 then ⟨-1253477951,-556968381842,0,215131929,1526595267,0,0,0,0,[],[]⟩
 else ⟨-1253477951,-114877587924,-3913718250,215131929,1526595267,0,1741727196,0,1290791573,[(8,1279925582)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-100839019418,0,0,1526595267,0,2761937079,0,0,[],[]⟩
 else ⟨0,-299988253071,0,0,1526595267,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-104080873956,-860527715,207529889,1526595267,0,1741727196,0,1245179334,[(8,1312782696)],[]⟩
 else (if j < 169 then ⟨-6499331306,0,-9552521841,0,1526595267,0,2761937079,0,0,[],[]⟩
 else ⟨-141357207576,0,0,0,1526595267,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-8220386736,0,-10450363178,215131929,1526595267,0,2380521556,0,0,[(7,1153595497)],[]⟩
 else ⟨-3053190535,-112514755654,-6297236459,0,1526595267,0,2761937079,0,0,[],[]⟩)
 else (if j < 174 then ⟨-3090504157,-462455784007,0,9328405,1526595267,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-4736932344,-116434393666,-7397172643,215131929,1526595267,0,2016111988,0,1290791573,[(7,1173770394)],[]⟩
 else ⟨0,-106354189643,-3053190535,0,1526595267,0,2761937079,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-256600980957,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨-1253477951,-109604800222,-4343982108,215131929,1526595267,0,1741727196,0,1290791573,[(7,1193945290)],[]⟩)
 else (if j < 181 then ⟨0,-100193623632,0,0,1526595267,0,3821518678,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-185922377169,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨0,-102775206777,-1290791573,215131929,1526595267,0,1741727196,0,1290791573,[(7,1214120187)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-9982785698,0,-13035976233,0,1526595267,0,2761937079,0,0,[],[]⟩
 else ⟨-82919008002,0,0,0,1526595267,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-11703841129,0,-13933817570,215131929,1526595267,0,2980636955,0,0,[(7,864593797)],[]⟩
 else (if j < 229 then ⟨-6499331306,-137173620172,-9552521841,0,1526595267,0,2761937079,0,0,[],[]⟩
 else ⟨-6499331306,-359553730931,0,0,1526595267,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-8220386736,-121830805792,-10880627035,215131929,1526595267,0,1741727196,32570023060,1290791573,[(6,6460567319)],[]⟩
 else ⟨-11126755119,-111869359867,-6297236459,0,1526595267,0,2761937079,0,0,[],[]⟩)
 else (if j < 234 then ⟨-3090504157,-210123204687,0,0,1526595267,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-4736932344,-116434393666,-7827436500,215131929,1526595267,0,2040889484,0,1290791573,[(6,1054800419)],[]⟩
 else ⟨-59792538,-105776230606,-3098148368,5619729,1526595267,0,2990047566,0,0,[(5,1138681875)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-37313622,-157921932302,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨-1290791573,-109604800222,-4774245966,215131929,1526595267,0,1783645470,0,1290791573,[(6,978291610)],[]⟩)
 else (if j < 241 then ⟨0,-99548227845,0,0,1526595267,0,3294992332,0,0,[(6,964580183)],[]⟩
 else (if j < 242 then ⟨0,-130294700842,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨0,-102775206777,-1721055431,215131929,1526595267,0,1811808545,0,1290791573,[(6,1095589004)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-15187295521,0,-18670749914,215131929,1526595267,0,2161690508,0,1290791573,[(4,836159412)],[]⟩
 else ⟨-47856088258,0,0,0,1526595267,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-11064594610,-126239151193,-14548049002,108590842,1633136354,0,1897439907,0,651545054,[(5,864497172)],[]⟩
 else (if j < 288 then ⟨-9982785698,-249535514582,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨-7041536029,-118687203905,-10524990421,18656811,1723070385,0,1741727196,0,111940865,[(5,1020209883)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-35289041270,-116892874825,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨-3520768014,-112992282805,-7004222407,0,1741727196,0,1741727196,0,0,[(4,97475696),(5,922734187)],[]⟩)
 else (if j < 294 then ⟨-3520768014,-127599184506,0,0,1526595267,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-4774245966,-116434393666,-8257700358,215131929,1526595267,0,1944624343,3755125581,1290791573,[(10,817312736)],[]⟩
 else ⟨-467577479,-105514631011,-3266524840,0,1627642691,0,1947960542,0,0,[(4,135561213),(5,678415324)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-20537714480,-104871897788,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨-1721055431,-109604800222,-5204509823,215131929,1526595267,0,1741727196,5668984571,1290791573,[(10,1020209883)],[]⟩)
 else (if j < 301 then ⟨0,-98902832059,-683465647,0,1526595267,0,1741727196,0,0,[(3,871042960),(6,225738399)],[]⟩
 else (if j < 302 then ⟨0,-98042304343,0,0,1526595267,0,0,0,0,[],[]⟩
 else ⟨0,-102268506618,-2151319288,186981920,1526595267,0,1741727196,5446447808,1121891520,[(10,1020209883)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨43694992748,0,-34892308715,1939545295,822391785,1526595267,2761937079,0,0,[],[]⟩
 else ⟨-11878749863,0,0,450935623,0,1526595267,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨46635203860,-77491239331,-31980342459,1953667722,808269357,1526595267,2761937079,0,0,[],[]⟩
 else (if j < 344 then ⟨52967199447,-378047277089,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨51513982890,-67404322399,-26645166304,1725469161,1036467919,1526595267,4314775645,0,0,[(8,302901237)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨56020389981,-188090785805,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨55932238669,-58819176236,-21885644215,1554836005,1207101074,1526595267,3741414088,0,0,[(9,433709735)],[]⟩)
 else (if j < 352 then ⟨59073580516,-118679212702,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else (if j < 353 then ⟨61410567368,-46593075095,-15801030974,1251693734,1301499486,1526595267,2871657128,0,0,[(6,934777138)],[]⟩
 else ⟨62126771051,-81509989801,0,450935623,0,1526595267,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨62292474596,-39371683022,-12586839005,1182137540,1562391672,1526595267,2786349871,0,0,[],[]⟩
 else ⟨65179961586,-57987179846,0,450935623,0,1526595267,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-33367787818,-9277463287,1199545407,1562391672,1526595267,1741727196,0,0,[(2,2488956977),(9,246381393)],[]⟩
 else (if j < 392 then ⟨0,-41287576365,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨65942618340,0,-41950475240,1722567849,1039369230,53782982,7332573465,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨6385197776,0,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else (if j < 397 then ⟨50053887805,-75241892184,-33009526676,1671434913,1090502166,1263219517,5689330212,0,0,[],[]⟩
 else ⟨67651258132,-318616905179,0,450935623,0,773633517,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨48391160886,-71384181584,-29902501371,1734173094,1027763985,1526595267,4551782639,0,0,[],[]⟩
 else (if j < 404 then ⟨52967199447,-154819110321,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨52070668746,-64461218237,-25949308985,1655883429,1106053651,1526595267,3608293359,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨56020389981,-103527679470,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨57502402820,-53595745909,-20681946938,1358565486,1403371593,1526595267,3379813640,0,0,[(7,553855505)],[]⟩)
 else (if j < 412 then ⟨59073580516,-75098924766,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else (if j < 413 then ⟨61775530383,-45000004385,-16192148470,1190841474,1571095606,1526595267,2914684306,0,0,[(4,1393631327)],[]⟩
 else ⟨62126771051,-54898808446,0,450935623,0,1526595267,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨64846128786,-38935181645,-12769621613,1203897374,1553687738,1526595267,2234904968,0,0,[(2,1380736871),(5,461282728)],[]⟩
 else ⟨65179961586,-40200084251,0,450935623,0,1526595267,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-32504793688,-9242244128,1177785573,1584151506,1526595267,1801894213,0,0,[(2,2598116600)],[]⟩
 else (if j < 452 then ⟨0,-28828655387,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨68891710971,-74021153473,-37700366890,1353931270,1408005809,53782982,6452829054,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨76115676147,-254749316204,0,450935623,0,53782982,0,0,0,[],[]⟩
 else ⟨63196140822,-65076215759,-30598114742,1269532924,1492404155,642779698,4192352729,0,0,[],[]⟩)
 else (if j < 460 then ⟨79168866682,-119310680646,0,450935623,0,53782982,0,0,0,[],[]⟩
 else (if j < 461 then ⟨64994598614,-51920783157,-25027797432,810796169,1951140910,950568872,2638223450,0,0,[(2,2075244376)],[]⟩
 else ⟨72425504098,-80292802703,0,450935623,0,666067552,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨62910183144,-50948496957,-22499130171,1040164547,1721772533,1156985059,2093728461,0,0,[(2,1798673764)],[]⟩
 else ⟨56020389981,-62651387925,0,450935623,0,1526595267,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨64706203118,-45368193668,-19000354049,1027005709,1734931370,1242137638,2170500263,0,0,[(2,1764630368)],[]⟩
 else (if j < 472 then ⟨59073580516,-49464951534,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨64633383035,-41162235360,-15735369387,1063991208,1697945871,1391041069,1765066643,0,0,[(2,1774407056)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨62126771051,-37158020876,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else ⟨65129587493,-37541247558,-12682178852,1170532295,1591404784,1497582155,1741727196,0,0,[(2,1527133770)],[]⟩)
 else (if j < 480 then ⟨-18886568003,-15485511741,0,450935623,0,1526595267,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-31624391691,-9541948980,1156025739,1597207407,1526595267,2097767559,0,0,[(2,1126947070)],[]⟩
 else ⟨0,-14298704985,0,0,450935623,1526595267,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-44659778620,-31344546582,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨21433184662,-216396732399,0,7286247059,0,53782982,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-38653581515,-28291356047,0,0,0,2761937079,0,0,[],[]⟩
 else (if j < 520 then ⟨81915823953,-56403935928,0,0,0,107565964,0,0,0,[],[]⟩
 else ⟨0,-32647384409,-25238165512,0,0,0,2761937079,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨84969014488,-36814042427,0,0,0,107565964,0,0,0,[],[]⟩
 else ⟨0,-26641187303,-22184974977,0,0,0,2761937079,0,0,[],[]⟩)
 else (if j < 528 then ⟨56020389981,-32819295024,0,0,0,1526595267,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-20989083554,-19131784442,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨56930741646,-25731194080,0,0,0,1526595267,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-14628793092,-16078593907,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨60938255794,-19553220201,0,0,0,1526595267,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-8622595986,-13025403372,0,0,0,2761937079,0,0,[],[]⟩
 else (if j < 540 then ⟨60604850478,-13375246323,0,0,0,1526595267,0,0,0,[],[]⟩
 else ⟨0,-3942220372,-9972212837,0,0,0,2761937079,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-8644245598,0,0,0,1526595267,0,0,0,[],[]⟩
 else ⟨29504464933,-192182891585,0,6277337025,2333965620,53782982,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-36058399735,-28721619904,0,0,0,2761937079,0,0,[],[]⟩
 else (if j < 580 then ⟨82346087811,-35609487800,0,53782982,1923916771,53782982,0,0,0,[],[]⟩
 else ⟨0,-29907338292,-25668429370,0,0,0,2761937079,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨85829542204,-27338088098,0,0,2531711516,43026386,0,0,0,[],[]⟩
 else ⟨0,-24384392599,-22615238835,0,0,0,2761937079,0,0,[],[]⟩)
 else (if j < 588 then ⟨78423979239,-20859421879,0,0,1896303925,565964061,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-18861446906,-19562048300,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨81008561970,-15009473463,0,0,1704774009,589394451,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-12489673952,-16508857765,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨80523154301,-11221087453,0,0,1919444524,760079299,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6117900998,-13455667230,0,0,0,2761937079,0,0,[],[]⟩
 else (if j < 600 then ⟨74443903205,-10370371193,0,0,1908144974,1140597700,0,0,0,[],[]⟩
 else ⟨0,-1790901083,-10402476695,0,0,0,2761937079,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-9596363259,0,0,1476503285,1526595267,0,0,0,[],[]⟩
 else ⟨84133058746,-36534276706,0,148532020,0,0,0,0,0,[],[⟨2,1,286,1313504077⟩]⟩)
 else (if j < 641 then ⟨0,-28840530895,-27575851123,0,0,0,2761937079,0,0,[],[]⟩
 else (if j < 644 then ⟨89569534684,-26446640847,0,0,0,0,0,0,0,[],[⟨2,1,286,1246664160⟩]⟩
 else ⟨0,-22592925547,-24451067780,0,0,0,2761937079,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨92606657217,-20033036096,0,0,0,21513193,0,0,0,[],[⟨2,1,286,1241308160⟩]⟩
 else ⟨0,-16733810259,-21326284436,0,0,0,2761937079,0,0,[],[]⟩)
 else (if j < 652 then ⟨82773060008,-15024777072,0,0,0,620898669,0,0,0,[],[⟨2,1,286,941615421⟩]⟩
 else (if j < 653 then ⟨0,-10362037305,-18201501092,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨83642554647,-10382767185,0,0,0,728853987,0,0,0,[],[⟨2,1,286,933418905⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-3990264351,-15076717749,0,0,0,2761937079,0,0,[],[]⟩
 else ⟨74563202510,-6120111551,0,0,234987812,845280493,0,0,0,[],[⟨2,1,286,838303188⟩]⟩)
 else (if j < 661 then ⟨0,0,-11951934405,0,0,0,2761937079,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-4090300114,0,0,0,1063818324,0,0,0,[],[⟨2,1,286,848827261⟩]⟩
 else ⟨88675698050,-25956917963,0,0,1172613873,0,0,0,0,[],[⟨1,1,162,1423077923⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨92159152442,-20765534370,0,0,957481944,0,0,0,0,[],[⟨1,1,162,1638209852⟩]⟩
 else ⟨94255249820,-16489773621,0,0,1527590807,0,0,0,0,[],[⟨1,1,162,1159663273⟩]⟩)
 else (if j < 717 then ⟨87709985438,-10382767185,0,0,2065302490,379086681,0,0,0,[],[⟨1,1,162,151302625⟩]⟩
 else (if j < 721 then ⟨77862927089,-9080019633,0,0,2683484688,443378505,0,0,0,[],[]⟩
 else ⟨0,-8102782369,0,0,3272064123,272022924,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨86115869005,-30565013925,0,0,0,0,0,0,0,[],[⟨1,2,186,3056501393⟩]⟩
 else (if j < 769 then ⟨86785915286,-28618913367,0,0,0,0,0,0,0,[],[⟨1,2,186,3381029696⟩]⟩
 else ⟨87769420215,-26789048727,0,0,0,0,0,0,0,[],[⟨1,2,186,3666375668⟩]⟩))
 else (if j < 777 then ⟨87563382672,-25429993719,0,0,0,0,0,0,0,[],[⟨1,2,186,4100414450⟩]⟩
 else (if j < 781 then ⟨63647350103,-14218121424,0,0,0,0,0,0,0,[],[⟨1,2,186,3640673372⟩]⟩
 else ⟨0,-16713459944,0,0,0,0,0,0,0,[],[⟨1,2,186,4160018781⟩]⟩))))))))

def p32_e26 : Book := ⟨32,true,false,457114078832,-896662589117,107454676162,1937984983,2781818182,5197165746809,1526595267,450935623,⟨432,16,13,1,0,2,0,165⟩,p32_e26Rates⟩
def p32_e26Root : AcrossRates := ⟨702630811,994950705,30027218787,-15037761476,-26440087483,57836046110,8,30⟩

theorem p32_e26_upper : weightedUpper p32_e26 = -64825598028 := by decide +kernel

theorem p32_e26_private : PrivOK p32_e26 := by
  have a : groups.all (fun p => (p32_e26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p32_e26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p32_e26Test0 : p32_e26Keys0.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p32_e26Test2 : p32_e26Keys2.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p32_e26Test4 : p32_e26Keys4.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p32_e26Test6 : p32_e26Keys6.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p32_e26Test8 : p32_e26Keys8.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p32_e26Test10 : p32_e26Keys10.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p32_e26Test12 : p32_e26Keys12.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p32_e26Test14 : p32_e26Keys14.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p32_e26Test16 : p32_e26Keys16.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p32_e26Test18 : p32_e26Keys18.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p32_e26Test20 : p32_e26Keys20.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p32_e26Test22 : p32_e26Keys22.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p32_e26Test24 : p32_e26Keys24.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p32_e26Test26 : p32_e26Keys26.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p32_e26Test28 : p32_e26Keys28.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p32_e26Test30 : p32_e26Keys30.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p32_e26Test32 : p32_e26Keys32.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p32_e26Test34 : p32_e26Keys34.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p32_e26Test36 : p32_e26Keys36.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p32_e26Test38 : p32_e26Keys38.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p32_e26Test40 : p32_e26Keys40.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p32_e26Test42 : p32_e26Keys42.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p32_e26Test44 : p32_e26Keys44.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p32_e26Test46 : p32_e26Keys46.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p32_e26Test48 : p32_e26Keys48.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p32_e26Test50 : p32_e26Keys50.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p32_e26Test52 : p32_e26Keys52.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p32_e26Test54 : p32_e26Keys54.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p32_e26Test56 : p32_e26Keys56.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p32_e26Test58 : p32_e26Keys58.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p32_e26Test60 : p32_e26Keys60.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p32_e26Test62 : p32_e26Keys62.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p32_e26Test64 : p32_e26Keys64.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p32_e26Test66 : p32_e26Keys66.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p32_e26Test68 : p32_e26Keys68.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p32_e26Test70 : p32_e26Keys70.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p32_e26Test72 : p32_e26Keys72.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p32_e26Test74 : p32_e26Keys74.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p32_e26Test76 : p32_e26Keys76.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p32_e26Test78 : p32_e26Keys78.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p32_e26Test80 : p32_e26Keys80.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p32_e26Test82 : p32_e26Keys82.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p32_e26Test84 : p32_e26Keys84.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p32_e26Test86 : p32_e26Keys86.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p32_e26Test88 : p32_e26Keys88.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p32_e26Test90 : p32_e26Keys90.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p32_e26Test92 : p32_e26Keys92.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p32_e26Test94 : p32_e26Keys94.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p32_e26Test96 : p32_e26Keys96.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p32_e26Test98 : p32_e26Keys98.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p32_e26Test100 : p32_e26Keys100.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p32_e26Test102 : p32_e26Keys102.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p32_e26Test104 : p32_e26Keys104.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p32_e26Test106 : p32_e26Keys106.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p32_e26Test108 : p32_e26Keys108.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p32_e26Test110 : p32_e26Keys110.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p32_e26Test112 : p32_e26Keys112.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p32_e26Test114 : p32_e26Keys114.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p32_e26Test116 : p32_e26Keys116.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p32_e26Test118 : p32_e26Keys118.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p32_e26Test120 : p32_e26Keys120.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p32_e26Test122 : p32_e26Keys122.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p32_e26Test124 : p32_e26Keys124.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p32_e26Test126 : p32_e26Keys126.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p32_e26Test128 : p32_e26Keys128.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p32_e26Test130 : p32_e26Keys130.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p32_e26Test132 : p32_e26Keys132.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p32_e26Test134 : p32_e26Keys134.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p32_e26Test136 : p32_e26Keys136.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p32_e26Test138 : p32_e26Keys138.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p32_e26Test140 : p32_e26Keys140.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p32_e26Test142 : p32_e26Keys142.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p32_e26Test144 : p32_e26Keys144.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p32_e26Test146 : p32_e26Keys146.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p32_e26Test148 : p32_e26Keys148.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p32_e26Test150 : p32_e26Keys150.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p32_e26Test152 : p32_e26Keys152.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p32_e26Test154 : p32_e26Keys154.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p32_e26Test156 : p32_e26Keys156.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p32_e26Test158 : p32_e26Keys158.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel
private def p32_e26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p32_e26Test160 : p32_e26Keys160.all (acrossTest p32_e26 p32_e26Root) = true := by decide +kernel

theorem p32_e26_checked : AcrossChecked p32_e26 p32_e26Root := by
  apply across_of_test
  rw [show groups = p32_e26Keys0 ++ p32_e26Keys2 ++ p32_e26Keys4 ++ p32_e26Keys6 ++ p32_e26Keys8 ++ p32_e26Keys10 ++ p32_e26Keys12 ++ p32_e26Keys14 ++ p32_e26Keys16 ++ p32_e26Keys18 ++ p32_e26Keys20 ++ p32_e26Keys22 ++ p32_e26Keys24 ++ p32_e26Keys26 ++ p32_e26Keys28 ++ p32_e26Keys30 ++ p32_e26Keys32 ++ p32_e26Keys34 ++ p32_e26Keys36 ++ p32_e26Keys38 ++ p32_e26Keys40 ++ p32_e26Keys42 ++ p32_e26Keys44 ++ p32_e26Keys46 ++ p32_e26Keys48 ++ p32_e26Keys50 ++ p32_e26Keys52 ++ p32_e26Keys54 ++ p32_e26Keys56 ++ p32_e26Keys58 ++ p32_e26Keys60 ++ p32_e26Keys62 ++ p32_e26Keys64 ++ p32_e26Keys66 ++ p32_e26Keys68 ++ p32_e26Keys70 ++ p32_e26Keys72 ++ p32_e26Keys74 ++ p32_e26Keys76 ++ p32_e26Keys78 ++ p32_e26Keys80 ++ p32_e26Keys82 ++ p32_e26Keys84 ++ p32_e26Keys86 ++ p32_e26Keys88 ++ p32_e26Keys90 ++ p32_e26Keys92 ++ p32_e26Keys94 ++ p32_e26Keys96 ++ p32_e26Keys98 ++ p32_e26Keys100 ++ p32_e26Keys102 ++ p32_e26Keys104 ++ p32_e26Keys106 ++ p32_e26Keys108 ++ p32_e26Keys110 ++ p32_e26Keys112 ++ p32_e26Keys114 ++ p32_e26Keys116 ++ p32_e26Keys118 ++ p32_e26Keys120 ++ p32_e26Keys122 ++ p32_e26Keys124 ++ p32_e26Keys126 ++ p32_e26Keys128 ++ p32_e26Keys130 ++ p32_e26Keys132 ++ p32_e26Keys134 ++ p32_e26Keys136 ++ p32_e26Keys138 ++ p32_e26Keys140 ++ p32_e26Keys142 ++ p32_e26Keys144 ++ p32_e26Keys146 ++ p32_e26Keys148 ++ p32_e26Keys150 ++ p32_e26Keys152 ++ p32_e26Keys154 ++ p32_e26Keys156 ++ p32_e26Keys158 ++ p32_e26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p32_e26Test0, p32_e26Test2, p32_e26Test4, p32_e26Test6, p32_e26Test8, p32_e26Test10, p32_e26Test12, p32_e26Test14, p32_e26Test16, p32_e26Test18, p32_e26Test20, p32_e26Test22, p32_e26Test24, p32_e26Test26, p32_e26Test28, p32_e26Test30, p32_e26Test32, p32_e26Test34, p32_e26Test36, p32_e26Test38, p32_e26Test40, p32_e26Test42, p32_e26Test44, p32_e26Test46, p32_e26Test48, p32_e26Test50, p32_e26Test52, p32_e26Test54, p32_e26Test56, p32_e26Test58, p32_e26Test60, p32_e26Test62, p32_e26Test64, p32_e26Test66, p32_e26Test68, p32_e26Test70, p32_e26Test72, p32_e26Test74, p32_e26Test76, p32_e26Test78, p32_e26Test80, p32_e26Test82, p32_e26Test84, p32_e26Test86, p32_e26Test88, p32_e26Test90, p32_e26Test92, p32_e26Test94, p32_e26Test96, p32_e26Test98, p32_e26Test100, p32_e26Test102, p32_e26Test104, p32_e26Test106, p32_e26Test108, p32_e26Test110, p32_e26Test112, p32_e26Test114, p32_e26Test116, p32_e26Test118, p32_e26Test120, p32_e26Test122, p32_e26Test124, p32_e26Test126, p32_e26Test128, p32_e26Test130, p32_e26Test132, p32_e26Test134, p32_e26Test136, p32_e26Test138, p32_e26Test140, p32_e26Test142, p32_e26Test144, p32_e26Test146, p32_e26Test148, p32_e26Test150, p32_e26Test152, p32_e26Test154, p32_e26Test156, p32_e26Test158, p32_e26Test160]

end Erdos151.Order67.Master
