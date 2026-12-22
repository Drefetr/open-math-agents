import order67_lean.master.CleanCheck

/-! Integer prices for H = 33 at 48 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean48Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-20948019043,0,108075325,0,2155668720,0,0,[(10,5861759961)],[]⟩
 else ⟨0,0,0,0,1587188454,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,18012554,108075325,0,128339449,0,108075325,[(10,1418482075)],[]⟩
 else (if j < 57 then ⟨0,0,-21200194802,0,108075325,0,2372144299,0,0,[],[]⟩
 else ⟨-177842932953,0,0,0,108075325,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-108075325,0,-252175759,18012554,108075325,0,126087879,0,0,[(9,1578592938)],[]⟩
 else ⟨0,-176257828183,-23826956484,0,108075325,0,126087879,0,0,[(8,378263638),(9,1042470006)],[]⟩)
 else (if j < 62 then ⟨0,-178275234254,0,0,108075325,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-12339800467,-36025108,18012554,108075325,0,126087879,0,108075325,[(9,1646185198)],[]⟩
 else ⟨-216150650,0,-21452370561,0,108075325,0,2635380848,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-80221466477,0,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨-324225976,0,-504351518,18012554,108075325,0,126087879,0,0,[(8,1420733644)],[]⟩)
 else (if j < 117 then ⟨0,-174405318859,-21236219910,0,108075325,0,126087879,0,0,[(9,1420733644)],[]⟩
 else (if j < 118 then ⟨-108075325,-160767158929,0,18012554,108075325,0,0,0,0,[],[]⟩
 else ⟨-108075325,-14340394821,-288200867,18012554,108075325,0,219071605,0,0,[(8,1564699043)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-79861215393,-24259257785,0,108075325,0,126087879,0,0,[(7,156108803),(9,1264624841)],[]⟩
 else ⟨0,-80653767778,0,0,108075325,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-12123649817,-72050217,18012554,108075325,0,126087879,0,108075325,[(8,1640740335)],[]⟩
 else (if j < 169 then ⟨-432301301,0,-21704546320,0,108075325,0,2961139582,0,0,[],[]⟩
 else ⟨-47680977651,0,0,0,108075325,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-540376626,0,-756527277,18012554,108075325,0,562952361,0,0,[(7,1217771695)],[]⟩
 else ⟨-216150650,-16901872401,-21488395669,0,108075325,0,2737081882,0,0,[],[]⟩)
 else (if j < 174 then ⟨-324225976,-142826782303,0,18012554,108075325,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-324225976,-17298148593,-540376626,18012554,108075325,0,334091313,0,0,[(7,1382303579)],[]⟩
 else ⟨0,-79925651211,-21272245019,0,108075325,0,126087879,0,0,[(9,1420733644)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-108075325,-71899730115,0,18012554,108075325,0,0,0,0,[],[]⟩
 else ⟨-108075325,-14275549625,-324225976,18012554,108075325,0,198778543,0,0,[(7,1546835464)],[]⟩)
 else (if j < 181 then ⟨0,-53788118992,-21056094368,0,108075325,0,126087879,0,0,[(9,1420733644)],[]⟩
 else (if j < 182 then ⟨0,-48113278952,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨0,-11907499166,-108075325,18012554,108075325,0,126087879,0,108075325,[(7,1633739798)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-648451951,0,-21956722079,0,108075325,0,3372170775,0,0,[],[]⟩
 else ⟨-31410733238,0,0,0,108075325,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-756527277,0,-1008703035,18012554,108075325,0,918749431,0,0,[(7,199262114),(10,428809977)],[]⟩
 else (if j < 229 then ⟨-432301301,-20018136650,-21740571428,0,108075325,0,3016875654,0,0,[],[]⟩
 else ⟨-540376626,-124454104376,0,18012554,108075325,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-540376626,-20450437951,-792552385,18012554,108075325,0,126087879,18209306720,0,[(6,4173994081)],[]⟩
 else ⟨-216150650,-71675965067,-21524420778,0,108075325,0,126087879,0,0,[(9,1420733644)],[]⟩)
 else (if j < 234 then ⟨-324225976,-62929541802,0,18012554,108075325,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-324225976,-17298148593,-576401735,18012554,108075325,0,126087879,7413782566,0,[(6,2566693921)],[]⟩
 else ⟨0,-13814428238,-21308270127,0,108075325,0,2682681526,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-42313278952,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨-108075325,-14210704430,-360251084,18012554,108075325,0,178269703,0,0,[(6,1453319992)],[]⟩)
 else (if j < 241 then ⟨0,-35687730337,-21092119477,0,108075325,0,532029799,0,0,[(9,1014791725)],[]⟩
 else (if j < 242 then ⟨0,-31843034539,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨0,-11842653971,-144100434,18012554,108075325,0,129526640,0,108075325,[(6,1417294883)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-900627710,0,-22208897837,0,108075325,0,3895978266,0,0,[],[]⟩
 else ⟨-21648586591,0,0,0,108075325,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-684477060,-23170426008,-21992747187,0,108075325,0,3329987408,0,0,[],[]⟩
 else (if j < 288 then ⟨-792552385,-105505024714,0,18012554,108075325,0,0,0,0,[],[]⟩
 else ⟨-468326409,-20018136650,-21776596537,0,108075325,0,2936710591,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-468326409,-53851278164,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨-252175759,-16901872401,-21560445886,0,108075325,0,2712969130,0,0,[],[]⟩)
 else (if j < 294 then ⟨-29417109827,-16901872401,0,0,108075325,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-360251084,-17298148593,-612426843,18012554,108075325,0,183681867,7752943900,0,[(10,1363139656)],[]⟩
 else ⟨-36025108,-32676811111,-21344295236,0,108075325,0,126087879,0,0,[(9,1420733644)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-54829705552,-13785608151,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨-144100434,-14145859235,-396276192,18012554,108075325,0,126087879,8545034425,108075325,[(10,1420733644)],[]⟩)
 else (if j < 301 then ⟨0,-25515379810,-21128144585,0,108075325,0,594030385,0,0,[(9,952791138)],[]⟩
 else (if j < 302 then ⟨0,-22080887892,0,0,108075325,0,0,0,0,[],[]⟩
 else ⟨0,-11777808776,-180125542,18012554,108075325,0,126087879,8761185075,108075325,[(10,1420733644)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-3586847408,0,-42763013349,1546821523,0,108075325,7648584588,0,0,[],[]⟩
 else ⟨-9126345635,0,0,0,18012554,108075325,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-3370696758,-44127278310,-42546862698,1546821523,0,108075325,6085487846,0,0,[],[]⟩
 else (if j < 344 then ⟨8398653607,-100526773206,0,75652728,0,108075325,0,0,0,[],[]⟩
 else ⟨-3154546107,-41587465921,-42330712048,1546821523,0,108075325,4716029583,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8614804258,-46712511751,0,75652728,0,108075325,0,0,0,[],[]⟩
 else ⟨-2938395457,-39047653532,-42114561397,1546821523,0,108075325,3540209798,0,0,[(10,2262601870)],[]⟩)
 else (if j < 352 then ⟨9061515602,-28515043818,0,18012554,0,108075325,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-2722244806,-36507841143,-41898410747,1546821523,0,108075325,2523351505,0,0,[(3,166449533),(10,2259001231)],[]⟩
 else ⟨9277666252,-19337054614,0,18012554,0,108075325,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨712711898,-24311610591,-39142946903,1144470766,339746430,108075325,2474163718,0,0,[(2,402679671),(10,2571573253)],[]⟩
 else ⟨9493816903,-13743800831,0,18012554,0,108075325,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-16890803466,-37237279267,862884602,412240495,108075325,1916769017,0,0,[(2,560523702),(10,2672842267)],[]⟩
 else (if j < 392 then ⟨0,-9630697153,0,0,18012554,108075325,0,0,0,[],[]⟩
 else ⟨-3839023167,0,-43015189108,1546821523,0,108075325,11173583208,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5666240107,0,0,18012554,0,108075325,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-3622872517,-46645511248,-42799038457,1546821523,0,108075325,8687309522,0,0,[],[]⟩
 else ⟨8146477848,-91395736422,0,75652728,0,108075325,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-3406721866,-44105698859,-42582887807,1546821523,0,108075325,6491493553,0,0,[],[]⟩
 else (if j < 404 then ⟨8362628499,-42381156564,0,75652728,0,108075325,0,0,0,[],[]⟩
 else ⟨-3190571216,-41565886470,-42366737156,1546821523,0,108075325,4586135302,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨8809339843,-25399314674,0,18012554,0,108075325,0,0,0,[],[]⟩
 else ⟨-2974420565,-39026074080,-42150586506,1546821523,0,108075325,2971234768,0,0,[],[]⟩)
 else (if j < 412 then ⟨9025490493,-17117339358,0,18012554,0,108075325,0,0,0,[],[]⟩
 else (if j < 413 then ⟨568762636,-26773988820,-39439161442,1130942454,415879069,108075325,2635785095,0,0,[(1,944824621),(10,2278891321)],[]⟩
 else ⟨9241641144,-12061693908,0,18012554,0,108075325,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨2929376104,-20117012726,-38032847877,862884602,683936921,108075325,2729106140,0,0,[(10,2500800278)],[]⟩
 else ⟨9457791794,-8619213391,0,18012554,0,108075325,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-16350426840,-37237279267,844872048,412240495,108075325,1799345362,0,0,[(10,2497197768)],[]⟩
 else (if j < 452 then ⟨0,-5841219205,0,0,18012554,108075325,0,0,0,[],[]⟩
 else ⟨-2145843072,-182438869586,-43051214216,1546821523,0,0,126087879,0,0,[(10,1420733644)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨7894302089,-81760348121,0,75652728,0,108075325,0,0,0,[],[]⟩
 else ⟨-1929692421,-46623931796,-42835063566,1546821523,0,0,9497538501,0,0,[],[]⟩)
 else (if j < 460 then ⟨8110452740,-37797625618,0,75652728,0,108075325,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-3442746975,-44084119407,-42618912915,1546821523,0,108075325,6179129452,0,0,[],[]⟩
 else ⟨8326603390,-22999284350,0,75652728,0,108075325,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-1821021135,-37327581452,-41348580873,1371124625,175696899,108075325,4176888613,0,0,[],[]⟩
 else ⟨8773314735,-14771536222,0,18012554,0,108075325,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨788312899,-28111534704,-39337542685,1071976702,474844822,108075325,3905286581,0,0,[],[]⟩
 else (if j < 472 then ⟨8989465385,-10278716681,0,18012554,0,108075325,0,0,0,[],[]⟩
 else ⟨4196177124,-19382264433,-38285023636,673012505,873809018,108075325,3544636764,0,0,[(10,2330576808)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9205616035,-7211453437,0,18012554,0,108075325,0,0,0,[],[]⟩
 else ⟨6029454863,-14589919434,-38068872986,470871619,1075949904,108075325,3204182084,0,0,[(10,2430246275)],[]⟩)
 else (if j < 480 then ⟨9493816903,-4711764477,0,0,18012554,108075325,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-9715082345,-37852722335,0,1546821523,108075325,1103432202,0,0,[(9,2990171312)],[]⟩
 else ⟨0,-3215261394,0,18012554,0,108075325,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-14318076136,-38750333820,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨-12618544937,-80365877196,0,2851406118,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11008282439,-38534183169,0,0,0,1546821523,0,0,[],[]⟩
 else (if j < 520 then ⟨10408854656,-18296048761,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8022714718,-38318032519,0,0,0,1546821523,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10106243746,-11681814598,0,0,0,32422598,0,0,0,[],[]⟩
 else ⟨0,-6081693084,-38101881869,0,0,0,1546821523,0,0,[],[]⟩)
 else (if j < 528 then ⟨8809339843,-8128283349,0,0,0,108075325,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-4140671450,-37885731218,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨9025490493,-5485471692,0,0,0,108075325,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-2254782942,-37669580568,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨9241641144,-3535991752,0,0,0,108075325,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-1482605809,-37453429917,0,0,0,1546821523,0,0,[],[]⟩
 else (if j < 540 then ⟨-1756935622,-618003207,0,0,0,108075325,0,0,0,[],[]⟩
 else ⟨0,-710428676,-37237279267,0,0,0,1546821523,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-792584731,0,0,0,108075325,0,0,0,[],[]⟩
 else ⟨-15511736378,-88937376196,0,3208551909,87353514,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10792131789,-38534183169,0,0,0,1546821523,0,0,[],[]⟩
 else (if j < 580 then ⟨9771740062,-11195586438,0,75136186,0,0,0,0,0,[],[]⟩
 else ⟨0,-7806564067,-38318032519,0,0,0,1546821523,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10070218637,-7158112116,0,0,302714233,32422598,0,0,0,[],[]⟩
 else ⟨0,-5865542433,-38101881869,0,0,0,1546821523,0,0,[],[]⟩)
 else (if j < 588 then ⟨8773314735,-5412859534,0,0,378992045,108075325,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-3924520800,-37885731218,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨8217479498,-3276068848,0,0,335153532,108075325,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-2038632291,-37669580568,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨9205616035,-2235437207,0,0,314414486,108075325,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1266455158,-37453429917,0,0,0,1546821523,0,0,[],[]⟩
 else (if j < 600 then ⟨3993810163,-1194805567,0,0,489327458,108075325,0,0,0,[],[]⟩
 else ⟨0,-494278025,-37237279267,0,0,0,1546821523,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-154173926,0,0,278013241,108075325,0,0,0,[],[]⟩
 else ⟨13099983438,-12744092036,0,98612086,0,0,0,0,0,[],[⟨1,2,122,592012615⟩]⟩)
 else (if j < 641 then ⟨0,-7590413417,-38318032519,0,0,0,1546821523,0,0,[],[]⟩
 else (if j < 644 then ⟨12641041192,-8689102195,0,0,0,0,0,0,0,[],[⟨1,2,122,185348841⟩,⟨2,1,286,325331019⟩]⟩
 else ⟨0,-5649391783,-38101881869,0,0,0,1546821523,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11431367317,-6558170846,0,0,0,32422598,0,0,0,[],[⟨2,1,286,393674379⟩]⟩
 else ⟨0,-4101210342,-37885731218,0,0,0,1546821523,0,0,[],[]⟩)
 else (if j < 652 then ⟨10020984322,-4918628135,0,0,0,108075325,0,0,0,[],[⟨2,1,286,355848015⟩]⟩
 else (if j < 653 then ⟨0,-3060578702,-37669580568,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨10369947539,-4202297763,0,0,0,108075325,0,0,0,[],[⟨2,1,286,400118871⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2019947061,-37453429917,0,0,0,1546821523,0,0,[],[]⟩
 else ⟨10469854426,-3757729848,0,0,0,108075325,0,0,0,[],[⟨2,1,286,458240753⟩]⟩)
 else (if j < 661 then ⟨0,-979315420,-37237279267,0,0,0,1546821523,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-2546996053,0,0,0,108075325,0,0,0,[],[⟨2,1,286,431217746⟩]⟩
 else ⟨11834217322,-10507631193,0,0,0,0,0,0,0,[],[⟨1,1,162,1050763119⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12281359736,-6558170846,0,0,0,0,0,0,0,[],[⟨1,1,162,819771356⟩]⟩
 else ⟨11887485217,-4918628135,0,0,58841010,32422598,0,0,0,[],[⟨1,1,162,728507748⟩]⟩)
 else (if j < 717 then ⟨8966182222,-6555216448,0,0,1083988975,108075325,0,0,0,[],[]⟩
 else (if j < 721 then ⟨8314887681,-3878720438,0,6721699,1024556830,0,0,0,0,[],[]⟩
 else ⟨0,-4764279060,0,0,1084163792,108075325,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨9640706973,-15929323794,0,6994875,0,0,0,0,0,[],[⟨1,2,186,1576144679⟩]⟩
 else (if j < 769 then ⟨9912816625,-13760431630,0,0,0,0,0,0,0,[],[⟨1,2,186,1576144679⟩]⟩
 else ⟨10128967276,-12088409871,0,0,0,0,0,0,0,[],[⟨1,2,186,1576144679⟩]⟩))
 else (if j < 777 then ⟨5751035981,-8595314000,0,0,0,0,0,0,0,[],[⟨1,2,186,1441287879⟩]⟩
 else (if j < 781 then ⟨4554467297,-6686123758,0,0,0,0,0,0,0,[],[⟨1,2,186,1317396221⟩]⟩
 else ⟨0,-5846556356,0,0,0,10789726,0,0,0,[],[⟨1,2,186,1259116469⟩]⟩))))))))

def p33_clean48 : Book := ⟨33,true,false,-149035018346,-209508875883,0,-20948019043,7227306304,423461621736,108075325,18012554,⟨152,12,4,2,0,1,0,28⟩,p33_clean48Rates⟩
def p33_clean48Root : AcrossRates := ⟨0,0,0,0,-31986579858,31986579858,6,52⟩

theorem p33_clean48_upper : weightedUpper p33_clean48 = -5204198153 := by decide +kernel

theorem p33_clean48_private : PrivOK p33_clean48 := by
  have a : groups.all (fun p => (p33_clean48.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean48Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean48Test0 : p33_clean48Keys0.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean48Test2 : p33_clean48Keys2.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean48Test4 : p33_clean48Keys4.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean48Test6 : p33_clean48Keys6.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean48Test8 : p33_clean48Keys8.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean48Test10 : p33_clean48Keys10.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean48Test12 : p33_clean48Keys12.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean48Test14 : p33_clean48Keys14.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean48Test16 : p33_clean48Keys16.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean48Test18 : p33_clean48Keys18.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean48Test20 : p33_clean48Keys20.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean48Test22 : p33_clean48Keys22.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean48Test24 : p33_clean48Keys24.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean48Test26 : p33_clean48Keys26.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean48Test28 : p33_clean48Keys28.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean48Test30 : p33_clean48Keys30.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean48Test32 : p33_clean48Keys32.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean48Test34 : p33_clean48Keys34.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean48Test36 : p33_clean48Keys36.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean48Test38 : p33_clean48Keys38.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean48Test40 : p33_clean48Keys40.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean48Test42 : p33_clean48Keys42.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean48Test44 : p33_clean48Keys44.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean48Test46 : p33_clean48Keys46.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean48Test48 : p33_clean48Keys48.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean48Test50 : p33_clean48Keys50.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean48Test52 : p33_clean48Keys52.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean48Test54 : p33_clean48Keys54.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean48Test56 : p33_clean48Keys56.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean48Test58 : p33_clean48Keys58.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean48Test60 : p33_clean48Keys60.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean48Test62 : p33_clean48Keys62.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean48Test64 : p33_clean48Keys64.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean48Test66 : p33_clean48Keys66.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean48Test68 : p33_clean48Keys68.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean48Test70 : p33_clean48Keys70.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean48Test72 : p33_clean48Keys72.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean48Test74 : p33_clean48Keys74.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean48Test76 : p33_clean48Keys76.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean48Test78 : p33_clean48Keys78.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean48Test80 : p33_clean48Keys80.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean48Test82 : p33_clean48Keys82.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean48Test84 : p33_clean48Keys84.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean48Test86 : p33_clean48Keys86.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean48Test88 : p33_clean48Keys88.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean48Test90 : p33_clean48Keys90.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean48Test92 : p33_clean48Keys92.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean48Test94 : p33_clean48Keys94.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean48Test96 : p33_clean48Keys96.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean48Test98 : p33_clean48Keys98.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean48Test100 : p33_clean48Keys100.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean48Test102 : p33_clean48Keys102.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean48Test104 : p33_clean48Keys104.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean48Test106 : p33_clean48Keys106.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean48Test108 : p33_clean48Keys108.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean48Test110 : p33_clean48Keys110.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean48Test112 : p33_clean48Keys112.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean48Test114 : p33_clean48Keys114.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean48Test116 : p33_clean48Keys116.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean48Test118 : p33_clean48Keys118.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean48Test120 : p33_clean48Keys120.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean48Test122 : p33_clean48Keys122.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean48Test124 : p33_clean48Keys124.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean48Test126 : p33_clean48Keys126.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean48Test128 : p33_clean48Keys128.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean48Test130 : p33_clean48Keys130.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean48Test132 : p33_clean48Keys132.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean48Test134 : p33_clean48Keys134.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean48Test136 : p33_clean48Keys136.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean48Test138 : p33_clean48Keys138.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean48Test140 : p33_clean48Keys140.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean48Test142 : p33_clean48Keys142.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean48Test144 : p33_clean48Keys144.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean48Test146 : p33_clean48Keys146.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean48Test148 : p33_clean48Keys148.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean48Test150 : p33_clean48Keys150.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean48Test152 : p33_clean48Keys152.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean48Test154 : p33_clean48Keys154.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean48Test156 : p33_clean48Keys156.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean48Test158 : p33_clean48Keys158.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel
private def p33_clean48Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean48Test160 : p33_clean48Keys160.all (cleanTest p33_clean48 p33_clean48Root) = true := by decide +kernel

theorem p33_clean48_checked : CleanChecked p33_clean48 p33_clean48Root := by
  apply clean_of_test
  rw [show groups = p33_clean48Keys0 ++ p33_clean48Keys2 ++ p33_clean48Keys4 ++ p33_clean48Keys6 ++ p33_clean48Keys8 ++ p33_clean48Keys10 ++ p33_clean48Keys12 ++ p33_clean48Keys14 ++ p33_clean48Keys16 ++ p33_clean48Keys18 ++ p33_clean48Keys20 ++ p33_clean48Keys22 ++ p33_clean48Keys24 ++ p33_clean48Keys26 ++ p33_clean48Keys28 ++ p33_clean48Keys30 ++ p33_clean48Keys32 ++ p33_clean48Keys34 ++ p33_clean48Keys36 ++ p33_clean48Keys38 ++ p33_clean48Keys40 ++ p33_clean48Keys42 ++ p33_clean48Keys44 ++ p33_clean48Keys46 ++ p33_clean48Keys48 ++ p33_clean48Keys50 ++ p33_clean48Keys52 ++ p33_clean48Keys54 ++ p33_clean48Keys56 ++ p33_clean48Keys58 ++ p33_clean48Keys60 ++ p33_clean48Keys62 ++ p33_clean48Keys64 ++ p33_clean48Keys66 ++ p33_clean48Keys68 ++ p33_clean48Keys70 ++ p33_clean48Keys72 ++ p33_clean48Keys74 ++ p33_clean48Keys76 ++ p33_clean48Keys78 ++ p33_clean48Keys80 ++ p33_clean48Keys82 ++ p33_clean48Keys84 ++ p33_clean48Keys86 ++ p33_clean48Keys88 ++ p33_clean48Keys90 ++ p33_clean48Keys92 ++ p33_clean48Keys94 ++ p33_clean48Keys96 ++ p33_clean48Keys98 ++ p33_clean48Keys100 ++ p33_clean48Keys102 ++ p33_clean48Keys104 ++ p33_clean48Keys106 ++ p33_clean48Keys108 ++ p33_clean48Keys110 ++ p33_clean48Keys112 ++ p33_clean48Keys114 ++ p33_clean48Keys116 ++ p33_clean48Keys118 ++ p33_clean48Keys120 ++ p33_clean48Keys122 ++ p33_clean48Keys124 ++ p33_clean48Keys126 ++ p33_clean48Keys128 ++ p33_clean48Keys130 ++ p33_clean48Keys132 ++ p33_clean48Keys134 ++ p33_clean48Keys136 ++ p33_clean48Keys138 ++ p33_clean48Keys140 ++ p33_clean48Keys142 ++ p33_clean48Keys144 ++ p33_clean48Keys146 ++ p33_clean48Keys148 ++ p33_clean48Keys150 ++ p33_clean48Keys152 ++ p33_clean48Keys154 ++ p33_clean48Keys156 ++ p33_clean48Keys158 ++ p33_clean48Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean48Test0, p33_clean48Test2, p33_clean48Test4, p33_clean48Test6, p33_clean48Test8, p33_clean48Test10, p33_clean48Test12, p33_clean48Test14, p33_clean48Test16, p33_clean48Test18, p33_clean48Test20, p33_clean48Test22, p33_clean48Test24, p33_clean48Test26, p33_clean48Test28, p33_clean48Test30, p33_clean48Test32, p33_clean48Test34, p33_clean48Test36, p33_clean48Test38, p33_clean48Test40, p33_clean48Test42, p33_clean48Test44, p33_clean48Test46, p33_clean48Test48, p33_clean48Test50, p33_clean48Test52, p33_clean48Test54, p33_clean48Test56, p33_clean48Test58, p33_clean48Test60, p33_clean48Test62, p33_clean48Test64, p33_clean48Test66, p33_clean48Test68, p33_clean48Test70, p33_clean48Test72, p33_clean48Test74, p33_clean48Test76, p33_clean48Test78, p33_clean48Test80, p33_clean48Test82, p33_clean48Test84, p33_clean48Test86, p33_clean48Test88, p33_clean48Test90, p33_clean48Test92, p33_clean48Test94, p33_clean48Test96, p33_clean48Test98, p33_clean48Test100, p33_clean48Test102, p33_clean48Test104, p33_clean48Test106, p33_clean48Test108, p33_clean48Test110, p33_clean48Test112, p33_clean48Test114, p33_clean48Test116, p33_clean48Test118, p33_clean48Test120, p33_clean48Test122, p33_clean48Test124, p33_clean48Test126, p33_clean48Test128, p33_clean48Test130, p33_clean48Test132, p33_clean48Test134, p33_clean48Test136, p33_clean48Test138, p33_clean48Test140, p33_clean48Test142, p33_clean48Test144, p33_clean48Test146, p33_clean48Test148, p33_clean48Test150, p33_clean48Test152, p33_clean48Test154, p33_clean48Test156, p33_clean48Test158, p33_clean48Test160]

end Erdos151.Order67.Master
