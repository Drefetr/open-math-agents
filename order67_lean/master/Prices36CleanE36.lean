import order67_lean.master.SevenCheck

/-! Integer prices for H = 36 at 36 ≤ E ≤ 40. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p36_clean36Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,50554862575,0,50554862575,0,0,[(1,433153796209),(10,73283536856)],[]⟩
 else ⟨0,0,0,0,379339279788,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,50554862575,0,60749331769,0,0,[(10,176648070470)],[]⟩
 else (if j < 57 then ⟨0,0,-101109725150,0,50554862575,0,50554862575,0,0,[(1,447151960663),(11,44936396699)],[]⟩
 else ⟨0,0,0,0,50554862575,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-101109725150,0,50554862575,0,80188281205,0,0,[(9,171327096031)],[]⟩
 else ⟨0,-6944030116343,0,0,50554862575,0,50554862575,0,0,[(1,440159317824),(11,63872510120)],[]⟩)
 else (if j < 62 then ⟨0,-6741810666042,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-6944030116343,0,0,50554862575,0,55661172898,0,0,[(9,164554909408)],[]⟩
 else ⟨-101109725150,0,-202219450301,0,50554862575,0,50554862575,0,0,[(1,266488430011),(2,225213526957)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-101109725150,0,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨-101109725150,0,-202219450301,0,50554862575,0,55540204324,0,0,[(8,164675877982)],[]⟩)
 else (if j < 117 then ⟨0,-7243662596943,-101109725150,0,50554862575,0,50554862575,0,0,[(1,443313214434),(11,43173352208)],[]⟩
 else (if j < 118 then ⟨0,-7241934157102,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7243662596943,-101109725150,0,50554862575,0,75671646809,0,0,[(8,189838953582)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-6842920391192,0,0,50554862575,0,50554862575,0,0,[(1,442503145096),(11,58249742539)],[]⟩
 else ⟨0,-6741810666042,0,0,50554862575,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-6842920391192,0,0,50554862575,0,52215541965,0,0,[(8,210467731619)],[]⟩
 else (if j < 169 then ⟨-202219450301,0,-303329175451,0,50554862575,0,420537967796,0,0,[],[]⟩
 else ⟨-202219450301,0,0,0,50554862575,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-202219450301,0,-303329175451,0,50554862575,0,142068588272,0,0,[(9,121430020382)],[]⟩
 else ⟨-101109725150,-7742057648161,-202219450301,0,50554862575,0,404517887892,0,0,[],[]⟩)
 else (if j < 174 then ⟨-101109725150,-7742057648161,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-101109725150,-7742057648161,-202219450301,0,50554862575,0,97996887509,0,0,[(7,184882112604)],[]⟩
 else ⟨0,-7241934157102,-101109725150,0,50554862575,0,402064933518,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-7241934157102,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7241934157102,-101109725150,0,50554862575,0,67492312277,0,0,[(9,152723770029)],[]⟩)
 else (if j < 181 then ⟨0,-6741810666042,0,0,50554862575,0,50554862575,0,0,[(6,169661219731)],[]⟩
 else (if j < 182 then ⟨0,-6741810666042,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-6741810666042,0,0,50554862575,0,50554862575,0,0,[(7,232033605262)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-303329175451,0,-404438900601,0,50554862575,0,372589308119,0,0,[],[]⟩
 else ⟨-303329175451,0,0,0,50554862575,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-303329175451,0,-404438900601,0,50554862575,0,206761636569,0,0,[(6,13454445737)],[]⟩
 else (if j < 229 then ⟨-202219450301,-8044600144452,-303329175451,0,50554862575,0,335297079066,0,0,[(5,93829281575)],[]⟩
 else ⟨-202219450301,-8044600144452,0,0,50554862575,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-202219450301,-8044600144452,-303329175451,0,50554862575,0,144449481640,0,0,[(6,178272991302)],[]⟩
 else ⟨-101109725150,-7742057648161,-202219450301,0,50554862575,0,335667360543,0,0,[],[]⟩)
 else (if j < 234 then ⟨-101109725150,-7742057648161,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-101109725150,-7742057648161,-202219450301,0,50554862575,0,91656998126,0,0,[(6,205778028685)],[]⟩
 else ⟨0,-7241934157102,-101109725150,0,50554862575,0,50554862575,0,0,[(4,169661219731)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-7241934157102,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7241934157102,-101109725150,0,50554862575,0,61855617489,0,0,[(6,233283066069)],[]⟩)
 else (if j < 241 then ⟨0,-6741810666042,0,0,50554862575,0,369530415733,0,0,[(10,96423708078)],[]⟩
 else (if j < 242 then ⟨0,-6741810666042,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-6741810666042,0,0,50554862575,0,50554862575,0,0,[(6,260788103453)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-404438900601,0,-505548625752,0,50554862575,0,266057008211,0,0,[],[]⟩
 else ⟨-404438900601,0,0,0,50554862575,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-303329175451,-8445068918207,-404438900601,0,50554862575,0,220216082306,0,0,[],[]⟩
 else (if j < 288 then ⟨-303329175451,-8347142640743,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨-202219450301,-8044600144452,-303329175451,0,50554862575,0,161696112055,0,0,[(7,58519970251)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-202219450301,-8044600144452,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨-101109725150,-7742057648161,-202219450301,0,50554862575,0,50554862575,0,0,[(2,169661219731)],[]⟩)
 else (if j < 294 then ⟨-508123491060,-7742057648161,0,0,50554862575,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-101109725150,-7742057648161,-202219450301,0,50554862575,0,75312580766,273873459408,0,[(10,144903501540)],[]⟩
 else ⟨0,-7241934157102,-101109725150,0,50554862575,0,220216082306,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-7241934157102,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-7241934157102,-101109725150,0,50554862575,0,50554862575,356420417018,0,[(10,169661219731)],[]⟩)
 else (if j < 301 then ⟨0,-6741810666042,0,0,50554862575,0,50554862575,0,0,[(5,169661219731)],[]⟩
 else (if j < 302 then ⟨0,-6741810666042,0,0,50554862575,0,0,0,0,[],[]⟩
 else ⟨0,-6741810666042,0,0,50554862575,0,51235504753,184583770934,0,[(10,168980577553)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5957475212772,0,-1570428065370,11616117813,151207164973,11616117813,196995725057,0,0,[(10,23220357249)],[]⟩
 else ⟨5981843980618,0,0,0,226348361955,6120392341,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5554900867615,-2563900973946,-1469318340219,5413120332,157410162454,38040920825,480863420728,0,0,[(9,68007067201)],[]⟩
 else (if j < 344 then ⟨6337371765441,-1538715292418,0,0,153374389697,0,0,0,0,[],[]⟩
 else ⟨5515760055193,-2378206788949,-1433166059057,10826240665,162823282786,43970823637,427214865925,0,0,[(10,81701509382)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨5427384239088,-1900673768098,0,0,149816240300,50554862575,0,0,0,[],[]⟩
 else ⟨5482029492985,-2072913274427,-1267098889919,11616117813,151207164973,50554862575,375573624664,0,0,[(10,102751059651)],[]⟩)
 else (if j < 352 then ⟨5518531776346,-1619042265564,0,0,154797334246,50554862575,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5583139218136,-1795150460290,-1203158688000,11616117813,157402085512,50554862575,343783730350,0,0,[],[]⟩
 else ⟨5574537618099,-1002478909971,0,13766517822,110169438100,50554862575,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5680135087311,-1644400490680,-1231202353051,16261526174,167524544221,49831473702,320015173241,0,0,[(10,126689550407)],[]⟩
 else ⟨5730713414539,-457581020662,0,0,118399890793,50554862575,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1421847469486,-1000044094961,29753308060,133069974726,50554862575,342407311801,0,0,[(9,153055971939)],[]⟩
 else (if j < 392 then ⟨0,-14630801688,0,0,104779746835,50554862575,0,0,0,[],[]⟩
 else ⟨6135152315140,0,-1671537790520,0,113601207566,0,202497622218,0,0,[(9,17718460088)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5787614514059,0,0,0,237988329631,6120392341,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5648231706878,-2705933215770,-1570428065370,1822363759,161000919027,29037043919,184357599504,0,0,[(10,35858482802)],[]⟩
 else ⟨6236262040290,-1882800897094,0,0,143368866316,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5647144649613,-2409135136601,-1469318340219,0,162823282786,34511355791,163889007215,0,0,[(11,56327075091)],[]⟩
 else (if j < 404 then ⟨6337371765441,-1852077806171,0,0,185207780617,0,0,0,0,[],[]⟩
 else ⟨5846094199619,-2361193252294,-1898831647613,0,220216082306,22246536862,328245759148,0,0,[(2,24812391601),(10,79369900826)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨6438481490591,-1230972233935,0,0,153871529242,0,0,0,0,[],[]⟩
 else ⟨5482029492985,-1971803549277,-1267098889919,11616117813,151207164973,50554862575,417917729827,0,0,[(9,111586484543)],[]⟩)
 else (if j < 412 then ⟨5528493964238,-975079885024,0,0,108800021351,50554862575,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5583139218136,-1669261052986,-1165989164768,11616117813,151207164973,50554862575,244395193528,0,0,[(2,602791482842)],[]⟩
 else ⟨5629603689389,-615486116967,0,0,101756498009,50554862575,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5684248943286,-1250237959198,-1064879439618,11616117813,139559105223,50554862575,391167457699,0,0,[(10,136029533148)],[]⟩
 else ⟨5730713414539,-365059820778,0,0,109147770805,50554862575,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1252730183056,-991543149801,25502835480,133069974726,50554862575,371461350715,0,0,[(11,123681987012)],[]⟩
 else (if j < 452 then ⟨0,0,0,0,90097142857,50554862575,0,0,0,[],[]⟩
 else ⟨5877949793089,-2815537569021,-1671537790520,0,162823282786,12860126103,218658488493,0,0,[(9,1557593813)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5932771130880,-2267334622960,0,0,128958752830,10119059213,0,0,0,[],[]⟩
 else ⟨6214609558961,-2679205050857,-1932620844888,2706560166,200666496838,0,188662314803,0,0,[(9,31553767503)],[]⟩)
 else (if j < 460 then ⟨6236262040290,-2352822570990,0,0,196068547582,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5541952880478,-2161276567502,-1848850924184,6500702741,112800444446,38470803700,220216082306,0,0,[],[]⟩
 else ⟨6337371765441,-1672549550857,0,0,167254955086,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5896719176661,-2176212133216,-1699014693321,1451938675,198782448202,26797727962,462510389555,0,0,[(10,79252517468)],[]⟩
 else ⟨5252041839577,-1246880699357,0,0,120735729174,35124358246,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6539591215741,-1433978363395,-1584647447038,0,156471810338,0,220216082306,0,0,[],[]⟩
 else (if j < 472 then ⟨5528493964238,-1222295380932,0,0,126458271058,50554862575,0,0,0,[],[]⟩
 else ⟨6608728569665,-1145014021139,-1635385333641,1332182134,151207164973,1332182134,56000000000,0,0,[(9,175362600590)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨5629603689389,-734324716940,0,0,113640358006,50554862575,0,0,0,[],[]⟩
 else ⟨5820127891511,-1166899406551,-1064879439618,5791530268,157031752518,44925832673,504296917676,0,0,[(10,133245788624)],[]⟩)
 else (if j < 480 then ⟨5730713414539,-307743058484,0,0,98080272932,50554862575,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-989705268020,-980883865697,20173193428,123489860095,50554862575,462544404581,0,0,[(8,164496400375)],[]⟩
 else ⟨0,0,0,0,69747619048,50554862575,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2564492630662,-2041499494528,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5016238704721,-2737186877519,0,26954089729,0,50554862575,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2253823411841,-1775359545075,0,0,0,220216082306,0,0,[],[]⟩
 else (if j < 520 then ⟨5148145295336,-2225482678012,0,19254873363,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1943154193019,-1509219595622,0,0,0,220216082306,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5326274513938,-1598221908538,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1635411134536,-1368208615069,0,0,0,220216082306,0,0,[],[]⟩)
 else (if j < 528 then ⟨5427384239088,-1230972233935,0,0,0,50554862575,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1327668076052,-1267098889919,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5528493964238,-923229175451,0,0,0,50554862575,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1019925017569,-1165989164768,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5629603689389,-615486116967,0,0,0,50554862575,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-712181959085,-1064879439618,0,0,0,220216082306,0,0,[],[]⟩
 else (if j < 540 then ⟨5730713414539,-307743058484,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-404438900601,-963769714468,0,0,0,220216082306,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,50554862575,0,0,0,[],[]⟩
 else ⟨5549199191784,-2160053730061,0,0,0,29297656168,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2152713686690,-1834866161195,0,0,0,220216082306,0,0,[],[]⟩
 else (if j < 580 then ⟨5127205303524,-2310355709889,0,24489871316,0,50554862575,0,0,0,[],[]⟩
 else ⟨0,-1842044467869,-1568726211742,0,0,0,220216082306,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6337371765441,-1664881710410,0,0,166488171041,0,0,0,0,[],[]⟩
 else ⟨0,-1534301409385,-1368208615069,0,0,0,220216082306,0,0,[],[]⟩)
 else (if j < 588 then ⟨5512393690687,-1230972233935,0,0,51473435087,46304389995,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1226558350902,-1267098889919,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5528493964238,-923229175451,0,0,26948390529,50554862575,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-918815292418,-1165989164768,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5629603689389,-615486116967,0,0,72307670862,50554862575,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-611072233935,-1064879439618,0,0,0,220216082306,0,0,[],[]⟩
 else (if j < 600 then ⟨5631826870071,-307743058484,0,0,102984005329,50554862575,0,0,0,[],[]⟩
 else ⟨0,-303329175451,-963769714468,0,0,0,220216082306,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,103316666667,50554862575,0,0,0,[],[]⟩
 else ⟨6261760780666,-1704121871950,0,365770042,0,0,0,0,0,[],[⟨2,1,286,49640113237⟩]⟩)
 else (if j < 641 then ⟨0,-1740934742719,-1628232827861,0,0,0,220216082306,0,0,[],[]⟩
 else (if j < 644 then ⟨6734391422659,-1141695635199,0,0,0,0,0,0,0,[],[⟨1,2,122,66169942870⟩]⟩
 else ⟨0,-1433191684235,-1368208615069,0,0,0,220216082306,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨6904088014367,-765365710159,0,0,0,0,0,0,0,[],[⟨1,2,122,77601087296⟩]⟩
 else ⟨0,-1125448625752,-1267098889919,0,0,0,220216082306,0,0,[],[]⟩)
 else (if j < 652 then ⟨6209242507136,-767733974910,0,0,0,24292195457,0,0,0,[],[⟨2,1,286,51831733514⟩]⟩
 else (if j < 653 then ⟨0,-817705567268,-1165989164768,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5733639218535,-599164345102,0,4795672351,0,50554862575,0,0,0,[],[⟨2,1,286,41072739517⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-509962508784,-1064879439618,0,0,0,220216082306,0,0,[],[]⟩
 else ⟨5854693414539,-183763058484,0,0,0,50554862575,0,0,0,[],[⟨2,1,286,41326666667⟩]⟩)
 else (if j < 661 then ⟨0,-202219450301,-963769714468,0,0,0,220216082306,0,0,[],[]⟩
 else (if j < 701 then ⟨0,101244094488,0,0,0,50554862575,0,0,0,[],[⟨2,1,286,33748031496⟩]⟩
 else ⟨6626530300080,-1485944558152,0,0,0,0,0,0,0,[],[⟨1,1,162,144579267320⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨6833643480128,-1210169985164,0,0,0,0,0,0,0,[],[⟨1,2,156,46309746623⟩,⟨1,1,162,104961501523⟩]⟩
 else ⟨6840742057078,-904844178965,0,0,0,0,0,0,0,[],[⟨1,1,162,150575420668⟩]⟩)
 else (if j < 717 then ⟨5826003108309,-605084992582,0,0,2516676110,50554862575,0,0,0,[],[⟨1,1,162,98199709460⟩]⟩
 else (if j < 721 then ⟨6346230755105,-299759186382,0,0,0,32880009882,0,0,0,[],[⟨1,2,156,11349269344⟩,⟨1,1,162,108311604665⟩]⟩
 else ⟨0,-225681343758,0,0,115883461150,50554862575,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6508490683243,-1558600874196,0,0,0,864219921,0,0,0,[],[⟨1,2,186,154995867499⟩]⟩
 else (if j < 769 then ⟨6517730787850,-1227423846334,0,0,0,0,0,0,0,[],[⟨1,2,186,153427980792⟩]⟩
 else ⟨6528448210580,-1402124770595,0,0,0,0,0,0,0,[],[⟨1,2,186,202059372483⟩]⟩))
 else (if j < 777 then ⟨6639241143761,-1100862225917,0,0,0,0,0,0,0,[],[⟨1,2,186,200848971479⟩]⟩
 else (if j < 781 then ⟨6774679303095,-762631842009,0,0,0,3448520883,0,0,0,[],[⟨1,2,186,193109396323⟩]⟩
 else ⟨0,-483540755968,0,0,0,50554862575,0,0,0,[],[⟨1,2,186,133290100282⟩]⟩))))))))

def p36_clean36 : Book := ⟨36,true,false,39104202959319,-54624856289529,4566068286874,600491539933,5450000000,278542399816464,50554862575,50554862575,⟨123,11,13,0,0,0,0,0⟩,p36_clean36Rates⟩
def p36_clean36Root : AcrossRates := ⟨8000000000,38050569057,3387097251503,-1683097251503,-1468055941002,3205471874606,1,40⟩

theorem p36_clean36_upper : weightedUpper p36_clean36 = -4546361357868 := by decide +kernel

theorem p36_clean36_private : PrivOK p36_clean36 := by
  have a : groups.all (fun p => (p36_clean36.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_clean36Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_clean36Test0 : p36_clean36Keys0.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_clean36Test2 : p36_clean36Keys2.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_clean36Test4 : p36_clean36Keys4.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_clean36Test6 : p36_clean36Keys6.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_clean36Test8 : p36_clean36Keys8.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_clean36Test10 : p36_clean36Keys10.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_clean36Test12 : p36_clean36Keys12.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_clean36Test14 : p36_clean36Keys14.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_clean36Test16 : p36_clean36Keys16.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_clean36Test18 : p36_clean36Keys18.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_clean36Test20 : p36_clean36Keys20.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_clean36Test22 : p36_clean36Keys22.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_clean36Test24 : p36_clean36Keys24.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_clean36Test26 : p36_clean36Keys26.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_clean36Test28 : p36_clean36Keys28.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_clean36Test30 : p36_clean36Keys30.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_clean36Test32 : p36_clean36Keys32.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_clean36Test34 : p36_clean36Keys34.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_clean36Test36 : p36_clean36Keys36.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_clean36Test38 : p36_clean36Keys38.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_clean36Test40 : p36_clean36Keys40.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_clean36Test42 : p36_clean36Keys42.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_clean36Test44 : p36_clean36Keys44.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_clean36Test46 : p36_clean36Keys46.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_clean36Test48 : p36_clean36Keys48.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_clean36Test50 : p36_clean36Keys50.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_clean36Test52 : p36_clean36Keys52.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_clean36Test54 : p36_clean36Keys54.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_clean36Test56 : p36_clean36Keys56.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_clean36Test58 : p36_clean36Keys58.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_clean36Test60 : p36_clean36Keys60.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_clean36Test62 : p36_clean36Keys62.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_clean36Test64 : p36_clean36Keys64.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_clean36Test66 : p36_clean36Keys66.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_clean36Test68 : p36_clean36Keys68.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_clean36Test70 : p36_clean36Keys70.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_clean36Test72 : p36_clean36Keys72.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_clean36Test74 : p36_clean36Keys74.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_clean36Test76 : p36_clean36Keys76.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_clean36Test78 : p36_clean36Keys78.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_clean36Test80 : p36_clean36Keys80.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_clean36Test82 : p36_clean36Keys82.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_clean36Test84 : p36_clean36Keys84.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_clean36Test86 : p36_clean36Keys86.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_clean36Test88 : p36_clean36Keys88.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_clean36Test90 : p36_clean36Keys90.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_clean36Test92 : p36_clean36Keys92.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_clean36Test94 : p36_clean36Keys94.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_clean36Test96 : p36_clean36Keys96.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_clean36Test98 : p36_clean36Keys98.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_clean36Test100 : p36_clean36Keys100.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_clean36Test102 : p36_clean36Keys102.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_clean36Test104 : p36_clean36Keys104.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_clean36Test106 : p36_clean36Keys106.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_clean36Test108 : p36_clean36Keys108.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_clean36Test110 : p36_clean36Keys110.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_clean36Test112 : p36_clean36Keys112.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_clean36Test114 : p36_clean36Keys114.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_clean36Test116 : p36_clean36Keys116.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_clean36Test118 : p36_clean36Keys118.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_clean36Test120 : p36_clean36Keys120.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_clean36Test122 : p36_clean36Keys122.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_clean36Test124 : p36_clean36Keys124.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_clean36Test126 : p36_clean36Keys126.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_clean36Test128 : p36_clean36Keys128.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_clean36Test130 : p36_clean36Keys130.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_clean36Test132 : p36_clean36Keys132.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_clean36Test134 : p36_clean36Keys134.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_clean36Test136 : p36_clean36Keys136.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_clean36Test138 : p36_clean36Keys138.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_clean36Test140 : p36_clean36Keys140.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_clean36Test142 : p36_clean36Keys142.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_clean36Test144 : p36_clean36Keys144.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_clean36Test146 : p36_clean36Keys146.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_clean36Test148 : p36_clean36Keys148.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_clean36Test150 : p36_clean36Keys150.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_clean36Test152 : p36_clean36Keys152.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_clean36Test154 : p36_clean36Keys154.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_clean36Test156 : p36_clean36Keys156.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_clean36Test158 : p36_clean36Keys158.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel
private def p36_clean36Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_clean36Test160 : p36_clean36Keys160.all (sevenTest true p36_clean36 p36_clean36Root) = true := by decide +kernel

theorem p36_clean36_checked : SevenChecked true p36_clean36 p36_clean36Root := by
  apply seven_of_test
  rw [show groups = p36_clean36Keys0 ++ p36_clean36Keys2 ++ p36_clean36Keys4 ++ p36_clean36Keys6 ++ p36_clean36Keys8 ++ p36_clean36Keys10 ++ p36_clean36Keys12 ++ p36_clean36Keys14 ++ p36_clean36Keys16 ++ p36_clean36Keys18 ++ p36_clean36Keys20 ++ p36_clean36Keys22 ++ p36_clean36Keys24 ++ p36_clean36Keys26 ++ p36_clean36Keys28 ++ p36_clean36Keys30 ++ p36_clean36Keys32 ++ p36_clean36Keys34 ++ p36_clean36Keys36 ++ p36_clean36Keys38 ++ p36_clean36Keys40 ++ p36_clean36Keys42 ++ p36_clean36Keys44 ++ p36_clean36Keys46 ++ p36_clean36Keys48 ++ p36_clean36Keys50 ++ p36_clean36Keys52 ++ p36_clean36Keys54 ++ p36_clean36Keys56 ++ p36_clean36Keys58 ++ p36_clean36Keys60 ++ p36_clean36Keys62 ++ p36_clean36Keys64 ++ p36_clean36Keys66 ++ p36_clean36Keys68 ++ p36_clean36Keys70 ++ p36_clean36Keys72 ++ p36_clean36Keys74 ++ p36_clean36Keys76 ++ p36_clean36Keys78 ++ p36_clean36Keys80 ++ p36_clean36Keys82 ++ p36_clean36Keys84 ++ p36_clean36Keys86 ++ p36_clean36Keys88 ++ p36_clean36Keys90 ++ p36_clean36Keys92 ++ p36_clean36Keys94 ++ p36_clean36Keys96 ++ p36_clean36Keys98 ++ p36_clean36Keys100 ++ p36_clean36Keys102 ++ p36_clean36Keys104 ++ p36_clean36Keys106 ++ p36_clean36Keys108 ++ p36_clean36Keys110 ++ p36_clean36Keys112 ++ p36_clean36Keys114 ++ p36_clean36Keys116 ++ p36_clean36Keys118 ++ p36_clean36Keys120 ++ p36_clean36Keys122 ++ p36_clean36Keys124 ++ p36_clean36Keys126 ++ p36_clean36Keys128 ++ p36_clean36Keys130 ++ p36_clean36Keys132 ++ p36_clean36Keys134 ++ p36_clean36Keys136 ++ p36_clean36Keys138 ++ p36_clean36Keys140 ++ p36_clean36Keys142 ++ p36_clean36Keys144 ++ p36_clean36Keys146 ++ p36_clean36Keys148 ++ p36_clean36Keys150 ++ p36_clean36Keys152 ++ p36_clean36Keys154 ++ p36_clean36Keys156 ++ p36_clean36Keys158 ++ p36_clean36Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_clean36Test0, p36_clean36Test2, p36_clean36Test4, p36_clean36Test6, p36_clean36Test8, p36_clean36Test10, p36_clean36Test12, p36_clean36Test14, p36_clean36Test16, p36_clean36Test18, p36_clean36Test20, p36_clean36Test22, p36_clean36Test24, p36_clean36Test26, p36_clean36Test28, p36_clean36Test30, p36_clean36Test32, p36_clean36Test34, p36_clean36Test36, p36_clean36Test38, p36_clean36Test40, p36_clean36Test42, p36_clean36Test44, p36_clean36Test46, p36_clean36Test48, p36_clean36Test50, p36_clean36Test52, p36_clean36Test54, p36_clean36Test56, p36_clean36Test58, p36_clean36Test60, p36_clean36Test62, p36_clean36Test64, p36_clean36Test66, p36_clean36Test68, p36_clean36Test70, p36_clean36Test72, p36_clean36Test74, p36_clean36Test76, p36_clean36Test78, p36_clean36Test80, p36_clean36Test82, p36_clean36Test84, p36_clean36Test86, p36_clean36Test88, p36_clean36Test90, p36_clean36Test92, p36_clean36Test94, p36_clean36Test96, p36_clean36Test98, p36_clean36Test100, p36_clean36Test102, p36_clean36Test104, p36_clean36Test106, p36_clean36Test108, p36_clean36Test110, p36_clean36Test112, p36_clean36Test114, p36_clean36Test116, p36_clean36Test118, p36_clean36Test120, p36_clean36Test122, p36_clean36Test124, p36_clean36Test126, p36_clean36Test128, p36_clean36Test130, p36_clean36Test132, p36_clean36Test134, p36_clean36Test136, p36_clean36Test138, p36_clean36Test140, p36_clean36Test142, p36_clean36Test144, p36_clean36Test146, p36_clean36Test148, p36_clean36Test150, p36_clean36Test152, p36_clean36Test154, p36_clean36Test156, p36_clean36Test158, p36_clean36Test160]

end Erdos151.Order67.Master
