import order67_lean.master.Width38

/-! Integer prices for H = 38 at 30 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p38_e30T29W1318Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,61857516175,0,61857516175,564014433215,0,[(10,227793944802)],[]⟩
 else (if j < 57 then ⟨0,0,-123715032351,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-123715032351,0,61857516175,0,148087875759,15735141768,0,[(9,141563585219)],[]⟩
 else ⟨0,-143862806335,0,0,61857516175,0,289651460977,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-143862806335,0,0,61857516175,0,61857516175,368405801651,0,[(9,227793944802)],[]⟩
 else ⟨-123715032351,0,-652583326443,0,61857516175,0,289651460977,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-123715032351,0,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨-123715032351,0,-247430064702,0,61857516175,0,228124649075,0,0,[(7,61526811902)],[]⟩)
 else (if j < 117 then ⟨0,-1460184237822,-123715032351,0,61857516175,0,289651460977,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-1438376941297,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,-1460184237822,-123715032351,0,61857516175,0,132502841159,31037146584,0,[(8,157148619818)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-20147773984,0,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-20147773984,0,0,61857516175,0,61857516175,172797170088,0,[(8,227793944802)],[]⟩
 else (if j < 169 then ⟨-247430064702,0,-1231886248398,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨-247430064702,0,0,0,61857516175,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-247430064702,0,-371145097052,0,61857516175,0,351664198612,0,0,[(10,34716134599)],[]⟩
 else ⟨-123715032351,-2939267869654,-684768639682,0,61857516175,0,289651460977,0,0,[],[]⟩)
 else (if j < 174 then ⟨-123715032351,-2939267869654,0,0,61857516175,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-123715032351,-2939267869654,-247430064702,0,61857516175,0,208489441266,0,0,[(7,110080560337)],[]⟩
 else ⟨0,-1452915138980,-137651030965,0,61857516175,0,289651460977,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-1438376941297,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,-1452915138980,-123715032351,0,61857516175,0,109064542949,70141927477,0,[(7,180586918029)],[]⟩)
 else (if j < 181 then ⟨0,0,0,0,61857516175,0,289651460977,0,0,[],[]⟩
 else (if j < 182 then ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,62513987060,0,0,61857516175,0,61857516175,0,0,[(7,231052725013)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-371145097052,0,-1811189170352,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨-371145097052,0,0,0,61857516175,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-371145097052,0,-494860129403,0,61857516175,0,562678153705,108426543611,0,[],[]⟩
 else (if j < 229 then ⟨-247430064702,-3689713333832,-1264071561636,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨-247430064702,-3689713333832,0,0,61857516175,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-247430064702,-3689713333832,-371145097052,0,61857516175,0,361114759865,0,0,[(11,28634184796)],[]⟩
 else ⟨-123715032351,-2939267869654,-716953952920,0,61857516175,0,289651460977,0,0,[],[]⟩)
 else (if j < 234 then ⟨-123715032351,-2939267869654,0,0,61857516175,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-123715032351,-2939267869654,-247430064702,0,61857516175,0,186483964208,0,0,[(6,63376287268),(9,39791209501)],[]⟩
 else ⟨0,-1445646040139,-169836344203,0,61857516175,0,289651460977,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1438376941297,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,-1445646040139,-123715032351,0,61857516175,0,91273731461,28485191612,0,[(6,198377729516)],[]⟩)
 else (if j < 241 then ⟨0,0,0,0,61857516175,0,289651460977,0,0,[],[]⟩
 else (if j < 242 then ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,62513987060,0,0,61857516175,0,61857516175,0,0,[(6,264197293642)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-494860129403,0,-2390492092307,0,61857516175,0,289651460977,0,0,[],[]⟩
 else ⟨-494860129403,0,0,0,61857516175,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-371145097052,-5039722715736,-1843374483591,0,61857516175,0,289651460977,0,0,[],[]⟩
 else (if j < 288 then ⟨-371145097052,-4953267976586,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨-247430064702,-4315130823891,-1296256874874,0,61857516175,0,289651460977,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-247430064702,-4228676084741,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨-123715032351,-2939267869654,-749139266158,0,61857516175,0,289651460977,0,0,[],[]⟩)
 else (if j < 294 then ⟨-123715032351,-2939267869654,0,0,61857516175,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-123715032351,-2939267869654,-247430064702,0,61857516175,0,139413199198,796189321914,0,[(10,150238261780)],[]⟩
 else ⟨0,-1438376941297,-202021657442,0,61857516175,0,289651460977,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1438376941297,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,-1438376941297,-123715032351,0,61857516175,0,61857516175,1148343575772,0,[(10,227793944802)],[]⟩)
 else (if j < 301 then ⟨0,0,0,0,61857516175,0,289651460977,0,0,[],[]⟩
 else (if j < 302 then ⟨0,0,0,0,61857516175,0,0,0,0,[],[]⟩
 else ⟨0,0,0,0,61857516175,0,61857516175,724940999406,0,[(10,227793944802)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-6109169547089,0,-3025288579059,56324298167,193095521263,0,780720202900,0,0,[],[]⟩
 else ⟨-13386130709511,0,0,0,20526635653,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-6975174773545,-11892405236054,-2230740905641,56324298167,193095521263,61857516175,517245494107,0,0,[],[]⟩
 else (if j < 344 then ⟨-14031824007835,-4344948205903,0,20526635653,0,0,0,0,0,[],[]⟩
 else ⟨-6400865355859,-9739494054093,-862897809350,0,265512476049,61857516175,451609901122,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-14514907084414,-4083927365652,0,50197353019,0,0,0,0,0,[],[]⟩
 else ⟨-6405891576461,-9191913243223,-629737549817,16092656619,273558804358,61857516175,366423622628,0,0,[(4,18141874974)],[]⟩)
 else (if j < 352 then ⟨-1982066401150,-19572105426470,0,93114509705,0,61857516175,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-6282176544110,-8345860551256,-506022517466,16092656619,273558804358,61857516175,211533272032,0,0,[(4,132038847375)],[]⟩
 else ⟨-1858351368799,-13115646180317,0,93114509705,0,61857516175,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-6158461511759,-7550766798428,-382307485115,16092656619,273558804358,61857516175,107887947417,0,0,[(4,245935819776)],[]⟩
 else ⟨-1734636336448,-8448284619684,0,93114509705,0,61857516175,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6755673045599,-258592452764,16092656619,273558804358,61857516175,61857516175,0,0,[(4,311554822320)],[]⟩
 else (if j < 392 then ⟨0,-4353491142819,0,0,20526635653,61857516175,0,0,0,[],[]⟩
 else ⟨-8099501881923,0,-8110208191031,289651460977,0,0,1022415648883,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-10631811657349,0,0,0,20526635653,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-6044798920613,-12674421506991,-2928732639344,48277969857,209188177882,0,786286116816,0,0,[],[]⟩
 else ⟨-10231165201924,-4807138843817,0,0,20526635653,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-5534860129403,-10647569468546,-1737908765864,0,289651460977,0,549187488017,0,0,[],[]⟩
 else (if j < 404 then ⟨-10437882217791,-4344948205903,0,20526635653,0,0,0,0,0,[],[]⟩
 else ⟨-6367721150631,-9733792846257,-887276517276,0,273558804358,59786003349,415938807585,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨-621201045291,-16871506753903,0,31256993530,0,0,0,0,0,[],[]⟩
 else ⟨-6267990656131,-8820016223967,-629737549817,0,281605132668,61285036964,267851660203,0,0,[(3,103889144113)],[]⟩)
 else (if j < 412 then ⟨-1982066401150,-11998416128084,0,93114509705,0,61857516175,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-6217805917634,-8125835586508,-506022517466,8046328310,281605132668,61857516175,155798235184,0,0,[(3,213601328611)],[]⟩
 else ⟨-1858351368799,-8463986590838,0,93114509705,0,61857516175,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-6158461511759,-7427051766077,-382307485115,16092656619,273558804358,61857516175,95001052106,0,0,[(3,290364894257)],[]⟩
 else ⟨-1381770853181,-4997157684073,0,20526635653,0,61857516175,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6342290194105,-258592452764,0,289651460977,61857516175,89393356321,0,0,[(3,399313773140)],[]⟩
 else (if j < 452 then ⟨0,-2803069847661,0,20526635653,0,61857516175,0,0,0,[],[]⟩
 else ⟨-8099501881923,-19442513444236,-8142393504269,289651460977,0,0,772062849549,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-7874158847662,-5720915466106,0,0,20526635653,0,0,0,0,[],[]⟩
 else ⟨-5658575161754,-11566373320746,-2317211687818,0,289651460977,0,911950395791,0,0,[],[]⟩)
 else (if j < 460 then ⟨-7262866361004,-4807138843817,0,0,20526635653,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-5534860129403,-10641868260710,-1737908765864,0,289651460977,0,446825850576,0,0,[],[]⟩
 else ⟨-744916077642,-15119389996025,0,31256993530,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-6400865355859,-9914600471057,-911175779208,0,289651460977,61857516175,289651460977,0,0,[],[]⟩
 else ⟨-2105781433501,-10819328559676,0,93114509705,0,61857516175,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-6277150323508,-8924460953365,-629737549817,0,289651460977,61857516175,140719114695,0,0,[(2,148932346282)],[]⟩
 else (if j < 472 then ⟨-1982066401150,-7678202549052,0,93114509705,0,61857516175,0,0,0,[],[]⟩
 else ⟨-6282176544110,-8254576839461,-506022517466,16092656619,273558804358,61857516175,61857516175,0,0,[(2,247985038131)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨-1505485885532,-4868702077706,0,20526635653,0,61857516175,0,0,0,[],[]⟩
 else ⟨-6158461511759,-7394704995489,-382307485115,16092656619,273558804358,61857516175,61857516175,0,0,[(2,379223043218)],[]⟩)
 else (if j < 480 then ⟨-1381770853181,-3068312194303,0,20526635653,0,61857516175,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6723872354421,-258592452764,16092656619,273558804358,61857516175,61857516175,0,0,[(2,510461048305)],[]⟩
 else ⟨0,-1024454806689,0,0,20526635653,61857516175,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-5782290194105,-12541501471112,-3765452634538,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨-7172627990482,-10774469411047,0,229706997497,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-5658575161754,-11616996411076,-3218335025822,0,0,0,289651460977,0,0,[],[]⟩
 else (if j < 520 then ⟨-681089148814,-13282170666376,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-5534860129403,-10692491351040,-2671217417105,0,0,0,289651460977,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-557374116463,-8508879555250,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-5411145097052,-9767986291004,-2124099808389,0,0,0,289651460977,0,0,[],[]⟩)
 else (if j < 528 then ⟨-433659084112,-5603418875634,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-5287430064702,-8843481230969,-1576982199673,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨-1136561662200,-3934966535601,0,0,0,41330880522,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-5163715032351,-7918976170933,-1029864590956,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨-1505485885532,-3035350245988,0,20526635653,0,61857516175,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-5040000000000,-6994471110897,-482746982240,0,0,0,289651460977,0,0,[],[]⟩
 else (if j < 540 then ⟨-1340717581875,-1395885084788,0,0,0,61857516175,0,0,0,[],[]⟩
 else ⟨0,-6160000000000,-258592452764,0,0,0,289651460977,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-151618915131,0,0,0,61857516175,0,0,0,[],[]⟩
 else ⟨-3223622654627,-5720915466106,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-5658575161754,-11667619501406,-3250520339060,0,0,0,289651460977,0,0,[],[]⟩
 else (if j < 580 then ⟨-5376782328099,-18662241000442,0,594775895793,0,0,0,0,0,[],[]⟩
 else ⟨-5534860129403,-10743114441370,-2703402730344,0,0,0,289651460977,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-1833625000450,-7574965616906,0,167345608881,0,0,0,0,0,[],[]⟩
 else ⟨-5411145097052,-9818609381335,-2156285121627,0,0,0,289651460977,0,0,[],[]⟩)
 else (if j < 588 then ⟨-1711862678927,-3245738602742,0,0,0,61857516175,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-5287430064702,-8894104321299,-1609167512911,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨-1588147646576,-2385281258484,0,0,335689360239,61857516175,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-5163715032351,-7969599261263,-1062049904194,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨-1464432614225,-1590187505656,0,0,211867373691,61857516175,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-5040000000000,-7045094201227,-514932295478,0,0,0,289651460977,0,0,[],[]⟩
 else (if j < 600 then ⟨-1340717581875,-795093752828,0,0,275363591429,61857516175,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-258592452764,0,0,0,289651460977,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,335689360239,61857516175,0,0,0,[],[]⟩
 else ⟨-1108572082360,-12442350053732,0,318112166226,0,5403421197,0,0,0,[],[⟨1,2,122,356892524726⟩]⟩)
 else (if j < 641 then ⟨-5534860129403,-10793737531701,-2735588043582,0,0,0,289651460977,0,0,[],[]⟩
 else (if j < 644 then ⟨-271248894907,-3230244188038,0,20526635653,0,0,0,0,0,[],[⟨1,2,122,185784002977⟩]⟩
 else ⟨-5411145097052,-9869232471665,-2188470434865,0,0,0,289651460977,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1307607543131,-2573226156603,0,0,0,0,0,0,0,[],[⟨1,2,122,290211104540⟩]⟩
 else ⟨-5287430064702,-8944727411629,-1641352826149,0,0,0,289651460977,0,0,[],[]⟩)
 else (if j < 652 then ⟨1040366065899,-1350310117660,0,0,0,0,0,0,0,[],[⟨1,2,122,225051686277⟩]⟩
 else (if j < 653 then ⟨-5163715032351,-8020222351594,-1094235217433,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨544886484215,-397546876414,0,0,0,0,0,0,0,[],[⟨1,2,122,198773438207⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-5040000000000,-7116243483729,-547117608716,0,0,0,289651460977,0,0,[],[]⟩
 else ⟨1111629329958,395134183515,0,0,0,804230966,0,0,0,[],[⟨1,2,122,198371322724⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-258592452764,0,0,0,289651460977,0,0,[],[]⟩
 else (if j < 701 then ⟨0,199070695070,0,0,0,25021943437,0,0,0,[],[⟨2,1,286,167545878919⟩]⟩
 else ⟨700943775672,-3971201625444,0,0,0,0,0,0,0,[],[⟨1,2,156,377069547123⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨1067231844245,-3083295921896,0,0,0,0,0,0,0,[],[⟨1,2,156,375222732089⟩]⟩
 else ⟨522015477599,-2495878588082,0,0,0,0,0,0,0,[],[⟨1,1,162,415979764680⟩]⟩)
 else (if j < 717 then ⟨1053212215615,-1836317612204,0,0,0,0,0,0,0,[],[⟨1,2,156,200922936535⟩,⟨1,1,162,217874744443⟩]⟩
 else (if j < 721 then ⟨-62513987060,-1196055318285,0,0,422944613543,0,0,0,0,[],[]⟩
 else ⟨0,-675520889921,0,0,454037707227,2850603918,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-557374116463,-4452799577422,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-64884750379,-4386489301562,0,17747134616,0,0,0,0,0,[],[⟨1,2,186,495069758846⟩]⟩
 else ⟨21769962120,-3827495057376,0,19774430025,0,0,0,0,0,[],[⟨1,2,186,505490737136⟩]⟩))
 else (if j < 777 then ⟨-125274215345,-3864778589547,0,48443255275,0,0,0,0,0,[],[⟨1,2,186,526195041044⟩]⟩
 else (if j < 781 then ⟨409331559263,-2154630643223,0,0,0,3634549421,0,0,0,[],[⟨1,2,186,481811746230⟩]⟩
 else ⟨0,-1615018671781,0,25311545165,0,0,0,0,0,[],[⟨1,2,186,462252530018⟩]⟩))))))))

def p38_e30T29W1318 : Book := ⟨38,true,false,87494301640165,-129909025087622,0,1207902497338,7087881348029,434307089629165,61857516175,20526635653,⟨83,11,14,1,0,0,0,15⟩,p38_e30T29W1318Rates⟩
def p38_e30T29W1318Root : AcrossRates := ⟨0,0,-12110658088696,0,-2243909932761,2243909932761,0,32⟩
def p38_e30T29W1318Exterior : FrontRates := ⟨20000000000,2303909932761,0,13456793818997⟩

theorem p38_e30T29W1318_upper : weightedUpper p38_e30T29W1318 = -3352024387494 := by decide +kernel

theorem p38_e30T29W1318_private : PrivOK p38_e30T29W1318 := by
  have a : groups.all (fun p => (p38_e30T29W1318.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_e30T29W1318Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_e30T29W1318Test0 : p38_e30T29W1318Keys0.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_e30T29W1318Test2 : p38_e30T29W1318Keys2.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_e30T29W1318Test4 : p38_e30T29W1318Keys4.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_e30T29W1318Test6 : p38_e30T29W1318Keys6.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_e30T29W1318Test8 : p38_e30T29W1318Keys8.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_e30T29W1318Test10 : p38_e30T29W1318Keys10.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_e30T29W1318Test12 : p38_e30T29W1318Keys12.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_e30T29W1318Test14 : p38_e30T29W1318Keys14.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_e30T29W1318Test16 : p38_e30T29W1318Keys16.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_e30T29W1318Test18 : p38_e30T29W1318Keys18.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_e30T29W1318Test20 : p38_e30T29W1318Keys20.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_e30T29W1318Test22 : p38_e30T29W1318Keys22.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_e30T29W1318Test24 : p38_e30T29W1318Keys24.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_e30T29W1318Test26 : p38_e30T29W1318Keys26.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_e30T29W1318Test28 : p38_e30T29W1318Keys28.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_e30T29W1318Test30 : p38_e30T29W1318Keys30.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_e30T29W1318Test32 : p38_e30T29W1318Keys32.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_e30T29W1318Test34 : p38_e30T29W1318Keys34.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_e30T29W1318Test36 : p38_e30T29W1318Keys36.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_e30T29W1318Test38 : p38_e30T29W1318Keys38.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_e30T29W1318Test40 : p38_e30T29W1318Keys40.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_e30T29W1318Test42 : p38_e30T29W1318Keys42.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_e30T29W1318Test44 : p38_e30T29W1318Keys44.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_e30T29W1318Test46 : p38_e30T29W1318Keys46.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_e30T29W1318Test48 : p38_e30T29W1318Keys48.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_e30T29W1318Test50 : p38_e30T29W1318Keys50.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_e30T29W1318Test52 : p38_e30T29W1318Keys52.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_e30T29W1318Test54 : p38_e30T29W1318Keys54.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_e30T29W1318Test56 : p38_e30T29W1318Keys56.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_e30T29W1318Test58 : p38_e30T29W1318Keys58.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_e30T29W1318Test60 : p38_e30T29W1318Keys60.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_e30T29W1318Test62 : p38_e30T29W1318Keys62.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_e30T29W1318Test64 : p38_e30T29W1318Keys64.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_e30T29W1318Test66 : p38_e30T29W1318Keys66.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_e30T29W1318Test68 : p38_e30T29W1318Keys68.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_e30T29W1318Test70 : p38_e30T29W1318Keys70.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_e30T29W1318Test72 : p38_e30T29W1318Keys72.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_e30T29W1318Test74 : p38_e30T29W1318Keys74.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_e30T29W1318Test76 : p38_e30T29W1318Keys76.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_e30T29W1318Test78 : p38_e30T29W1318Keys78.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_e30T29W1318Test80 : p38_e30T29W1318Keys80.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_e30T29W1318Test82 : p38_e30T29W1318Keys82.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_e30T29W1318Test84 : p38_e30T29W1318Keys84.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_e30T29W1318Test86 : p38_e30T29W1318Keys86.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_e30T29W1318Test88 : p38_e30T29W1318Keys88.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_e30T29W1318Test90 : p38_e30T29W1318Keys90.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_e30T29W1318Test92 : p38_e30T29W1318Keys92.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_e30T29W1318Test94 : p38_e30T29W1318Keys94.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_e30T29W1318Test96 : p38_e30T29W1318Keys96.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_e30T29W1318Test98 : p38_e30T29W1318Keys98.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_e30T29W1318Test100 : p38_e30T29W1318Keys100.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_e30T29W1318Test102 : p38_e30T29W1318Keys102.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_e30T29W1318Test104 : p38_e30T29W1318Keys104.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_e30T29W1318Test106 : p38_e30T29W1318Keys106.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_e30T29W1318Test108 : p38_e30T29W1318Keys108.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_e30T29W1318Test110 : p38_e30T29W1318Keys110.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_e30T29W1318Test112 : p38_e30T29W1318Keys112.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_e30T29W1318Test114 : p38_e30T29W1318Keys114.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_e30T29W1318Test116 : p38_e30T29W1318Keys116.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_e30T29W1318Test118 : p38_e30T29W1318Keys118.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_e30T29W1318Test120 : p38_e30T29W1318Keys120.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_e30T29W1318Test122 : p38_e30T29W1318Keys122.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_e30T29W1318Test124 : p38_e30T29W1318Keys124.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_e30T29W1318Test126 : p38_e30T29W1318Keys126.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_e30T29W1318Test128 : p38_e30T29W1318Keys128.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_e30T29W1318Test130 : p38_e30T29W1318Keys130.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_e30T29W1318Test132 : p38_e30T29W1318Keys132.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_e30T29W1318Test134 : p38_e30T29W1318Keys134.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_e30T29W1318Test136 : p38_e30T29W1318Keys136.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_e30T29W1318Test138 : p38_e30T29W1318Keys138.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_e30T29W1318Test140 : p38_e30T29W1318Keys140.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_e30T29W1318Test142 : p38_e30T29W1318Keys142.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_e30T29W1318Test144 : p38_e30T29W1318Keys144.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_e30T29W1318Test146 : p38_e30T29W1318Keys146.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_e30T29W1318Test148 : p38_e30T29W1318Keys148.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_e30T29W1318Test150 : p38_e30T29W1318Keys150.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_e30T29W1318Test152 : p38_e30T29W1318Keys152.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_e30T29W1318Test154 : p38_e30T29W1318Keys154.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_e30T29W1318Test156 : p38_e30T29W1318Keys156.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_e30T29W1318Test158 : p38_e30T29W1318Keys158.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel
private def p38_e30T29W1318Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_e30T29W1318Test160 : p38_e30T29W1318Keys160.all (width38Test p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0) = true := by decide +kernel

theorem p38_e30T29W1318_checked : Width38Checked p38_e30T29W1318 p38_e30T29W1318Root p38_e30T29W1318Exterior 1318 0 := by
  apply width38_of_test
  rw [show groups = p38_e30T29W1318Keys0 ++ p38_e30T29W1318Keys2 ++ p38_e30T29W1318Keys4 ++ p38_e30T29W1318Keys6 ++ p38_e30T29W1318Keys8 ++ p38_e30T29W1318Keys10 ++ p38_e30T29W1318Keys12 ++ p38_e30T29W1318Keys14 ++ p38_e30T29W1318Keys16 ++ p38_e30T29W1318Keys18 ++ p38_e30T29W1318Keys20 ++ p38_e30T29W1318Keys22 ++ p38_e30T29W1318Keys24 ++ p38_e30T29W1318Keys26 ++ p38_e30T29W1318Keys28 ++ p38_e30T29W1318Keys30 ++ p38_e30T29W1318Keys32 ++ p38_e30T29W1318Keys34 ++ p38_e30T29W1318Keys36 ++ p38_e30T29W1318Keys38 ++ p38_e30T29W1318Keys40 ++ p38_e30T29W1318Keys42 ++ p38_e30T29W1318Keys44 ++ p38_e30T29W1318Keys46 ++ p38_e30T29W1318Keys48 ++ p38_e30T29W1318Keys50 ++ p38_e30T29W1318Keys52 ++ p38_e30T29W1318Keys54 ++ p38_e30T29W1318Keys56 ++ p38_e30T29W1318Keys58 ++ p38_e30T29W1318Keys60 ++ p38_e30T29W1318Keys62 ++ p38_e30T29W1318Keys64 ++ p38_e30T29W1318Keys66 ++ p38_e30T29W1318Keys68 ++ p38_e30T29W1318Keys70 ++ p38_e30T29W1318Keys72 ++ p38_e30T29W1318Keys74 ++ p38_e30T29W1318Keys76 ++ p38_e30T29W1318Keys78 ++ p38_e30T29W1318Keys80 ++ p38_e30T29W1318Keys82 ++ p38_e30T29W1318Keys84 ++ p38_e30T29W1318Keys86 ++ p38_e30T29W1318Keys88 ++ p38_e30T29W1318Keys90 ++ p38_e30T29W1318Keys92 ++ p38_e30T29W1318Keys94 ++ p38_e30T29W1318Keys96 ++ p38_e30T29W1318Keys98 ++ p38_e30T29W1318Keys100 ++ p38_e30T29W1318Keys102 ++ p38_e30T29W1318Keys104 ++ p38_e30T29W1318Keys106 ++ p38_e30T29W1318Keys108 ++ p38_e30T29W1318Keys110 ++ p38_e30T29W1318Keys112 ++ p38_e30T29W1318Keys114 ++ p38_e30T29W1318Keys116 ++ p38_e30T29W1318Keys118 ++ p38_e30T29W1318Keys120 ++ p38_e30T29W1318Keys122 ++ p38_e30T29W1318Keys124 ++ p38_e30T29W1318Keys126 ++ p38_e30T29W1318Keys128 ++ p38_e30T29W1318Keys130 ++ p38_e30T29W1318Keys132 ++ p38_e30T29W1318Keys134 ++ p38_e30T29W1318Keys136 ++ p38_e30T29W1318Keys138 ++ p38_e30T29W1318Keys140 ++ p38_e30T29W1318Keys142 ++ p38_e30T29W1318Keys144 ++ p38_e30T29W1318Keys146 ++ p38_e30T29W1318Keys148 ++ p38_e30T29W1318Keys150 ++ p38_e30T29W1318Keys152 ++ p38_e30T29W1318Keys154 ++ p38_e30T29W1318Keys156 ++ p38_e30T29W1318Keys158 ++ p38_e30T29W1318Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_e30T29W1318Test0, p38_e30T29W1318Test2, p38_e30T29W1318Test4, p38_e30T29W1318Test6, p38_e30T29W1318Test8, p38_e30T29W1318Test10, p38_e30T29W1318Test12, p38_e30T29W1318Test14, p38_e30T29W1318Test16, p38_e30T29W1318Test18, p38_e30T29W1318Test20, p38_e30T29W1318Test22, p38_e30T29W1318Test24, p38_e30T29W1318Test26, p38_e30T29W1318Test28, p38_e30T29W1318Test30, p38_e30T29W1318Test32, p38_e30T29W1318Test34, p38_e30T29W1318Test36, p38_e30T29W1318Test38, p38_e30T29W1318Test40, p38_e30T29W1318Test42, p38_e30T29W1318Test44, p38_e30T29W1318Test46, p38_e30T29W1318Test48, p38_e30T29W1318Test50, p38_e30T29W1318Test52, p38_e30T29W1318Test54, p38_e30T29W1318Test56, p38_e30T29W1318Test58, p38_e30T29W1318Test60, p38_e30T29W1318Test62, p38_e30T29W1318Test64, p38_e30T29W1318Test66, p38_e30T29W1318Test68, p38_e30T29W1318Test70, p38_e30T29W1318Test72, p38_e30T29W1318Test74, p38_e30T29W1318Test76, p38_e30T29W1318Test78, p38_e30T29W1318Test80, p38_e30T29W1318Test82, p38_e30T29W1318Test84, p38_e30T29W1318Test86, p38_e30T29W1318Test88, p38_e30T29W1318Test90, p38_e30T29W1318Test92, p38_e30T29W1318Test94, p38_e30T29W1318Test96, p38_e30T29W1318Test98, p38_e30T29W1318Test100, p38_e30T29W1318Test102, p38_e30T29W1318Test104, p38_e30T29W1318Test106, p38_e30T29W1318Test108, p38_e30T29W1318Test110, p38_e30T29W1318Test112, p38_e30T29W1318Test114, p38_e30T29W1318Test116, p38_e30T29W1318Test118, p38_e30T29W1318Test120, p38_e30T29W1318Test122, p38_e30T29W1318Test124, p38_e30T29W1318Test126, p38_e30T29W1318Test128, p38_e30T29W1318Test130, p38_e30T29W1318Test132, p38_e30T29W1318Test134, p38_e30T29W1318Test136, p38_e30T29W1318Test138, p38_e30T29W1318Test140, p38_e30T29W1318Test142, p38_e30T29W1318Test144, p38_e30T29W1318Test146, p38_e30T29W1318Test148, p38_e30T29W1318Test150, p38_e30T29W1318Test152, p38_e30T29W1318Test154, p38_e30T29W1318Test156, p38_e30T29W1318Test158, p38_e30T29W1318Test160]

end Erdos151.Order67.Master
