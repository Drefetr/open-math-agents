import order67_lean.master.Boost35

/-! Integer prices for 35 highs at active order at least 28 and excess at most 24. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p35_edge60Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,32814890421,0,194835723595,0,0,[],[]⟩
 else ⟨0,0,0,0,750487000586,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,32814890421,0,37950824949,434703154242,0,[(10,156884898645)],[]⟩
 else (if j < 57 then ⟨0,0,-65629780843,0,32814890421,0,138174916841,0,0,[(10,56660806754)],[]⟩
 else ⟨-4976037590436,0,0,0,654819589226,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-65629780843,0,32814890421,0,94073039973,96759986725,0,[(9,100762683621)],[]⟩
 else ⟨0,-10363089952190,0,0,32814890421,0,433872709053,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-15173968535651,0,0,602623614312,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10363089952190,0,0,32814890421,0,34660008455,307435604045,0,[(9,160175715140)],[]⟩
 else ⟨-65629780843,0,-131259561686,0,32814890421,0,172784232577,0,0,[(11,22051491017)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-4348093158350,0,0,0,568122812610,0,0,0,0,[],[]⟩
 else ⟨-65629780843,0,-131259561686,0,32814890421,0,157560960586,0,0,[(8,60757812440)],[]⟩)
 else (if j < 117 then ⟨0,-11381095544289,-65629780843,0,32814890421,0,194835723595,0,0,[],[]⟩
 else (if j < 118 then ⟨-283619272908,-12161048544787,0,35452409114,32814890421,0,0,0,0,[],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,81561879461,96086587205,0,[(8,113273844134)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10322583227449,0,0,32814890421,0,194835723595,0,0,[],[]⟩
 else ⟨0,-15835914456780,0,101432450829,443042054307,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10322583227449,0,0,32814890421,0,34006236048,152490068161,0,[(8,160829487547)],[]⟩
 else (if j < 169 then ⟨-131259561686,0,-278364607685,0,32814890421,0,194835723595,0,0,[],[]⟩
 else ⟨-3781411597686,0,0,0,489083894922,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-131259561686,0,-196889342529,0,32814890421,0,237954375705,0,0,[(8,20252604147)],[]⟩
 else ⟨-65629780843,-12439607861129,-131259561686,0,32814890421,0,160183380567,0,0,[(7,34652343027)],[]⟩)
 else (if j < 174 then ⟨-3341459243396,-15863963747024,0,10609030239,431684543002,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-65629780843,-12439607861129,-131259561686,0,32814890421,0,136478462744,0,0,[(7,69437499931)],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,194835723595,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-3112095945939,-15177528652069,0,48881225846,372945657818,0,0,0,0,[],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,64748396965,100507120544,0,[(7,130087326630)],[]⟩)
 else (if j < 181 then ⟨0,-10322583227449,0,0,32814890421,0,194835723595,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-13107103469875,0,0,350114606816,0,0,0,0,[],[]⟩
 else ⟨0,-10322583227449,0,0,32814890421,0,32814890421,0,0,[(7,162020833173)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-196889342529,0,-668036054874,0,32814890421,0,194835723595,0,0,[],[]⟩
 else ⟨-3267444600806,0,0,0,416634297706,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-196889342529,0,-262519123372,0,32814890421,0,380295299274,162020833173,0,[],[]⟩
 else (if j < 229 then ⟨-131259561686,-12985801780887,-278364607685,0,32814890421,0,194835723595,0,0,[],[]⟩
 else ⟨-2752684833375,-16033470865908,0,0,360493049383,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-131259561686,-12985801780887,-196889342529,0,32814890421,0,240133979197,0,0,[(9,18002314797)],[]⟩
 else ⟨-65629780843,-12439607861129,-131259561686,0,32814890421,0,146322443357,0,0,[(5,48513280238)],[]⟩)
 else (if j < 234 then ⟨-2327337782279,-14764379773501,0,4504565067,311023825534,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-65629780843,-12439607861129,-131259561686,0,32814890421,0,118134191952,0,0,[(6,81010416587)],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,194835723595,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-2134507763233,-14146444575566,0,45060090574,254568270251,0,0,0,0,[],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,51818081593,48001686145,0,[(6,143017642002)],[]⟩)
 else (if j < 241 then ⟨0,-10728090000714,0,0,32814890421,0,194835723595,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-18752383417453,0,0,32814890421,0,0,0,0,[],[]⟩
 else ⟨0,-10322583227449,0,0,32814890421,0,32814890421,0,0,[(6,185068726696)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-262519123372,0,-1057707502063,0,32814890421,0,194835723595,0,0,[],[]⟩
 else ⟨-11677419084614,0,0,0,32814890421,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-196889342529,-13880499712838,-668036054874,0,32814890421,0,194835723595,0,0,[],[]⟩
 else (if j < 288 then ⟨-11759463817979,-13880499712838,0,0,32814890421,0,0,0,0,[],[]⟩
 else ⟨-131259561686,-12985801780887,-278364607685,0,32814890421,0,194835723595,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-12492670328222,-12985801780887,0,0,32814890421,0,0,0,0,[],[]⟩
 else ⟨-65629780843,-12439607861129,-131259561686,0,32814890421,0,113980256531,0,0,[(3,80855467063)],[]⟩)
 else (if j < 294 then ⟨-65629780843,-21949871515480,0,0,32814890421,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-65629780843,-12439607861129,-131259561686,0,32814890421,0,83971910224,622575634187,0,[(10,110863813371)],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,32814890421,0,0,[(3,81475265156),(4,80545568017)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-17128033417453,0,0,32814890421,0,0,0,0,[],[]⟩
 else ⟨0,-11381095544289,-65629780843,0,32814890421,0,32814890421,810104165865,0,[(10,162020833173)],[]⟩)
 else (if j < 301 then ⟨0,-10392331315112,0,0,32814890421,0,32814890421,0,0,[(5,168636557962)],[]⟩
 else (if j < 302 then ⟨0,-14208678646300,0,0,32814890421,0,0,0,0,[],[]⟩
 else ⟨0,-10392331315112,0,0,32814890421,0,32814890421,533529443589,0,[(10,162020833173)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4294736577124,0,-3914668945517,181180729222,13654994373,0,194835723595,0,0,[],[]⟩
 else ⟨8997632690131,0,0,67688934253,0,32814890421,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4557806127337,-10421593373070,-1948781904417,90870977208,67756219174,32814890421,194835723595,0,0,[],[]⟩
 else (if j < 344 then ⟨-323668250998,-2938785491628,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨4333767690478,-10481720185078,-2245237395701,127079504420,67756219174,32814890421,173477622981,0,0,[(5,21358100614)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-1156178372091,-2202324704958,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨5378920644888,-7174261441769,-984114161071,4639107724,185557508146,32814890421,351183026535,0,0,[],[]⟩)
 else (if j < 352 then ⟨9403766295648,-13886796076491,0,32814890421,0,32814890421,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5291795511245,-6916019569243,-1080517510163,23733472035,171102251559,32814890421,231294805863,0,0,[(4,171119052808)],[]⟩
 else ⟨9469396076491,-8849785264299,0,32814890421,0,32814890421,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5466412302655,-6003422884084,-885680527325,10110095714,174615532166,32814890421,166389423415,0,0,[(4,215023880550)],[]⟩
 else ⟨9535025857334,-5801326864647,0,32814890421,0,32814890421,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5253697299978,-759390172197,0,180586281459,32814890421,138248037121,0,0,[(4,260082680067)],[]⟩
 else (if j < 392 then ⟨0,-3686384584153,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨4119866841298,0,-4577440280164,194835723595,0,0,1208083043307,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨2803536846517,0,0,12561528051,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4294736577124,-13656359185286,-3914668945517,181180729222,13654994373,0,194835723595,0,0,[],[]⟩
 else ⟨2511046501686,-3675246278299,0,12561528051,0,32814890421,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5189840056857,-8683500066889,-1158739492516,11866736018,100404354477,32814890421,415893157870,0,0,[(8,39502120595)],[]⟩
 else (if j < 404 then ⟨2463273512682,-2938785491628,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨5160535949560,-8300251620040,-1211777071849,23733472035,171102251559,32814890421,429974370342,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨2023383635842,-2202324704958,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨5366234580255,-7196462054878,-993628709547,6224865804,182385991987,32814890421,270294871844,0,0,[],[]⟩)
 else (if j < 412 then ⟨9403766295648,-8027636399897,0,32814890421,0,32814890421,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5481663287526,-6488817072612,-890649733882,0,194835723595,32814890421,186525861680,0,0,[(3,220247579733)],[]⟩
 else ⟨9509902801232,-5111934131448,0,12561528051,0,32814890421,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5547293068369,-5828772829548,-825019953039,0,194835723595,32814890421,162824149817,0,0,[(3,243541798901)],[]⟩
 else ⟨9575532582075,-3267776199756,0,12561528051,0,32814890421,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5188883399981,-759390172197,0,176943026006,32406949998,100673336935,0,0,[(3,302077492683)],[]⟩
 else (if j < 452 then ⟨0,-1931769168307,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨4951584812394,-12556256900826,-2859384360481,90870977208,67756219174,0,1091551047578,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5202022343284,-4135353447845,0,0,12561528051,0,0,0,0,[],[]⟩
 else ⟨5429398827552,-10410380916384,-1928752723699,39347947918,155487775676,0,749661130227,0,0,[],[]⟩)
 else (if j < 460 then ⟨5174177232173,-5300380104276,0,86431247414,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5716162014782,-8906705700817,-1286077062765,11706272120,183129451475,0,451041133953,0,0,[],[]⟩
 else ⟨9850819841089,-10235999058166,0,34874043831,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5350403725840,-7785480173536,-1021909295568,0,177956236852,32814890421,196391694851,0,0,[(2,203376708371)],[]⟩
 else ⟨9338136514806,-6911696055099,0,32814890421,0,32814890421,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5416033506683,-7109313933629,-956279514725,0,194835723595,32814890421,125952766648,0,0,[(2,204559063638)],[]⟩
 else (if j < 472 then ⟨9444273020389,-4544514291512,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨5481663287526,-6488817072612,-890649733882,0,194835723595,32814890421,32814890421,0,0,[(2,239500392391)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9509902801232,-3067291221745,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else ⟨5553820115138,-5818554847170,-825019953039,0,194835723595,32406949998,81896309604,0,0,[(2,219524615497)],[]⟩)
 else (if j < 480 then ⟨9575532582075,-1847247695967,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5364069499984,-759390172197,0,194835723595,32406949998,82056709978,0,0,[(2,200364719448)],[]⟩
 else ⟨0,-915807606422,0,12561528051,0,32814890421,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10533361930225,-1955543800975,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨6990552280603,-4293361930225,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9624038648726,-1594371238058,0,0,0,194835723595,0,0,[],[]⟩
 else (if j < 520 then ⟨7430765891325,-3562286798095,0,7427006224,0,0,0,0,0,[],[]⟩
 else ⟨0,-8714715367228,-1233198675140,0,0,0,194835723595,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨7886983284367,-2662431874503,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7805392085730,-1021909295568,0,0,0,194835723595,0,0,[],[]⟩)
 else (if j < 528 then ⟨9378643239546,-3863233175229,0,12561528051,0,32814890421,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-6949510301161,-956279514725,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨9444273020389,-2486018434364,0,0,0,32814890421,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6244460786013,-890649733882,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨9509902801232,-1445326639870,0,0,0,32814890421,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5669671447189,-825019953039,0,0,0,194835723595,0,0,[],[]⟩
 else (if j < 540 then ⟨7888522975462,-429657926722,0,0,0,32814890421,0,0,0,[],[]⟩
 else ⟨0,-5280000000000,-759390172197,0,0,0,194835723595,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,32814890421,0,0,0,[],[]⟩
 else ⟨7942485163907,-7681889117636,0,134604946043,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9782047131106,-1594371238058,0,0,0,194835723595,0,0,[],[]⟩
 else (if j < 580 then ⟨8770126240032,-7424215643704,0,161757021358,0,0,0,0,0,[],[]⟩
 else ⟨0,-8872723849608,-1233198675140,0,0,0,194835723595,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9970940029393,-2989220148346,0,14854012447,0,0,0,0,0,[],[]⟩
 else ⟨0,-7963400568110,-1021909295568,0,0,0,194835723595,0,0,[],[]⟩)
 else (if j < 588 then ⟨9378643239546,-1925971087832,0,0,68816514621,32814890421,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7054077286611,-956279514725,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨9444273020389,-1342070821382,0,0,90874071468,32814890421,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6299342894378,-890649733882,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨9509902801232,-859315853444,0,0,138642017423,32814890421,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5844857547192,-825019953039,0,0,0,194835723595,0,0,[],[]⟩
 else (if j < 600 then ⟨9580427867152,-429657926722,0,0,179110222553,32610920210,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-759390172197,0,0,0,194835723595,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,182422013363,32406949998,0,0,0,[],[]⟩
 else ⟨10444467625419,-6146517661359,0,114556252296,0,0,0,0,0,[],[⟨1,2,122,216122538815⟩]⟩)
 else (if j < 641 then ⟨0,-9030732331988,-1233198675140,0,0,0,194835723595,0,0,[],[]⟩
 else (if j < 644 then ⟨11211350662390,-3129832650048,0,25760388344,0,0,0,0,0,[],[⟨1,2,122,217641481396⟩]⟩
 else ⟨0,-8121409050490,-1021909295568,0,0,0,194835723595,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10433502536215,-1777428524935,0,0,0,0,0,0,0,[],[⟨2,1,286,102602883765⟩]⟩
 else ⟨0,-7212085768992,-956279514725,0,0,0,194835723595,0,0,[],[]⟩)
 else (if j < 652 then ⟨10039497019670,-1296509478435,0,0,0,20253362370,0,0,0,[],[⟨2,1,286,97915775351⟩]⟩
 else (if j < 653 then ⟨0,-6474528994381,-890649733882,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨9875756343741,-1081805225107,0,6150437438,0,32814890421,0,0,0,[],[⟨1,2,122,9523413040⟩,⟨2,1,286,102904354755⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6020043647195,-825019953039,0,0,0,194835723595,0,0,[],[]⟩
 else ⟨9681830968357,-475983460249,0,0,0,21754520511,0,0,0,[],[⟨2,1,286,117135628348⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-759390172197,0,0,0,194835723595,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-233617028102,0,0,0,32814890421,0,0,0,[],[⟨2,1,286,114899875580⟩]⟩
 else ⟨11084700898241,-2855288968234,0,0,0,0,0,0,0,[],[⟨1,2,156,239221437203⟩,⟨1,1,162,33875522676⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11150330679084,-2184775679033,0,0,0,0,0,0,0,[],[⟨1,2,156,239221437203⟩,⟨1,1,162,33875522676⟩]⟩
 else ⟨10782963931385,-1820367142727,0,0,0,0,0,0,0,[],[⟨1,1,162,295820132811⟩]⟩)
 else (if j < 717 then ⟨10877450307624,-1422779105486,0,0,0,0,0,0,0,[],[⟨1,1,162,310248430509⟩]⟩
 else (if j < 721 then ⟨9978653797031,-1392448078291,0,0,367412338304,3171516158,0,0,0,[],[]⟩
 else ⟨0,-1019872058851,0,0,368230393335,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3148357235945,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10302099249683,-3385497380050,0,0,0,0,0,0,0,[],[⟨1,2,186,405601066925⟩]⟩
 else ⟨10126557353192,-3377482893725,0,5486383770,0,0,0,0,0,[],[⟨1,2,186,447348965975⟩]⟩))
 else (if j < 777 then ⟨9778462842031,-3292882722133,0,13707970584,0,0,0,0,0,[],[⟨1,2,186,475420849799⟩]⟩
 else (if j < 781 then ⟨8240753244401,-3504293429320,0,74714139736,0,0,0,0,0,[],[⟨1,2,186,447779174001⟩]⟩
 else ⟨0,-3335968899304,0,79004241190,0,0,0,0,0,[],[⟨1,2,186,454661640749⟩]⟩))))))))

def p35_edge60 : Book := ⟨35,true,false,83003705973947,-105068180082075,7370512730716,243496098329,7370512730716,446436693612906,32814890421,12561528051,⟨150,10,15,1,0,0,0,24⟩,p35_edge60Rates⟩
def p35_edge60Root : AcrossRates := ⟨0,0,0,1460976589975,0,0,4,24⟩

theorem p35_edge60_upper : weightedUpper p35_edge60 = -1007840043250 := by decide +kernel

theorem p35_edge60_private : PrivOK p35_edge60 := by
  have a : groups.all (fun p => (p35_edge60.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_edge60Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_edge60Test0 : p35_edge60Keys0.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_edge60Test2 : p35_edge60Keys2.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_edge60Test4 : p35_edge60Keys4.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_edge60Test6 : p35_edge60Keys6.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_edge60Test8 : p35_edge60Keys8.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_edge60Test10 : p35_edge60Keys10.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_edge60Test12 : p35_edge60Keys12.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_edge60Test14 : p35_edge60Keys14.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_edge60Test16 : p35_edge60Keys16.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_edge60Test18 : p35_edge60Keys18.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_edge60Test20 : p35_edge60Keys20.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_edge60Test22 : p35_edge60Keys22.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_edge60Test24 : p35_edge60Keys24.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_edge60Test26 : p35_edge60Keys26.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_edge60Test28 : p35_edge60Keys28.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_edge60Test30 : p35_edge60Keys30.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_edge60Test32 : p35_edge60Keys32.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_edge60Test34 : p35_edge60Keys34.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_edge60Test36 : p35_edge60Keys36.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_edge60Test38 : p35_edge60Keys38.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_edge60Test40 : p35_edge60Keys40.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_edge60Test42 : p35_edge60Keys42.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_edge60Test44 : p35_edge60Keys44.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_edge60Test46 : p35_edge60Keys46.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_edge60Test48 : p35_edge60Keys48.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_edge60Test50 : p35_edge60Keys50.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_edge60Test52 : p35_edge60Keys52.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_edge60Test54 : p35_edge60Keys54.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_edge60Test56 : p35_edge60Keys56.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_edge60Test58 : p35_edge60Keys58.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_edge60Test60 : p35_edge60Keys60.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_edge60Test62 : p35_edge60Keys62.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_edge60Test64 : p35_edge60Keys64.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_edge60Test66 : p35_edge60Keys66.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_edge60Test68 : p35_edge60Keys68.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_edge60Test70 : p35_edge60Keys70.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_edge60Test72 : p35_edge60Keys72.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_edge60Test74 : p35_edge60Keys74.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_edge60Test76 : p35_edge60Keys76.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_edge60Test78 : p35_edge60Keys78.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_edge60Test80 : p35_edge60Keys80.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_edge60Test82 : p35_edge60Keys82.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_edge60Test84 : p35_edge60Keys84.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_edge60Test86 : p35_edge60Keys86.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_edge60Test88 : p35_edge60Keys88.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_edge60Test90 : p35_edge60Keys90.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_edge60Test92 : p35_edge60Keys92.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_edge60Test94 : p35_edge60Keys94.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_edge60Test96 : p35_edge60Keys96.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_edge60Test98 : p35_edge60Keys98.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_edge60Test100 : p35_edge60Keys100.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_edge60Test102 : p35_edge60Keys102.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_edge60Test104 : p35_edge60Keys104.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_edge60Test106 : p35_edge60Keys106.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_edge60Test108 : p35_edge60Keys108.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_edge60Test110 : p35_edge60Keys110.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_edge60Test112 : p35_edge60Keys112.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_edge60Test114 : p35_edge60Keys114.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_edge60Test116 : p35_edge60Keys116.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_edge60Test118 : p35_edge60Keys118.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_edge60Test120 : p35_edge60Keys120.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_edge60Test122 : p35_edge60Keys122.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_edge60Test124 : p35_edge60Keys124.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_edge60Test126 : p35_edge60Keys126.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_edge60Test128 : p35_edge60Keys128.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_edge60Test130 : p35_edge60Keys130.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_edge60Test132 : p35_edge60Keys132.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_edge60Test134 : p35_edge60Keys134.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_edge60Test136 : p35_edge60Keys136.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_edge60Test138 : p35_edge60Keys138.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_edge60Test140 : p35_edge60Keys140.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_edge60Test142 : p35_edge60Keys142.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_edge60Test144 : p35_edge60Keys144.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_edge60Test146 : p35_edge60Keys146.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_edge60Test148 : p35_edge60Keys148.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_edge60Test150 : p35_edge60Keys150.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_edge60Test152 : p35_edge60Keys152.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_edge60Test154 : p35_edge60Keys154.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_edge60Test156 : p35_edge60Keys156.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_edge60Test158 : p35_edge60Keys158.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel
private def p35_edge60Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_edge60Test160 : p35_edge60Keys160.all (boost35Test p35_edge60 p35_edge60Root 120000000000) = true := by decide +kernel

theorem p35_edge60_checked : Boost35Checked p35_edge60 p35_edge60Root 120000000000 := by
  apply boost35_of_test
  rw [show groups = p35_edge60Keys0 ++ p35_edge60Keys2 ++ p35_edge60Keys4 ++ p35_edge60Keys6 ++ p35_edge60Keys8 ++ p35_edge60Keys10 ++ p35_edge60Keys12 ++ p35_edge60Keys14 ++ p35_edge60Keys16 ++ p35_edge60Keys18 ++ p35_edge60Keys20 ++ p35_edge60Keys22 ++ p35_edge60Keys24 ++ p35_edge60Keys26 ++ p35_edge60Keys28 ++ p35_edge60Keys30 ++ p35_edge60Keys32 ++ p35_edge60Keys34 ++ p35_edge60Keys36 ++ p35_edge60Keys38 ++ p35_edge60Keys40 ++ p35_edge60Keys42 ++ p35_edge60Keys44 ++ p35_edge60Keys46 ++ p35_edge60Keys48 ++ p35_edge60Keys50 ++ p35_edge60Keys52 ++ p35_edge60Keys54 ++ p35_edge60Keys56 ++ p35_edge60Keys58 ++ p35_edge60Keys60 ++ p35_edge60Keys62 ++ p35_edge60Keys64 ++ p35_edge60Keys66 ++ p35_edge60Keys68 ++ p35_edge60Keys70 ++ p35_edge60Keys72 ++ p35_edge60Keys74 ++ p35_edge60Keys76 ++ p35_edge60Keys78 ++ p35_edge60Keys80 ++ p35_edge60Keys82 ++ p35_edge60Keys84 ++ p35_edge60Keys86 ++ p35_edge60Keys88 ++ p35_edge60Keys90 ++ p35_edge60Keys92 ++ p35_edge60Keys94 ++ p35_edge60Keys96 ++ p35_edge60Keys98 ++ p35_edge60Keys100 ++ p35_edge60Keys102 ++ p35_edge60Keys104 ++ p35_edge60Keys106 ++ p35_edge60Keys108 ++ p35_edge60Keys110 ++ p35_edge60Keys112 ++ p35_edge60Keys114 ++ p35_edge60Keys116 ++ p35_edge60Keys118 ++ p35_edge60Keys120 ++ p35_edge60Keys122 ++ p35_edge60Keys124 ++ p35_edge60Keys126 ++ p35_edge60Keys128 ++ p35_edge60Keys130 ++ p35_edge60Keys132 ++ p35_edge60Keys134 ++ p35_edge60Keys136 ++ p35_edge60Keys138 ++ p35_edge60Keys140 ++ p35_edge60Keys142 ++ p35_edge60Keys144 ++ p35_edge60Keys146 ++ p35_edge60Keys148 ++ p35_edge60Keys150 ++ p35_edge60Keys152 ++ p35_edge60Keys154 ++ p35_edge60Keys156 ++ p35_edge60Keys158 ++ p35_edge60Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_edge60Test0, p35_edge60Test2, p35_edge60Test4, p35_edge60Test6, p35_edge60Test8, p35_edge60Test10, p35_edge60Test12, p35_edge60Test14, p35_edge60Test16, p35_edge60Test18, p35_edge60Test20, p35_edge60Test22, p35_edge60Test24, p35_edge60Test26, p35_edge60Test28, p35_edge60Test30, p35_edge60Test32, p35_edge60Test34, p35_edge60Test36, p35_edge60Test38, p35_edge60Test40, p35_edge60Test42, p35_edge60Test44, p35_edge60Test46, p35_edge60Test48, p35_edge60Test50, p35_edge60Test52, p35_edge60Test54, p35_edge60Test56, p35_edge60Test58, p35_edge60Test60, p35_edge60Test62, p35_edge60Test64, p35_edge60Test66, p35_edge60Test68, p35_edge60Test70, p35_edge60Test72, p35_edge60Test74, p35_edge60Test76, p35_edge60Test78, p35_edge60Test80, p35_edge60Test82, p35_edge60Test84, p35_edge60Test86, p35_edge60Test88, p35_edge60Test90, p35_edge60Test92, p35_edge60Test94, p35_edge60Test96, p35_edge60Test98, p35_edge60Test100, p35_edge60Test102, p35_edge60Test104, p35_edge60Test106, p35_edge60Test108, p35_edge60Test110, p35_edge60Test112, p35_edge60Test114, p35_edge60Test116, p35_edge60Test118, p35_edge60Test120, p35_edge60Test122, p35_edge60Test124, p35_edge60Test126, p35_edge60Test128, p35_edge60Test130, p35_edge60Test132, p35_edge60Test134, p35_edge60Test136, p35_edge60Test138, p35_edge60Test140, p35_edge60Test142, p35_edge60Test144, p35_edge60Test146, p35_edge60Test148, p35_edge60Test150, p35_edge60Test152, p35_edge60Test154, p35_edge60Test156, p35_edge60Test158, p35_edge60Test160]

end Erdos151.Order67.Master
