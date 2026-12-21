import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front6Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-4918925430492,0,83807651510,0,83807651510,0,0,[(10,646463507883)],[]⟩
 else ⟨0,0,0,0,83807651510,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,83807651510,0,85424410077,439094297860,0,[(10,198480394620)],[]⟩
 else (if j < 57 then ⟨0,0,-4901566988152,0,83807651510,0,83807651510,0,0,[(9,653274114122)],[]⟩
 else ⟨0,0,0,0,83807651510,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-167615303020,0,83807651510,0,137143531357,175336118091,0,[(9,146761273340)],[]⟩
 else ⟨0,-13082615287449,-4185872388847,0,83807651510,0,83807651510,0,0,[(10,200097153187)],[]⟩)
 else (if j < 62 then ⟨0,-12747384681409,0,0,83807651510,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-13082615287449,0,0,83807651510,0,83807651510,255164730339,0,[(9,200097153187)],[]⟩
 else ⟨-167615303020,0,-1590881102313,0,83807651510,0,83807651510,0,0,[(10,200097153187)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-167615303020,0,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨-167615303020,0,-335230606040,0,83807651510,0,202706202776,0,0,[(8,93165129449)],[]⟩)
 else (if j < 117 then ⟨0,-13826850351016,-2856825145806,0,83807651510,0,83807651510,0,0,[(1,200097153187)],[]⟩
 else (if j < 118 then ⟨0,-13826850351016,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,131454355045,74088255248,0,[(8,152450449652)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-12914999984429,0,0,83807651510,0,572788204654,0,0,[],[]⟩
 else ⟨0,-12747384681409,0,0,83807651510,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-12914999984429,0,0,83807651510,0,85910186095,38247300477,0,[(8,197994618602)],[]⟩
 else (if j < 169 then ⟨-335230606040,0,-502845909061,0,83807651510,0,783562623620,0,0,[(7,49303818460)],[]⟩
 else ⟨-335230606040,0,0,0,83807651510,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-335230606040,0,-502845909061,0,83807651510,0,278032810894,0,0,[(8,43140841153)],[]⟩
 else ⟨-167615303020,-14906316020623,-335230606040,0,83807651510,0,524637411472,0,0,[(3,248440345198)],[]⟩)
 else (if j < 174 then ⟨-167615303020,-14906316020623,0,0,83807651510,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-167615303020,-14906316020623,-335230606040,0,83807651510,0,182662438678,0,0,[(7,64617892554),(8,36624473465)],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,561110246421,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-13826850351016,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,116904089980,23489661047,0,[(7,167000714716)],[]⟩)
 else (if j < 181 then ⟨0,-12747384681409,0,0,83807651510,0,495476576151,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-12747384681409,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-12747384681409,0,0,83807651510,0,83807651510,0,0,[(7,186982290379),(10,13114862807)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-502845909061,0,-725528789233,0,83807651510,0,283904804697,0,0,[],[]⟩
 else ⟨-502845909061,0,0,0,83807651510,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-502845909061,0,-670461212081,0,83807651510,0,416104789198,55067577152,0,[],[]⟩
 else (if j < 229 then ⟨-335230606040,-15589972967393,-502845909061,0,83807651510,0,214879458853,0,0,[(5,69025345844)],[]⟩
 else ⟨-335230606040,-15589972967393,0,0,83807651510,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-335230606040,-15589972967393,-502845909061,0,83807651510,0,281032143754,0,0,[(8,43140841153)],[]⟩
 else ⟨-167615303020,-14906316020623,-335230606040,0,83807651510,0,283904804697,0,0,[],[]⟩)
 else (if j < 234 then ⟨-167615303020,-14906316020623,0,0,83807651510,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-167615303020,-14906316020623,-335230606040,0,83807651510,0,168164400817,0,0,[(6,90301097720),(8,25439306159)],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,283904804697,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-13826850351016,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,105740054608,0,0,[(6,168869186834),(10,9295563254)],[]⟩)
 else (if j < 241 then ⟨0,-12747384681409,0,0,83807651510,0,349349021268,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-12747384681409,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-12747384681409,0,0,83807651510,0,83807651510,0,0,[(6,222389945519)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-670461212081,0,-1293338398627,0,83807651510,0,283904804697,0,0,[],[]⟩
 else ⟨-670461212081,0,0,0,83807651510,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-502845909061,-16545669285763,-725528789233,0,83807651510,0,283904804697,0,0,[],[]⟩
 else (if j < 288 then ⟨-502845909061,-16545669285763,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨-335230606040,-15596098134674,-502845909061,0,83807651510,0,168862561623,0,0,[(3,115042243074)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-335230606040,-15596098134674,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨-167615303020,-14906316020623,-335230606040,0,83807651510,0,134840597578,0,0,[(5,149064207119)],[]⟩)
 else (if j < 294 then ⟨-167615303020,-14906316020623,0,0,83807651510,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-167615303020,-14906316020623,-335230606040,0,83807651510,0,134960029726,744126714112,0,[(10,148944774971)],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,83807651510,0,0,[(5,200097153187)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-13826850351016,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-13826850351016,-167615303020,0,83807651510,0,83807651510,1000485765933,0,[(10,200097153187)],[]⟩)
 else (if j < 301 then ⟨0,-12747384681409,0,0,83807651510,0,83807651510,0,0,[(5,212711086227)],[]⟩
 else (if j < 302 then ⟨0,-12747384681409,0,0,83807651510,0,0,0,0,[],[]⟩
 else ⟨0,-12747384681409,0,0,83807651510,0,88331695071,892175665120,0,[(10,195573109625)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨6666568293423,0,-3221643590029,115342484111,0,0,283904804697,0,0,[],[]⟩
 else ⟨11363638420608,0,0,68208718212,474785575544,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5332864077241,-12562696270673,-2920322550102,135392120991,115342484111,83807651510,844719859457,0,0,[(1,280924985426)],[]⟩
 else (if j < 344 then ⟨10752371452126,-4946727752311,0,9621609676,420747886630,64303278925,0,0,0,[],[]⟩
 else ⟨4920712736297,-13381798036224,-3477415552037,207862951486,76041853211,83807651510,802460851487,0,0,[(4,61573577207)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨10552493223979,-3944454849066,0,3973129542,376090661325,83807651510,0,0,0,[],[]⟩
 else ⟨6328491700755,-9840695017855,-1924694926588,52842493806,197892111295,83807651510,283904804697,0,0,[],[]⟩)
 else (if j < 352 then ⟨10736001045166,-2770272883642,0,0,330061131082,83807651510,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6496107003775,-9222641036103,-1757079623567,52842493806,197892111295,83807651510,364991273725,0,0,[],[]⟩
 else ⟨10903616348186,-1735488914815,0,0,287641958280,83807651510,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6663722306795,-8090519287109,-1589464320547,52842493806,125680004325,83807651510,147563002359,0,0,[(10,152503274980)],[]⟩
 else ⟨11071231651206,-803271231631,0,0,253871339604,83807651510,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6118535621777,-1210479042301,0,134136134207,83807651510,83807651510,0,0,[(4,520563546293)],[]⟩
 else (if j < 392 then ⟨0,-3675871958768,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨6498952990402,0,-3789453199423,115342484111,0,0,1402067246830,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨9705808557920,0,0,2030076797,475818082388,83807651510,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5318069728733,-16948380916145,-5918640719408,283904804697,0,0,1116002959286,0,0,[],[]⟩
 else ⟨10813801620444,-5936073302773,0,4416030782,436364623312,53892121137,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5332864077241,-12468702734252,-2920322550102,135392120991,115342484111,83807651510,921179332199,0,0,[(2,140462492713)],[]⟩
 else (if j < 404 then ⟨10354586712679,-4745318075432,0,11545931611,376869038099,83807651510,0,0,0,[],[]⟩
 else ⟨6160876397735,-10291133696586,-2092310229608,52842493806,197892111295,83807651510,620023088883,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10568385742146,-3493508409382,0,0,339736902348,83807651510,0,0,0,[],[]⟩
 else ⟨6291186880986,-9673079714835,-1924694926588,52842493806,197892111295,83807651510,365133496290,0,0,[],[]⟩)
 else (if j < 412 then ⟨11042569951216,-2383389860374,0,0,306701274058,68479206208,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6918846954227,-8236541642949,-1545709648342,0,283904804697,83807651510,133699180842,0,0,[(3,73741511069),(10,76464112786)],[]⟩
 else ⟨10903616348186,-1576918468511,0,0,267820652492,83807651510,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨7086462257247,-7393268321832,-1378094345321,0,283904804697,83807651510,85592314763,0,0,[(2,524467663134)],[]⟩
 else ⟨11071231651206,-3622305466296,0,0,0,83807651510,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6549995000715,-1210479042301,0,283904804697,83807651510,172617052304,0,0,[(2,440660011624)],[]⟩
 else (if j < 452 then ⟨0,-2051118821801,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨7421692863287,-11096745132231,-2383786163443,0,115342484111,0,1183622447959,0,0,[(2,219906354895)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨11582595265793,-6925418853235,0,10684057799,483988717432,0,0,0,0,[],[]⟩
 else ⟨7068968367523,-11742390755641,-2791578236360,65042474848,218862329849,0,1363866819286,0,0,[],[]⟩)
 else (if j < 460 then ⟨7202551402389,-3941371359286,0,0,138678539571,83807651510,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6963004645392,-10827016982697,-2438810406491,65042474848,218862329849,17098689072,873732849540,0,0,[(5,30670317223)],[]⟩
 else ⟨10366546412163,-4233350678426,0,8556006741,326951021921,83807651510,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨7609782064973,-9599317112141,-2038318608069,39344588422,224887922064,0,309875266612,0,0,[(2,242575568101)],[]⟩
 else ⟨10568385742146,-7400124707519,0,0,0,83807651510,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6751231651206,-8686980321680,-1713324951362,0,283904804697,83807651510,230566928477,0,0,[(10,92279599587)],[]⟩
 else (if j < 472 then ⟨10736001045166,-5257665593954,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨6918846954227,-8068926339929,-1545709648342,0,283904804697,83807651510,83807651510,0,0,[(2,492932830533)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10903616348186,-3352867206150,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨7086462257247,-7225653018812,-1378094345321,0,283904804697,83807651510,184789647845,0,0,[(2,409125179023)],[]⟩)
 else (if j < 480 then ⟨11071231651206,-1936633256825,0,0,0,83807651510,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6382379697695,-1210479042301,0,283904804697,83807651510,420903247800,0,0,[(2,325317527513)],[]⟩
 else ⟨0,-832553969076,0,0,0,83807651510,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-11143450888095,-2383786163443,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨7411064690433,-4903450888095,0,0,0,83807651510,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10228077115150,-2216170860423,0,0,0,283904804697,0,0,[],[]⟩
 else (if j < 520 then ⟨7800235571586,-3988077115150,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨0,-9312703342206,-2048555557402,0,0,0,283904804697,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨8034972203059,-4193641482951,0,46705755864,0,83807651510,0,0,0,[],[]⟩
 else ⟨0,-8526832494266,-1880940254382,0,0,0,283904804697,0,0,[],[]⟩)
 else (if j < 528 then ⟨10568385742146,-4380619766015,0,0,0,83807651510,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7751575988914,-1713324951362,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨10736001045166,-3107557178331,0,0,0,83807651510,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6989529359565,-1545709648342,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨10903616348186,-1842829033843,0,0,0,83807651510,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6302609536141,-1378094345321,0,0,0,283904804697,0,0,[],[]⟩
 else (if j < 540 then ⟨8854833442521,-575329323636,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨0,-5615689712716,-1210479042301,0,0,0,283904804697,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-44781305845,0,0,0,83807651510,0,0,0,[],[]⟩
 else ⟨10586022219099,-4950156643960,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10274782871015,-2216170860423,0,0,0,283904804697,0,0,[],[]⟩
 else (if j < 580 then ⟨11335446453190,-4034782871015,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9359409098070,-2048555557402,0,0,0,283904804697,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨12076923469328,-3177841695660,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8444035325126,-1880940254382,0,0,0,283904804697,0,0,[],[]⟩)
 else (if j < 588 then ⟨10568385742146,-2390858348583,0,0,17206407678,83807651510,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7657582452494,-1713324951362,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨10736001045166,-1725987970909,0,0,18882318883,83807651510,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6882325947142,-1545709648342,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨10903616348186,-1150658647272,0,0,160066621330,83807651510,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6134994233121,-1378094345321,0,0,0,283904804697,0,0,[],[]⟩
 else (if j < 600 then ⟨11071231651206,-632720232428,0,0,232552464704,83807651510,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-1210479042301,0,0,0,283904804697,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,203857010308,83807651510,0,0,0,[],[]⟩
 else ⟨11769854954716,-4338944188541,0,40196940368,0,40196940368,0,0,0,[],[⟨1,2,122,137545559538⟩]⟩)
 else (if j < 641 then ⟨0,-9406114853935,-2048555557402,0,0,0,283904804697,0,0,[],[]⟩
 else (if j < 644 then ⟨12897080189770,-2345958133492,0,0,0,0,0,0,0,[],[⟨1,2,122,136692786740⟩]⟩
 else ⟨0,-8490741080990,-1880940254382,0,0,0,283904804697,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨13204618808997,-1578134018400,0,0,0,0,0,0,0,[],[⟨1,2,122,160013339442⟩]⟩
 else ⟨0,-7575367308045,-1713324951362,0,0,0,283904804697,0,0,[],[]⟩)
 else (if j < 652 then ⟨11160107841820,-1854161945254,0,0,0,83807651510,0,0,0,[],[⟨1,2,122,19172841690⟩,⟨2,1,286,103023248838⟩]⟩
 else (if j < 653 then ⟨0,-6788332410721,-1545709648342,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨11201950834576,-1078129872867,0,0,0,83807651510,0,0,0,[],[⟨2,1,286,99444828796⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6013075905370,-1378094345321,0,0,0,283904804697,0,0,[],[]⟩
 else ⟨10348284693203,-455128772483,0,0,0,83807651510,0,0,0,[],[⟨2,1,286,105176766105⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-1210479042301,0,0,0,283904804697,0,0,[],[]⟩
 else (if j < 701 then ⟨0,82141242077,0,0,0,83807651510,0,0,0,[],[⟨2,1,286,51195889481⟩,⟨1,1,136,87775024332⟩]⟩
 else ⟨12982899182374,-3247848381534,0,0,0,0,0,0,0,[],[⟨1,2,156,139748949981⟩,⟨1,1,162,173489956561⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨13167362148059,-2472215927006,0,0,0,0,0,0,0,[],[⟨1,2,156,152384696980⟩,⟨1,1,162,156642293896⟩]⟩
 else ⟨13030208057120,-1854161945254,0,0,0,0,0,0,0,[],[⟨1,1,162,309026990876⟩]⟩)
 else (if j < 717 then ⟨11354055026917,-1236107963503,0,0,0,83807651510,0,0,0,[],[⟨1,1,162,225219339366⟩]⟩
 else (if j < 721 then ⟨12156389702307,-986571341475,0,0,56790524050,54481679122,0,0,0,[],[⟨1,1,162,249319301673⟩]⟩
 else ⟨0,-710167672823,0,0,340631484465,46996768210,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3534744864374,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨12452081763329,-3617676263932,0,0,0,0,0,0,0,[],[⟨1,2,186,435961339313⟩]⟩
 else ⟨12399948323655,-3426326124234,0,3062583641,0,0,0,0,0,[],[⟨1,2,186,472736422642⟩]⟩))
 else (if j < 777 then ⟨12555268709264,-2820339840169,0,3062583641,0,0,0,0,0,[],[⟨1,2,186,474785575544⟩]⟩
 else (if j < 781 then ⟨12639100484214,-2370231651596,0,12085980156,0,724772247,0,0,0,[],[⟨1,2,186,474060803298⟩]⟩
 else ⟨0,-1877811569432,0,23352877932,0,0,0,0,0,[],[⟨1,2,186,457686886472⟩]⟩))))))))

def p36_front6 : Book := ⟨36,true,false,82792517034647,-107148464654942,2355093232935,0,5715334460900,331286156588417,83807651510,0,⟨112,18,12,1,0,0,0,0⟩,p36_front6Rates⟩
def p36_front6Root : AcrossRates := ⟨0,21027618151,799049489746,1779088876993,-1843851224241,2306458823568,3,28⟩
def p36_front6Ext : FrontRates := ⟨120000000000,0,2012072169451,4024144338902⟩

theorem p36_front6_upper : weightedUpper p36_front6 = -1837565501501 := by decide +kernel

theorem p36_front6_private : PrivOK p36_front6 := by
  have a : groups.all (fun p => (p36_front6.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front6Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front6Test0 : p36_front6Keys0.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front6Test2 : p36_front6Keys2.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front6Test4 : p36_front6Keys4.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front6Test6 : p36_front6Keys6.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front6Test8 : p36_front6Keys8.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front6Test10 : p36_front6Keys10.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front6Test12 : p36_front6Keys12.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front6Test14 : p36_front6Keys14.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front6Test16 : p36_front6Keys16.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front6Test18 : p36_front6Keys18.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front6Test20 : p36_front6Keys20.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front6Test22 : p36_front6Keys22.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front6Test24 : p36_front6Keys24.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front6Test26 : p36_front6Keys26.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front6Test28 : p36_front6Keys28.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front6Test30 : p36_front6Keys30.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front6Test32 : p36_front6Keys32.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front6Test34 : p36_front6Keys34.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front6Test36 : p36_front6Keys36.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front6Test38 : p36_front6Keys38.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front6Test40 : p36_front6Keys40.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front6Test42 : p36_front6Keys42.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front6Test44 : p36_front6Keys44.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front6Test46 : p36_front6Keys46.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front6Test48 : p36_front6Keys48.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front6Test50 : p36_front6Keys50.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front6Test52 : p36_front6Keys52.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front6Test54 : p36_front6Keys54.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front6Test56 : p36_front6Keys56.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front6Test58 : p36_front6Keys58.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front6Test60 : p36_front6Keys60.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front6Test62 : p36_front6Keys62.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front6Test64 : p36_front6Keys64.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front6Test66 : p36_front6Keys66.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front6Test68 : p36_front6Keys68.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front6Test70 : p36_front6Keys70.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front6Test72 : p36_front6Keys72.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front6Test74 : p36_front6Keys74.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front6Test76 : p36_front6Keys76.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front6Test78 : p36_front6Keys78.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front6Test80 : p36_front6Keys80.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front6Test82 : p36_front6Keys82.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front6Test84 : p36_front6Keys84.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front6Test86 : p36_front6Keys86.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front6Test88 : p36_front6Keys88.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front6Test90 : p36_front6Keys90.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front6Test92 : p36_front6Keys92.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front6Test94 : p36_front6Keys94.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front6Test96 : p36_front6Keys96.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front6Test98 : p36_front6Keys98.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front6Test100 : p36_front6Keys100.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front6Test102 : p36_front6Keys102.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front6Test104 : p36_front6Keys104.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front6Test106 : p36_front6Keys106.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front6Test108 : p36_front6Keys108.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front6Test110 : p36_front6Keys110.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front6Test112 : p36_front6Keys112.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front6Test114 : p36_front6Keys114.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front6Test116 : p36_front6Keys116.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front6Test118 : p36_front6Keys118.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front6Test120 : p36_front6Keys120.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front6Test122 : p36_front6Keys122.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front6Test124 : p36_front6Keys124.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front6Test126 : p36_front6Keys126.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front6Test128 : p36_front6Keys128.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front6Test130 : p36_front6Keys130.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front6Test132 : p36_front6Keys132.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front6Test134 : p36_front6Keys134.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front6Test136 : p36_front6Keys136.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front6Test138 : p36_front6Keys138.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front6Test140 : p36_front6Keys140.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front6Test142 : p36_front6Keys142.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front6Test144 : p36_front6Keys144.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front6Test146 : p36_front6Keys146.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front6Test148 : p36_front6Keys148.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front6Test150 : p36_front6Keys150.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front6Test152 : p36_front6Keys152.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front6Test154 : p36_front6Keys154.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front6Test156 : p36_front6Keys156.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front6Test158 : p36_front6Keys158.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel
private def p36_front6Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front6Test160 : p36_front6Keys160.all (frontier36Test p36_front6 p36_front6Root p36_front6Ext) = true := by decide +kernel

theorem p36_front6_checked : Frontier36Checked p36_front6 p36_front6Root p36_front6Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front6Keys0 ++ p36_front6Keys2 ++ p36_front6Keys4 ++ p36_front6Keys6 ++ p36_front6Keys8 ++ p36_front6Keys10 ++ p36_front6Keys12 ++ p36_front6Keys14 ++ p36_front6Keys16 ++ p36_front6Keys18 ++ p36_front6Keys20 ++ p36_front6Keys22 ++ p36_front6Keys24 ++ p36_front6Keys26 ++ p36_front6Keys28 ++ p36_front6Keys30 ++ p36_front6Keys32 ++ p36_front6Keys34 ++ p36_front6Keys36 ++ p36_front6Keys38 ++ p36_front6Keys40 ++ p36_front6Keys42 ++ p36_front6Keys44 ++ p36_front6Keys46 ++ p36_front6Keys48 ++ p36_front6Keys50 ++ p36_front6Keys52 ++ p36_front6Keys54 ++ p36_front6Keys56 ++ p36_front6Keys58 ++ p36_front6Keys60 ++ p36_front6Keys62 ++ p36_front6Keys64 ++ p36_front6Keys66 ++ p36_front6Keys68 ++ p36_front6Keys70 ++ p36_front6Keys72 ++ p36_front6Keys74 ++ p36_front6Keys76 ++ p36_front6Keys78 ++ p36_front6Keys80 ++ p36_front6Keys82 ++ p36_front6Keys84 ++ p36_front6Keys86 ++ p36_front6Keys88 ++ p36_front6Keys90 ++ p36_front6Keys92 ++ p36_front6Keys94 ++ p36_front6Keys96 ++ p36_front6Keys98 ++ p36_front6Keys100 ++ p36_front6Keys102 ++ p36_front6Keys104 ++ p36_front6Keys106 ++ p36_front6Keys108 ++ p36_front6Keys110 ++ p36_front6Keys112 ++ p36_front6Keys114 ++ p36_front6Keys116 ++ p36_front6Keys118 ++ p36_front6Keys120 ++ p36_front6Keys122 ++ p36_front6Keys124 ++ p36_front6Keys126 ++ p36_front6Keys128 ++ p36_front6Keys130 ++ p36_front6Keys132 ++ p36_front6Keys134 ++ p36_front6Keys136 ++ p36_front6Keys138 ++ p36_front6Keys140 ++ p36_front6Keys142 ++ p36_front6Keys144 ++ p36_front6Keys146 ++ p36_front6Keys148 ++ p36_front6Keys150 ++ p36_front6Keys152 ++ p36_front6Keys154 ++ p36_front6Keys156 ++ p36_front6Keys158 ++ p36_front6Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front6Test0, p36_front6Test2, p36_front6Test4, p36_front6Test6, p36_front6Test8, p36_front6Test10, p36_front6Test12, p36_front6Test14, p36_front6Test16, p36_front6Test18, p36_front6Test20, p36_front6Test22, p36_front6Test24, p36_front6Test26, p36_front6Test28, p36_front6Test30, p36_front6Test32, p36_front6Test34, p36_front6Test36, p36_front6Test38, p36_front6Test40, p36_front6Test42, p36_front6Test44, p36_front6Test46, p36_front6Test48, p36_front6Test50, p36_front6Test52, p36_front6Test54, p36_front6Test56, p36_front6Test58, p36_front6Test60, p36_front6Test62, p36_front6Test64, p36_front6Test66, p36_front6Test68, p36_front6Test70, p36_front6Test72, p36_front6Test74, p36_front6Test76, p36_front6Test78, p36_front6Test80, p36_front6Test82, p36_front6Test84, p36_front6Test86, p36_front6Test88, p36_front6Test90, p36_front6Test92, p36_front6Test94, p36_front6Test96, p36_front6Test98, p36_front6Test100, p36_front6Test102, p36_front6Test104, p36_front6Test106, p36_front6Test108, p36_front6Test110, p36_front6Test112, p36_front6Test114, p36_front6Test116, p36_front6Test118, p36_front6Test120, p36_front6Test122, p36_front6Test124, p36_front6Test126, p36_front6Test128, p36_front6Test130, p36_front6Test132, p36_front6Test134, p36_front6Test136, p36_front6Test138, p36_front6Test140, p36_front6Test142, p36_front6Test144, p36_front6Test146, p36_front6Test148, p36_front6Test150, p36_front6Test152, p36_front6Test154, p36_front6Test156, p36_front6Test158, p36_front6Test160]

end Erdos151.Order67.Master
