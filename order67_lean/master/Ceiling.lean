import order67_lean.lowerprices.Application

/-! A single full price covers both H = 30 and H = 31. The second
application changes only the high population. The pair tests are
definitionally identical. The local tests check both populations
against the same (larger) vertex allowance. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ceilingRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-6794912,3796721,0,0,6151538,0,2917930,[(11,428149)],[]⟩
 else ⟨0,0,0,0,1542168,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,6151538,0,0,6151538,30343083,5272747,[],[]⟩
 else (if j < 57 then ⟨-10550378,0,-9772173,3297080,0,0,6151538,0,0,[],[]⟩
 else ⟨-191228826,0,0,878791,0,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-33386047,0,-12303077,6151538,0,0,6151538,48430803,5272747,[],[]⟩
 else ⟨0,-81822206,-14974344,3999110,0,0,6151538,0,3120319,[(10,376169)],[]⟩)
 else (if j < 62 then ⟨0,-191228826,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-114751639,-12303077,6151538,0,0,6151538,28089405,5272747,[(11,248782)],[]⟩
 else ⟨-38033168,0,-33263251,5067239,0,0,7686369,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-95614413,0,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-26469235,0,-24606154,5067239,0,0,6151538,19701250,4188448,[(10,1104415)],[]⟩)
 else (if j < 117 then ⟨-15398925,-109606933,-17973297,3683450,0,0,6151538,0,0,[(9,385018)],[]⟩
 else (if j < 118 then ⟨-1757582,-189471244,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-35143629,-206857057,-24606154,6151538,0,0,6151538,24268499,5272747,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-62896105,-17711180,3657239,0,0,6151538,0,2778447,[(9,433584)],[]⟩
 else ⟨0,-95614413,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-109477005,-24606154,5911782,0,0,6151538,17005928,5032991,[],[]⟩
 else (if j < 169 then ⟨-19506177,0,-27065933,3977159,0,0,8358369,0,0,[],[]⟩
 else ⟨-63742942,0,0,878791,0,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-36901212,0,-36909230,6151538,0,0,6151538,143263362,0,[],[]⟩
 else ⟨-14129693,-122278786,-20345327,3305099,0,0,6277579,0,0,[],[]⟩)
 else (if j < 174 then ⟨-3515165,-184198496,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-36901212,-140890272,-36909230,6151538,0,0,6151538,93905205,5272747,[],[]⟩
 else ⟨-14065543,-68316501,-20265140,3297080,0,0,6299361,0,2418289,[(8,486886)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-3515165,-93856831,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-36901212,-128800646,-36909230,6151538,0,0,6151538,54000301,5272747,[],[]⟩)
 else (if j < 181 then ⟨0,-50710599,-19548514,3209506,0,0,6151538,0,2330715,[(8,551708)],[]⟩
 else (if j < 182 then ⟨0,-63742942,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨0,-108245379,-36909230,5855799,0,0,6151538,11231882,4977008,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-30145909,0,-47278263,4537682,0,0,8734816,0,0,[],[]⟩
 else ⟨-47807206,0,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-30145909,0,-49212307,4537682,0,0,6151538,101075600,0,[(11,9364513)],[]⟩
 else (if j < 229 then ⟨-20237342,-137018798,-26441002,3299111,0,0,6592208,0,0,[],[]⟩
 else ⟨-9232101,-163532524,0,878791,0,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-43056759,-369075140,-49212307,6151538,0,0,6151538,23591094,0,[],[]⟩
 else ⟨-18466643,-80193469,-24654266,3077774,0,0,6151538,0,0,[(7,518876)],[]⟩)
 else (if j < 234 then ⟨-9232101,-86382312,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-43056759,-142148034,-49212307,6151538,0,0,6151538,156699673,5272747,[],[]⟩
 else ⟨-22765496,-57929665,-24462031,3055749,8019,0,6151538,0,1007363,[(7,641370)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-9232101,-60665575,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-43056759,-130058408,-49212307,6151538,0,0,6151538,93877276,5272747,[],[]⟩)
 else (if j < 241 then ⟨0,-49158670,-24510143,3063768,8019,0,6151538,0,2192995,[(4,91500),(7,582211)],[]⟩
 else (if j < 242 then ⟨0,-47807206,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨0,-114751639,-49212307,6151538,0,0,6151538,68102704,5272747,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-34183228,0,-54285769,4272904,0,0,9066347,0,0,[],[]⟩
 else ⟨-38245765,0,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-36427858,-129231701,-53765974,4553482,0,0,7931086,0,0,[],[]⟩
 else (if j < 288 then ⟨-15826260,-127923785,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-28081892,-92104177,-35102365,3510236,0,0,7020473,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-15826260,-71875023,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-24622191,-69635448,-31172301,3077774,0,0,6151538,0,2198983,[(6,608635)],[]⟩)
 else (if j < 294 then ⟨-15826260,-53192102,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-49212307,-143405796,-61515384,6151538,0,0,9832809,13203630,0,[],[]⟩
 else ⟨-24622191,-58382134,-31172301,3077774,0,0,6151538,0,2198983,[(6,703468)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-15826260,-43850641,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-42090073,-110785780,-61515384,5261259,0,0,6151538,0,4382468,[],[]⟩)
 else (if j < 301 then ⟨0,-51630145,-31172301,3077774,0,0,6151538,0,2198983,[(6,703468)],[]⟩
 else (if j < 302 then ⟨0,-38245765,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨0,-130343083,-61515384,6151538,0,0,6151538,5391659,5272747,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-11283841,0,-57916520,4017031,0,0,15766501,0,0,[],[]⟩
 else ⟨-20027531,0,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-16010948,-202450286,-62982297,4607919,0,0,7934628,0,0,[],[]⟩
 else (if j < 344 then ⟨13184094,-186085659,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-8768158,-73843454,-47576494,3702571,284498,0,9942765,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨13200132,-86482857,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-11912519,-74652400,-51506945,4095616,284498,0,8935966,0,0,[],[]⟩)
 else (if j < 352 then ⟨13216169,-53271232,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-5141034,-51659392,-43475378,3249180,392696,0,7321607,0,0,[(8,560652)],[]⟩
 else ⟨13232207,-36657400,0,878791,0,0,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-5942463,-46502280,-43475378,3349359,0,0,6151538,0,0,[(5,656615)],[]⟩
 else ⟨13248244,-26682686,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-39742310,-43475378,3349359,0,0,6151538,0,0,[(5,656615)],[]⟩
 else (if j < 392 then ⟨0,-20027531,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-34515448,0,-112909744,6151538,0,0,20591655,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-20179454,0,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-34515448,-238577200,-106157756,6151538,0,0,10369791,0,0,[],[]⟩
 else ⟨7040521,-183499304,0,878791,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-20724501,-132526945,-65687938,4427670,126590,0,8722859,0,0,[],[]⟩
 else (if j < 404 then ⟨7056559,-88269485,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-19039795,-87828096,-63064150,4217082,1006252,0,12459170,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨7072596,-56515520,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-9245230,-54316657,-56330346,2992761,1145174,0,8596018,0,0,[(11,1000730)],[]⟩)
 else (if j < 412 then ⟨7088633,-40630519,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-14554310,-58174848,-55778455,3656396,188282,0,6151538,0,0,[(2,2294455)],[]⟩
 else ⟨7104671,-31093104,0,878791,0,0,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-10560882,-43428022,-55778455,3157218,968434,0,8647435,0,0,[],[]⟩
 else ⟨7120708,-24729481,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-34079048,-55778455,2756781,1173493,0,7709626,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-20179454,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-20634778,-203858812,-83397450,3647011,2504527,0,19271841,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-945152,-175994203,0,1185808,0,0,0,0,0,[],[]⟩
 else ⟨-16398321,-112877416,-70300500,3117454,2504527,0,19195607,0,0,[(1,385018)],[]⟩)
 else (if j < 460 then ⟨-881003,-88397509,0,1177789,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-20627246,-94885411,-72434875,3646070,2110555,0,16431027,0,0,[],[]⟩
 else ⟨929023,-55664093,0,878791,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-20709857,-78710721,-68081531,3656396,1266928,0,12519562,0,0,[],[]⟩
 else ⟨945060,-41531852,0,878791,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-20709857,-67104803,-68081531,3656396,902897,0,10335374,0,0,[],[]⟩
 else (if j < 472 then ⟨961098,-33046092,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-13817207,-48352038,-68081531,2794815,1719659,0,10066463,0,0,[(10,1348139)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨977135,-27383573,0,878791,0,0,0,0,0,[],[]⟩
 else ⟨-17383223,-51487438,-68081531,3240567,1826672,0,12241058,0,0,[(2,3425980)],[]⟩)
 else (if j < 480 then ⟨-40488600,-17408366,0,878791,0,0,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-40067757,-68081531,2506931,2560308,0,13383052,0,0,[],[]⟩
 else ⟨0,-20293396,0,878791,0,0,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-46826544,-175020389,-137716330,6151538,0,0,6151538,0,0,[],[]⟩
 else ⟨-35488725,-141006933,0,4734311,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-33762061,-122744778,-94397088,4518478,1633060,0,35263843,0,0,[],[]⟩
 else (if j < 520 then ⟨-6924502,-55846807,0,1163783,0,0,0,0,0,[],[]⟩
 else ⟨-26865405,-95058778,-80384608,3656396,1952993,0,21736637,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-2072971,-31547543,0,357868,0,0,0,0,0,[],[]⟩
 else ⟨-24920380,-68311358,-80384608,3413268,700779,0,9176259,0,0,[(1,709030)],[]⟩)
 else (if j < 528 then ⟨-1488590,-23490418,0,211772,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-12400087,-45568517,-80384608,1848231,2666136,0,11168302,0,0,[],[]⟩
 else ⟨-641501,-17070407,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-17680294,-57003008,-80596437,2508257,3154089,0,20941546,0,0,[],[]⟩
 else ⟨-641501,-14723421,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-22427467,-59609797,-81494093,3101654,2785106,0,24587110,0,0,[(2,3801680)],[]⟩
 else (if j < 540 then ⟨-4274599,-21202400,0,735497,1676054,0,0,0,0,[],[]⟩
 else ⟨0,-53214996,-80384608,2789576,2785106,0,20592164,0,0,[(2,5119404)],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-13847428,0,0,3379985,0,0,0,0,[],[]⟩
 else ⟨-45522020,-152640173,0,5219029,1566754,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-25974137,-100835614,-95302739,2775544,3375994,0,6151538,0,0,[],[]⟩
 else (if j < 580 then ⟨-13741379,-53230991,0,1246449,1823279,0,0,0,0,[],[]⟩
 else ⟨-25974137,-89610136,-92687685,2775544,3375994,0,35801250,0,0,[(8,1243638)],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-12903853,-48605649,0,1141759,2662751,0,0,0,0,[],[]⟩
 else ⟨-16620571,-55922225,-92687685,1606348,3375994,0,18263314,0,0,[],[]⟩)
 else (if j < 588 then ⟨-12839703,-41411827,0,1133740,2041663,0,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-21725903,-67801717,-92687685,2067505,4084033,0,33677133,0,0,[],[]⟩
 else ⟨-9139087,-29649477,0,519643,2100630,0,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-12968700,-45483410,-92687685,890674,4412755,0,19969333,0,0,[],[]⟩
 else ⟨-7060513,-22073540,0,0,2398956,0,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-14095283,-48578852,-92687685,891258,4973713,0,26709583,0,0,[],[]⟩
 else (if j < 600 then ⟨-42506020,-23786487,0,141670,3373843,0,0,0,0,[],[]⟩
 else ⟨0,-45074913,-92687685,341893,5809646,0,28500296,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-20546146,0,0,2298057,0,0,0,0,[],[]⟩
 else ⟨-15182799,-60528265,0,1136175,0,0,0,0,0,[],[⟨2,1,286,1460028⟩]⟩)
 else (if j < 641 then ⟨-32129685,-95076825,-104990762,2775544,3375994,0,6151538,0,0,[],[]⟩
 else (if j < 644 then ⟨-21077719,-71136741,0,1798450,0,0,0,0,0,[],[⟨2,1,286,1758387⟩]⟩
 else ⟨-32129685,-88013516,-104990762,2775544,3375994,0,6151538,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨-24006262,-72839161,0,2140941,0,0,0,0,0,[],[⟨2,1,286,1852694⟩]⟩
 else ⟨-20704566,-52725098,-104990762,1347404,3375994,0,6151538,0,0,[],[]⟩)
 else (if j < 652 then ⟨-22419804,-41863767,0,1072225,0,0,0,0,0,[],[⟨2,1,286,1284343⟩]⟩
 else (if j < 653 then ⟨-13773632,-44934176,-104990762,14006,5244120,0,6151538,0,0,[],[]⟩
 else ⟨-19231362,-32205683,0,242277,0,0,0,0,0,[],[⟨2,1,286,1598258⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-13697972,-42580288,-104990762,54611,5043868,0,6151538,0,0,[],[]⟩
 else ⟨-39313640,-27248968,0,0,1181926,0,0,0,0,[],[⟨2,1,286,1027375⟩]⟩)
 else (if j < 661 then ⟨0,-38613535,-104990762,42326,4747790,0,6151538,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-23735644,0,0,0,0,0,0,0,[],[⟨2,1,286,1169740⟩]⟩
 else ⟨-16450568,-50538310,0,305473,695093,0,0,0,0,[],[⟨1,1,162,3287709⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-24946446,-66542437,0,474549,5768619,0,0,0,0,[],[]⟩
 else ⟨-20582206,-55998468,0,0,5626657,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-20582206,-53122315,0,0,5442333,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-28471017,-64690565,0,0,7063559,0,0,0,0,[],[]⟩
 else ⟨0,-66979666,0,39825,7371039,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-41125355,-99429377,0,1798450,0,0,0,0,0,[],[⟨1,2,186,5626657⟩]⟩
 else (if j < 769 then ⟨-48921639,-110958889,0,2848739,0,0,0,0,0,[],[⟨1,2,186,5323645⟩]⟩
 else ⟨-53413015,-113785728,0,3519246,0,0,0,0,0,[],[⟨1,2,186,4887303⟩]⟩))
 else (if j < 777 then ⟨-33441426,-74830791,0,628881,0,0,0,0,0,[],[⟨1,2,186,6044813⟩]⟩
 else (if j < 781 then ⟨-41440541,-68639208,0,96434,0,0,0,0,0,[],[⟨1,2,186,6510954⟩]⟩
 else ⟨0,-73314163,0,0,0,0,0,0,0,[],[⟨1,2,186,7192688⟩]⟩))))))))

def ceiling31 : Book := ⟨31,false,false,-104346946,-191228826,0,0,0,0,0,878791,⟨110,14,16,1,0,1,0,0⟩,ceilingRates⟩
def ceiling30 : Book := { ceiling31 with H := 30 }

theorem ceilingPriv : PrivOK ceiling31 := by
  have a : groups.all (fun p => (ceiling31.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

theorem ceilingUpper31 : ceiling31.upper = -180975999 := by decide +kernel
theorem ceilingUpper30 : ceiling30.upper = -94094119 := by decide +kernel

def ceilingKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
theorem ceilingTest0 : ceilingKeys0.all (test ceiling31) = true := by decide +kernel
def ceilingKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
theorem ceilingTest2 : ceilingKeys2.all (test ceiling31) = true := by decide +kernel
def ceilingKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
theorem ceilingTest4 : ceilingKeys4.all (test ceiling31) = true := by decide +kernel
def ceilingKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
theorem ceilingTest6 : ceilingKeys6.all (test ceiling31) = true := by decide +kernel
def ceilingKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
theorem ceilingTest8 : ceilingKeys8.all (test ceiling31) = true := by decide +kernel
def ceilingKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
theorem ceilingTest10 : ceilingKeys10.all (test ceiling31) = true := by decide +kernel
def ceilingKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
theorem ceilingTest12 : ceilingKeys12.all (test ceiling31) = true := by decide +kernel
def ceilingKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
theorem ceilingTest14 : ceilingKeys14.all (test ceiling31) = true := by decide +kernel
def ceilingKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
theorem ceilingTest16 : ceilingKeys16.all (test ceiling31) = true := by decide +kernel
def ceilingKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
theorem ceilingTest18 : ceilingKeys18.all (test ceiling31) = true := by decide +kernel
def ceilingKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
theorem ceilingTest20 : ceilingKeys20.all (test ceiling31) = true := by decide +kernel
def ceilingKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
theorem ceilingTest22 : ceilingKeys22.all (test ceiling31) = true := by decide +kernel
def ceilingKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
theorem ceilingTest24 : ceilingKeys24.all (test ceiling31) = true := by decide +kernel
def ceilingKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
theorem ceilingTest26 : ceilingKeys26.all (test ceiling31) = true := by decide +kernel
def ceilingKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
theorem ceilingTest28 : ceilingKeys28.all (test ceiling31) = true := by decide +kernel
def ceilingKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
theorem ceilingTest30 : ceilingKeys30.all (test ceiling31) = true := by decide +kernel
def ceilingKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
theorem ceilingTest32 : ceilingKeys32.all (test ceiling31) = true := by decide +kernel
def ceilingKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
theorem ceilingTest34 : ceilingKeys34.all (test ceiling31) = true := by decide +kernel
def ceilingKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
theorem ceilingTest36 : ceilingKeys36.all (test ceiling31) = true := by decide +kernel
def ceilingKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
theorem ceilingTest38 : ceilingKeys38.all (test ceiling31) = true := by decide +kernel
def ceilingKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
theorem ceilingTest40 : ceilingKeys40.all (test ceiling31) = true := by decide +kernel
def ceilingKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
theorem ceilingTest42 : ceilingKeys42.all (test ceiling31) = true := by decide +kernel
def ceilingKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
theorem ceilingTest44 : ceilingKeys44.all (test ceiling31) = true := by decide +kernel
def ceilingKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
theorem ceilingTest46 : ceilingKeys46.all (test ceiling31) = true := by decide +kernel
def ceilingKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
theorem ceilingTest48 : ceilingKeys48.all (test ceiling31) = true := by decide +kernel
def ceilingKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
theorem ceilingTest50 : ceilingKeys50.all (test ceiling31) = true := by decide +kernel
def ceilingKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
theorem ceilingTest52 : ceilingKeys52.all (test ceiling31) = true := by decide +kernel
def ceilingKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
theorem ceilingTest54 : ceilingKeys54.all (test ceiling31) = true := by decide +kernel
def ceilingKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
theorem ceilingTest56 : ceilingKeys56.all (test ceiling31) = true := by decide +kernel
def ceilingKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
theorem ceilingTest58 : ceilingKeys58.all (test ceiling31) = true := by decide +kernel
def ceilingKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
theorem ceilingTest60 : ceilingKeys60.all (test ceiling31) = true := by decide +kernel
def ceilingKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
theorem ceilingTest62 : ceilingKeys62.all (test ceiling31) = true := by decide +kernel
def ceilingKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
theorem ceilingTest64 : ceilingKeys64.all (test ceiling31) = true := by decide +kernel
def ceilingKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
theorem ceilingTest66 : ceilingKeys66.all (test ceiling31) = true := by decide +kernel
def ceilingKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
theorem ceilingTest68 : ceilingKeys68.all (test ceiling31) = true := by decide +kernel
def ceilingKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
theorem ceilingTest70 : ceilingKeys70.all (test ceiling31) = true := by decide +kernel
def ceilingKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
theorem ceilingTest72 : ceilingKeys72.all (test ceiling31) = true := by decide +kernel
def ceilingKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
theorem ceilingTest74 : ceilingKeys74.all (test ceiling31) = true := by decide +kernel
def ceilingKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
theorem ceilingTest76 : ceilingKeys76.all (test ceiling31) = true := by decide +kernel
def ceilingKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
theorem ceilingTest78 : ceilingKeys78.all (test ceiling31) = true := by decide +kernel
def ceilingKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
theorem ceilingTest80 : ceilingKeys80.all (test ceiling31) = true := by decide +kernel
def ceilingKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
theorem ceilingTest82 : ceilingKeys82.all (test ceiling31) = true := by decide +kernel
def ceilingKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
theorem ceilingTest84 : ceilingKeys84.all (test ceiling31) = true := by decide +kernel
def ceilingKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
theorem ceilingTest86 : ceilingKeys86.all (test ceiling31) = true := by decide +kernel
def ceilingKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
theorem ceilingTest88 : ceilingKeys88.all (test ceiling31) = true := by decide +kernel
def ceilingKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
theorem ceilingTest90 : ceilingKeys90.all (test ceiling31) = true := by decide +kernel
def ceilingKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
theorem ceilingTest92 : ceilingKeys92.all (test ceiling31) = true := by decide +kernel
def ceilingKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
theorem ceilingTest94 : ceilingKeys94.all (test ceiling31) = true := by decide +kernel
def ceilingKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
theorem ceilingTest96 : ceilingKeys96.all (test ceiling31) = true := by decide +kernel
def ceilingKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
theorem ceilingTest98 : ceilingKeys98.all (test ceiling31) = true := by decide +kernel
def ceilingKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
theorem ceilingTest100 : ceilingKeys100.all (test ceiling31) = true := by decide +kernel
def ceilingKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
theorem ceilingTest102 : ceilingKeys102.all (test ceiling31) = true := by decide +kernel
def ceilingKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
theorem ceilingTest104 : ceilingKeys104.all (test ceiling31) = true := by decide +kernel
def ceilingKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
theorem ceilingTest106 : ceilingKeys106.all (test ceiling31) = true := by decide +kernel
def ceilingKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
theorem ceilingTest108 : ceilingKeys108.all (test ceiling31) = true := by decide +kernel
def ceilingKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
theorem ceilingTest110 : ceilingKeys110.all (test ceiling31) = true := by decide +kernel
def ceilingKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
theorem ceilingTest112 : ceilingKeys112.all (test ceiling31) = true := by decide +kernel
def ceilingKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
theorem ceilingTest114 : ceilingKeys114.all (test ceiling31) = true := by decide +kernel
def ceilingKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
theorem ceilingTest116 : ceilingKeys116.all (test ceiling31) = true := by decide +kernel
def ceilingKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
theorem ceilingTest118 : ceilingKeys118.all (test ceiling31) = true := by decide +kernel
def ceilingKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
theorem ceilingTest120 : ceilingKeys120.all (test ceiling31) = true := by decide +kernel
def ceilingKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
theorem ceilingTest122 : ceilingKeys122.all (test ceiling31) = true := by decide +kernel
def ceilingKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
theorem ceilingTest124 : ceilingKeys124.all (test ceiling31) = true := by decide +kernel
def ceilingKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
theorem ceilingTest126 : ceilingKeys126.all (test ceiling31) = true := by decide +kernel
def ceilingKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
theorem ceilingTest128 : ceilingKeys128.all (test ceiling31) = true := by decide +kernel
def ceilingKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
theorem ceilingTest130 : ceilingKeys130.all (test ceiling31) = true := by decide +kernel
def ceilingKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
theorem ceilingTest132 : ceilingKeys132.all (test ceiling31) = true := by decide +kernel
def ceilingKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
theorem ceilingTest134 : ceilingKeys134.all (test ceiling31) = true := by decide +kernel
def ceilingKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
theorem ceilingTest136 : ceilingKeys136.all (test ceiling31) = true := by decide +kernel
def ceilingKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
theorem ceilingTest138 : ceilingKeys138.all (test ceiling31) = true := by decide +kernel
def ceilingKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
theorem ceilingTest140 : ceilingKeys140.all (test ceiling31) = true := by decide +kernel
def ceilingKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
theorem ceilingTest142 : ceilingKeys142.all (test ceiling31) = true := by decide +kernel
def ceilingKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
theorem ceilingTest144 : ceilingKeys144.all (test ceiling31) = true := by decide +kernel
def ceilingKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
theorem ceilingTest146 : ceilingKeys146.all (test ceiling31) = true := by decide +kernel
def ceilingKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
theorem ceilingTest148 : ceilingKeys148.all (test ceiling31) = true := by decide +kernel
def ceilingKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
theorem ceilingTest150 : ceilingKeys150.all (test ceiling31) = true := by decide +kernel
def ceilingKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
theorem ceilingTest152 : ceilingKeys152.all (test ceiling31) = true := by decide +kernel
def ceilingKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
theorem ceilingTest154 : ceilingKeys154.all (test ceiling31) = true := by decide +kernel
def ceilingKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
theorem ceilingTest156 : ceilingKeys156.all (test ceiling31) = true := by decide +kernel
def ceilingKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
theorem ceilingTest158 : ceilingKeys158.all (test ceiling31) = true := by decide +kernel
def ceilingKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
theorem ceilingTest160 : ceilingKeys160.all (test ceiling31) = true := by decide +kernel

theorem ceilingChecked31 : Checked ceiling31 := by
  apply checked
  rw [show groups = ceilingKeys0 ++ ceilingKeys2 ++ ceilingKeys4 ++ ceilingKeys6 ++ ceilingKeys8 ++ ceilingKeys10 ++ ceilingKeys12 ++ ceilingKeys14 ++ ceilingKeys16 ++ ceilingKeys18 ++ ceilingKeys20 ++ ceilingKeys22 ++ ceilingKeys24 ++ ceilingKeys26 ++ ceilingKeys28 ++ ceilingKeys30 ++ ceilingKeys32 ++ ceilingKeys34 ++ ceilingKeys36 ++ ceilingKeys38 ++ ceilingKeys40 ++ ceilingKeys42 ++ ceilingKeys44 ++ ceilingKeys46 ++ ceilingKeys48 ++ ceilingKeys50 ++ ceilingKeys52 ++ ceilingKeys54 ++ ceilingKeys56 ++ ceilingKeys58 ++ ceilingKeys60 ++ ceilingKeys62 ++ ceilingKeys64 ++ ceilingKeys66 ++ ceilingKeys68 ++ ceilingKeys70 ++ ceilingKeys72 ++ ceilingKeys74 ++ ceilingKeys76 ++ ceilingKeys78 ++ ceilingKeys80 ++ ceilingKeys82 ++ ceilingKeys84 ++ ceilingKeys86 ++ ceilingKeys88 ++ ceilingKeys90 ++ ceilingKeys92 ++ ceilingKeys94 ++ ceilingKeys96 ++ ceilingKeys98 ++ ceilingKeys100 ++ ceilingKeys102 ++ ceilingKeys104 ++ ceilingKeys106 ++ ceilingKeys108 ++ ceilingKeys110 ++ ceilingKeys112 ++ ceilingKeys114 ++ ceilingKeys116 ++ ceilingKeys118 ++ ceilingKeys120 ++ ceilingKeys122 ++ ceilingKeys124 ++ ceilingKeys126 ++ ceilingKeys128 ++ ceilingKeys130 ++ ceilingKeys132 ++ ceilingKeys134 ++ ceilingKeys136 ++ ceilingKeys138 ++ ceilingKeys140 ++ ceilingKeys142 ++ ceilingKeys144 ++ ceilingKeys146 ++ ceilingKeys148 ++ ceilingKeys150 ++ ceilingKeys152 ++ ceilingKeys154 ++ ceilingKeys156 ++ ceilingKeys158 ++ ceilingKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, ceilingTest0, ceilingTest2, ceilingTest4, ceilingTest6, ceilingTest8, ceilingTest10, ceilingTest12, ceilingTest14, ceilingTest16, ceilingTest18, ceilingTest20, ceilingTest22, ceilingTest24, ceilingTest26, ceilingTest28, ceilingTest30, ceilingTest32, ceilingTest34, ceilingTest36, ceilingTest38, ceilingTest40, ceilingTest42, ceilingTest44, ceilingTest46, ceilingTest48, ceilingTest50, ceilingTest52, ceilingTest54, ceilingTest56, ceilingTest58, ceilingTest60, ceilingTest62, ceilingTest64, ceilingTest66, ceilingTest68, ceilingTest70, ceilingTest72, ceilingTest74, ceilingTest76, ceilingTest78, ceilingTest80, ceilingTest82, ceilingTest84, ceilingTest86, ceilingTest88, ceilingTest90, ceilingTest92, ceilingTest94, ceilingTest96, ceilingTest98, ceilingTest100, ceilingTest102, ceilingTest104, ceilingTest106, ceilingTest108, ceilingTest110, ceilingTest112, ceilingTest114, ceilingTest116, ceilingTest118, ceilingTest120, ceilingTest122, ceilingTest124, ceilingTest126, ceilingTest128, ceilingTest130, ceilingTest132, ceilingTest134, ceilingTest136, ceilingTest138, ceilingTest140, ceilingTest142, ceilingTest144, ceilingTest146, ceilingTest148, ceilingTest150, ceilingTest152, ceilingTest154, ceilingTest156, ceilingTest158, ceilingTest160]

theorem ceilingChecked30 : Checked ceiling30 := by
  have a : groups.all (localTest ceiling30) = true := by decide +kernel
  exact ⟨List.all_eq_true.mp a,ceilingChecked31.pair⟩

theorem full3031 {G : Host} {r : V → Nat} (k : K4Free G) (c : Cap G)
    (lo : 30 ≤ highCount G) (hi : highCount G ≤ 31) (L : Links G r) (h : Inputs L) :
    scale * (full G - 103) ≤ -1 := by
  by_cases eq : highCount G = 31
  · have u := full_bound k c eq L h ceilingChecked31 ceilingPriv ⟨rfl,rfl,rfl,rfl,rfl⟩
    rw [ceilingUpper31] at u
    omega
  have e : highCount G = 30 := by omega
  have u := full_bound k c e L h ceilingChecked30 ceilingPriv ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [ceilingUpper30] at u
  omega

end Erdos151.Order67.Master
