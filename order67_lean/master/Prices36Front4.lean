import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front4Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,80193419528,0,238561198824,0,0,[],[]⟩
 else ⟨0,0,0,0,80193419528,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,80193419528,0,84570934008,413788940036,0,[(10,153990264816)],[]⟩
 else (if j < 57 then ⟨0,0,-160386839057,0,80193419528,0,238561198824,0,0,[],[]⟩
 else ⟨0,0,0,0,80193419528,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-160386839057,0,80193419528,0,142780878579,52644732669,0,[(9,95780320245)],[]⟩
 else ⟨0,-13322438518926,0,0,80193419528,0,238561198824,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-13079223741066,0,0,80193419528,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-13322438518926,0,0,80193419528,0,80193419528,299196305535,0,[(9,158367779296)],[]⟩
 else ⟨-160386839057,0,-320773678113,0,80193419528,0,238561198824,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-160386839057,0,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨-160386839057,0,-320773678113,0,80193419528,0,204756083931,0,0,[(8,61580323868)],[]⟩)
 else (if j < 117 then ⟨0,-14171573451433,-160386839057,0,80193419528,0,238561198824,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-14171573451433,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,132680557060,37666984574,0,[(8,105880641764)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-13180001570979,0,0,80193419528,0,238561198824,0,0,[],[]⟩
 else ⟨0,-13079223741066,0,0,80193419528,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-13180001570979,0,0,80193419528,0,80193419528,146277059743,0,[(8,158367779296)],[]⟩
 else (if j < 169 then ⟨-320773678113,0,-481160517170,0,80193419528,0,232030155343,0,0,[(6,6531043481)],[]⟩
 else ⟨-320773678113,0,0,0,80193419528,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-320773678113,0,-481160517170,0,80193419528,0,282624677696,0,0,[(8,21988379044)],[]⟩
 else ⟨-160386839057,-15263923161801,-320773678113,0,80193419528,0,238561198824,0,0,[],[]⟩)
 else (if j < 174 then ⟨-160386839057,-15263923161801,0,0,80193419528,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-160386839057,-15263923161801,-320773678113,0,80193419528,0,184082162596,0,0,[(7,70377512992)],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,238561198824,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-14171573451433,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,114441457412,64908573853,0,[(7,124119741412)],[]⟩)
 else (if j < 181 then ⟨0,-13079223741066,0,0,80193419528,0,447014606498,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-13079223741066,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-13079223741066,0,0,80193419528,0,80193419528,0,0,[(7,158367779296)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-481160517170,0,-919096653932,0,80193419528,0,238561198824,0,0,[],[]⟩
 else ⟨-481160517170,0,0,0,80193419528,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-481160517170,0,-641547356226,0,80193419528,0,423231422419,140828526239,0,[],[]⟩
 else (if j < 229 then ⟨-320773678113,-15937633326536,-481160517170,0,80193419528,0,225499111862,0,0,[(3,13062086962)],[]⟩
 else ⟨-320773678113,-15937633326536,0,0,80193419528,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-320773678113,-15937633326536,-481160517170,0,80193419528,0,285844020023,0,0,[(9,19545225817)],[]⟩
 else ⟨-160386839057,-15263923161801,-320773678113,0,80193419528,0,238561198824,0,0,[],[]⟩)
 else (if j < 234 then ⟨-160386839057,-15263923161801,0,0,80193419528,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-160386839057,-15263923161801,-320773678113,0,80193419528,0,168588847743,0,0,[(6,2612400125),(7,67359950956)],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,238561198824,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-14171573451433,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,102676808216,23467447171,0,[(6,135884390608)],[]⟩)
 else (if j < 241 then ⟨0,-13079223741066,0,0,80193419528,0,315950572324,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-13079223741066,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-13079223741066,0,0,80193419528,0,80193419528,0,0,[(6,169761176918)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-641547356226,0,-1396219051580,0,80193419528,0,238561198824,0,0,[],[]⟩
 else ⟨-641547356226,0,0,0,80193419528,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-481160517170,-16826413080234,-919096653932,0,80193419528,0,238561198824,0,0,[],[]⟩
 else (if j < 288 then ⟨-481160517170,-16826413080234,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨-320773678113,-15941466537300,-481160517170,0,80193419528,0,221692335133,0,0,[(2,16868863691)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-320773678113,-15941466537300,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨-160386839057,-15263923161801,-320773678113,0,80193419528,0,153965557219,0,0,[(4,84595641605)],[]⟩)
 else (if j < 294 then ⟨-160386839057,-15263923161801,0,0,80193419528,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-160386839057,-15263923161801,-320773678113,0,80193419528,0,133465276426,575855886092,0,[(10,105095922398)],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,162133316853,0,0,[(5,113022146290)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-14171573451433,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-14171573451433,-160386839057,0,80193419528,0,80193419528,881846290043,0,[(10,158367779296)],[]⟩)
 else (if j < 301 then ⟨0,-13079223741066,0,0,80193419528,0,80193419528,0,0,[(5,158367779296)],[]⟩
 else (if j < 302 then ⟨0,-13079223741066,0,0,80193419528,0,0,0,0,[],[]⟩
 else ⟨0,-13079223741066,0,0,80193419528,0,85169242087,605359899424,0,[(10,153391956737)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨6204407278705,0,-4990603513441,219110283385,2467870304,0,238561198824,0,0,[],[]⟩
 else ⟨2246888664504,0,0,8974945555,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5288702483324,-13783222163292,-3734001545246,193234898633,26580496781,80193419528,557045713727,0,0,[],[]⟩
 else (if j < 344 then ⟨534693637582,-3357434662744,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else ⟨5738910815953,-11990086255388,-2682684693957,157007211936,81553986888,80193419528,238561198824,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-378478627897,-2658004236139,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else ⟨6795325776250,-8886142257104,-1402262703350,45003696781,193557502043,80193419528,364031211663,0,0,[],[]⟩)
 else (if j < 352 then ⟨11035363654101,-15230817003418,0,29804504572,0,80193419528,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6955712615307,-8188852394998,-1241875864293,45003696781,193557502043,80193419528,245337856821,0,0,[(4,255651295258)],[]⟩
 else ⟨11195750493158,-9544658678095,0,29804504572,0,80193419528,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨7283316949050,-7074984250779,-956075904221,24101509945,214459688879,80193419528,197208851068,0,0,[(4,317300595933)],[]⟩
 else ⟨11397796450248,-6002154358425,0,8974945555,0,80193419528,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5948684070204,-674067792053,2724266752,198345325252,80193419528,80193419528,0,0,[(4,403589186129)],[]⟩
 else (if j < 392 then ⟨0,-3635624836665,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else ⟨6024277477212,0,-5512147576570,221578153689,0,0,1188308101834,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨4512645160660,0,0,8974945555,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6261443929439,-15217648585453,-4831830475568,211980702043,26580496781,0,660311659364,0,0,[],[]⟩
 else ⟨3561583628436,-4105510429741,0,8974945555,0,80193419528,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨6000838055020,-11707671161340,-2315178935360,104217952171,115597443243,80193419528,558296922835,0,0,[],[]⟩
 else (if j < 404 then ⟨3505699963505,-5288986924823,0,96772775649,0,80193419528,0,0,0,[],[]⟩
 else ⟨6634938937194,-9362857604801,-1562649542406,45003696781,193557502043,80193419528,459152518434,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨2996522757808,-2658004236139,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else ⟨6795325776250,-8765770884563,-1402262703350,45003696781,193557502043,80193419528,251291168914,0,0,[(3,235289874146)],[]⟩)
 else (if j < 412 then ⟨11035363654101,-9148702656805,0,29804504572,0,80193419528,0,0,0,[],[]⟩
 else (if j < 413 then ⟨7267379311347,-7310237573920,-1008125842263,6045359776,232515839048,80193419528,194347365693,0,0,[(3,342023577433)],[]⟩
 else ⟨11237409611191,-5889003915893,0,8974945555,0,80193419528,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨7454334894597,-6621422916849,-834454631110,2724266752,235836932072,80193419528,92482942752,0,0,[(3,370054383942)],[]⟩
 else ⟨11397796450248,-3674795080907,0,8974945555,0,80193419528,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5943536786613,-668619258549,0,238561198824,80193419528,88763775161,0,0,[(3,337944791113)],[]⟩
 else (if j < 452 then ⟨0,-2047392530473,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else ⟨6101057090383,-16202175725773,-5308952873217,211980702043,26580496781,0,1013153112195,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨7176876784194,-4874638876741,0,0,26580496781,0,0,0,0,[],[]⟩
 else ⟨7822750265022,-10828991758136,-2043028871355,16817410095,221743788729,0,756439557914,0,0,[],[]⟩)
 else (if j < 460 then ⟨12205489981343,-18553802643839,0,8974945555,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨8095882250823,-9411164773117,-1476001987336,2724266752,221743788729,0,361776218417,0,0,[(2,50975493464)],[]⟩
 else ⟨12365876820400,-10829744110845,0,8974945555,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨6946605633234,-8743357423485,-1328899520376,6045359776,232515839048,80193419528,213511974979,0,0,[(2,289897942300)],[]⟩
 else ⟨12382664530577,-6986245825925,0,8974945555,0,8974945555,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨7155355350501,-7761685124131,-1149779775719,0,238561198824,80193419528,138594275700,0,0,[(2,388228376568)],[]⟩
 else (if j < 472 then ⟨11035363654101,-5538543747388,0,29804504572,0,80193419528,0,0,0,[],[]⟩
 else ⟨7293948055540,-7144195336214,-994841470166,2724266752,235836932072,80193419528,80193419528,0,0,[(2,415459600027)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨11237409611191,-3500503045464,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else ⟨7462026962413,-6502519548243,-832531614156,1762758275,236798440549,80193419528,97676479414,0,0,[(2,363769694234)],[]⟩)
 else (if j < 480 then ⟨11397796450248,-2012395596966,0,8974945555,0,80193419528,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5839370230806,-668619258549,0,236093328520,79937023081,198058786423,0,0,[(2,297165591608)],[]⟩
 else ⟨0,-856218300829,0,8974945555,0,80193419528,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-11175494589875,-2652005328410,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨-629992110077,-43176179040288,0,1593361852101,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10251823162689,-2255314677905,0,0,0,238561198824,0,0,[],[]⟩
 else (if j < 520 then ⟨7943106404551,-17014372586385,0,541772892654,0,0,0,0,0,[],[]⟩
 else ⟨0,-9328151735504,-1858624027401,0,0,0,238561198824,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨12437676384840,-6019620937026,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8404480308318,-1461933376897,0,0,0,238561198824,0,0,[],[]⟩)
 else (if j < 528 then ⟨11590284924764,-4191685433839,0,0,0,50388914957,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7624954203854,-1149779775719,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨11292421465454,-3045700161185,0,0,0,71218473973,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6927664341749,-989392936662,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨11237409611191,-1884753123737,0,0,0,80193419528,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6230374479644,-829006097606,0,0,0,238561198824,0,0,[],[]⟩
 else (if j < 540 then ⟨9423520917592,-597843404935,0,0,0,80193419528,0,0,0,[],[]⟩
 else ⟨0,-5533084617538,-668619258549,0,0,0,238561198824,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,80193419528,0,0,0,[],[]⟩
 else ⟨-3989905693534,-53316775503791,0,2013351050033,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10312678875823,-2260763211410,0,0,0,238561198824,0,0,[],[]⟩
 else (if j < 580 then ⟨10940353240026,-8083487793096,0,167117038220,0,0,0,0,0,[],[]⟩
 else ⟨0,-9389007448638,-1864072560906,0,0,0,238561198824,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨12305935442081,-3280748391397,0,5489205948,0,5489205948,0,0,0,[],[]⟩
 else ⟨0,-8465336021452,-1467381910402,0,0,0,238561198824,0,0,[],[]⟩)
 else (if j < 588 then ⟨11132034626398,-2460555433929,0,0,135489281756,71218473973,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7597235428165,-1149779775719,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨11077022772135,-1863468713690,0,0,135556850544,80193419528,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6897805001560,-989392936662,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨11237409611191,-1218747414600,0,0,175769215665,80193419528,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6198374574955,-829006097606,0,0,0,238561198824,0,0,[],[]⟩
 else (if j < 600 then ⟨11397796450248,-622445618430,0,0,231029389687,80193419528,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-668619258549,0,0,0,238561198824,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-23060604730,0,0,230258585304,80193419528,0,0,0,[],[]⟩
 else ⟨12573327302072,-7077439946967,0,141885455229,0,0,0,0,0,[],[⟨1,2,122,238520233020⟩]⟩)
 else (if j < 641 then ⟨0,-9449863161772,-1869521094410,0,0,0,238561198824,0,0,[],[]⟩
 else (if j < 644 then ⟨13485068483842,-2575472723687,0,0,0,0,0,0,0,[],[⟨1,2,122,174565349834⟩]⟩
 else ⟨0,-8526191734586,-1472830443906,0,0,0,238561198824,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨13532290778475,-1555927670432,0,0,0,0,0,0,0,[],[⟨1,2,122,155704592430⟩]⟩
 else ⟨0,-7602520307400,-1149779775719,0,0,0,238561198824,0,0,[],[]⟩)
 else (if j < 652 then ⟨12119693208356,-1633885634868,0,0,0,48708291317,0,0,0,[],[⟨2,1,286,111802990581⟩]⟩
 else (if j < 653 then ⟨0,-6872434861279,-989392936662,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨12106498312333,-966970892200,0,0,0,55762721419,0,0,0,[],[⟨2,1,286,104554483873⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6173004434674,-829006097606,0,0,0,238561198824,0,0,[],[]⟩
 else ⟨12347271790713,-350558281582,0,0,0,53131281635,0,0,0,[],[⟨2,1,286,112052805237⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-668619258549,0,0,0,238561198824,0,0,[],[]⟩
 else (if j < 701 then ⟨0,72208552975,0,0,0,60185686270,0,0,0,[],[⟨3,1,432,37951390115⟩,⟨2,1,286,62251751752⟩]⟩
 else ⟨13494793042057,-3012039633269,0,0,0,0,0,0,0,[],[⟨1,2,156,281895690879⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨13538244159059,-2489036971144,0,0,0,0,0,0,0,[],[⟨1,2,156,158960846188⟩,⟨1,1,162,152168775205⟩]⟩
 else ⟨13380429742272,-1866218601425,0,0,0,0,0,0,0,[],[⟨1,1,162,310989839660⟩]⟩)
 else (if j < 717 then ⟨13408788010011,-1244518485572,0,0,0,6014006127,0,0,0,[],[⟨1,1,162,305115615266⟩]⟩
 else (if j < 721 then ⟨12939713448994,-622445618430,0,0,304247294612,6975514604,0,0,0,[],[]⟩
 else ⟨0,-337166272492,0,0,337030143162,12685070140,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3560933285198,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨12790133548274,-3710023926838,0,1916605382,0,0,0,0,0,[],[⟨1,2,186,442473271467⟩]⟩
 else ⟨12824030860640,-3281345188858,0,0,0,0,0,0,0,[],[⟨1,2,186,460201067685⟩]⟩))
 else (if j < 777 then ⟨12964103363796,-2759763158937,0,1401369330,0,0,0,0,0,[],[⟨1,2,186,461338990342⟩]⟩
 else (if j < 781 then ⟨12158302061431,-3347716399726,0,43718104958,0,0,0,0,0,[],[⟨1,2,186,539795772393⟩]⟩
 else ⟨0,-2017051105498,0,30427856567,0,0,0,0,0,[],[⟨1,2,186,461835713593⟩]⟩))))))))

def p36_front4 : Book := ⟨36,true,false,82747384021503,-119467302958538,14727074671760,136720771467,7922151748116,716733797295832,80193419528,8974945555,⟨87,21,6,0,0,0,0,2⟩,p36_front4Rates⟩
def p36_front4Root : AcrossRates := ⟨0,0,0,2945182830918,0,0,3,30⟩
def p36_front4Ext : FrontRates := ⟨120000000000,0,0,0⟩

theorem p36_front4_upper : weightedUpper p36_front4 = -3776430337686 := by decide +kernel

theorem p36_front4_private : PrivOK p36_front4 := by
  have a : groups.all (fun p => (p36_front4.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front4Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front4Test0 : p36_front4Keys0.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front4Test2 : p36_front4Keys2.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front4Test4 : p36_front4Keys4.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front4Test6 : p36_front4Keys6.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front4Test8 : p36_front4Keys8.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front4Test10 : p36_front4Keys10.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front4Test12 : p36_front4Keys12.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front4Test14 : p36_front4Keys14.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front4Test16 : p36_front4Keys16.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front4Test18 : p36_front4Keys18.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front4Test20 : p36_front4Keys20.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front4Test22 : p36_front4Keys22.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front4Test24 : p36_front4Keys24.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front4Test26 : p36_front4Keys26.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front4Test28 : p36_front4Keys28.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front4Test30 : p36_front4Keys30.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front4Test32 : p36_front4Keys32.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front4Test34 : p36_front4Keys34.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front4Test36 : p36_front4Keys36.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front4Test38 : p36_front4Keys38.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front4Test40 : p36_front4Keys40.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front4Test42 : p36_front4Keys42.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front4Test44 : p36_front4Keys44.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front4Test46 : p36_front4Keys46.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front4Test48 : p36_front4Keys48.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front4Test50 : p36_front4Keys50.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front4Test52 : p36_front4Keys52.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front4Test54 : p36_front4Keys54.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front4Test56 : p36_front4Keys56.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front4Test58 : p36_front4Keys58.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front4Test60 : p36_front4Keys60.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front4Test62 : p36_front4Keys62.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front4Test64 : p36_front4Keys64.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front4Test66 : p36_front4Keys66.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front4Test68 : p36_front4Keys68.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front4Test70 : p36_front4Keys70.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front4Test72 : p36_front4Keys72.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front4Test74 : p36_front4Keys74.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front4Test76 : p36_front4Keys76.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front4Test78 : p36_front4Keys78.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front4Test80 : p36_front4Keys80.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front4Test82 : p36_front4Keys82.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front4Test84 : p36_front4Keys84.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front4Test86 : p36_front4Keys86.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front4Test88 : p36_front4Keys88.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front4Test90 : p36_front4Keys90.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front4Test92 : p36_front4Keys92.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front4Test94 : p36_front4Keys94.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front4Test96 : p36_front4Keys96.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front4Test98 : p36_front4Keys98.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front4Test100 : p36_front4Keys100.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front4Test102 : p36_front4Keys102.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front4Test104 : p36_front4Keys104.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front4Test106 : p36_front4Keys106.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front4Test108 : p36_front4Keys108.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front4Test110 : p36_front4Keys110.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front4Test112 : p36_front4Keys112.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front4Test114 : p36_front4Keys114.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front4Test116 : p36_front4Keys116.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front4Test118 : p36_front4Keys118.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front4Test120 : p36_front4Keys120.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front4Test122 : p36_front4Keys122.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front4Test124 : p36_front4Keys124.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front4Test126 : p36_front4Keys126.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front4Test128 : p36_front4Keys128.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front4Test130 : p36_front4Keys130.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front4Test132 : p36_front4Keys132.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front4Test134 : p36_front4Keys134.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front4Test136 : p36_front4Keys136.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front4Test138 : p36_front4Keys138.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front4Test140 : p36_front4Keys140.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front4Test142 : p36_front4Keys142.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front4Test144 : p36_front4Keys144.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front4Test146 : p36_front4Keys146.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front4Test148 : p36_front4Keys148.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front4Test150 : p36_front4Keys150.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front4Test152 : p36_front4Keys152.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front4Test154 : p36_front4Keys154.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front4Test156 : p36_front4Keys156.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front4Test158 : p36_front4Keys158.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel
private def p36_front4Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front4Test160 : p36_front4Keys160.all (frontier36Test p36_front4 p36_front4Root p36_front4Ext) = true := by decide +kernel

theorem p36_front4_checked : Frontier36Checked p36_front4 p36_front4Root p36_front4Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front4Keys0 ++ p36_front4Keys2 ++ p36_front4Keys4 ++ p36_front4Keys6 ++ p36_front4Keys8 ++ p36_front4Keys10 ++ p36_front4Keys12 ++ p36_front4Keys14 ++ p36_front4Keys16 ++ p36_front4Keys18 ++ p36_front4Keys20 ++ p36_front4Keys22 ++ p36_front4Keys24 ++ p36_front4Keys26 ++ p36_front4Keys28 ++ p36_front4Keys30 ++ p36_front4Keys32 ++ p36_front4Keys34 ++ p36_front4Keys36 ++ p36_front4Keys38 ++ p36_front4Keys40 ++ p36_front4Keys42 ++ p36_front4Keys44 ++ p36_front4Keys46 ++ p36_front4Keys48 ++ p36_front4Keys50 ++ p36_front4Keys52 ++ p36_front4Keys54 ++ p36_front4Keys56 ++ p36_front4Keys58 ++ p36_front4Keys60 ++ p36_front4Keys62 ++ p36_front4Keys64 ++ p36_front4Keys66 ++ p36_front4Keys68 ++ p36_front4Keys70 ++ p36_front4Keys72 ++ p36_front4Keys74 ++ p36_front4Keys76 ++ p36_front4Keys78 ++ p36_front4Keys80 ++ p36_front4Keys82 ++ p36_front4Keys84 ++ p36_front4Keys86 ++ p36_front4Keys88 ++ p36_front4Keys90 ++ p36_front4Keys92 ++ p36_front4Keys94 ++ p36_front4Keys96 ++ p36_front4Keys98 ++ p36_front4Keys100 ++ p36_front4Keys102 ++ p36_front4Keys104 ++ p36_front4Keys106 ++ p36_front4Keys108 ++ p36_front4Keys110 ++ p36_front4Keys112 ++ p36_front4Keys114 ++ p36_front4Keys116 ++ p36_front4Keys118 ++ p36_front4Keys120 ++ p36_front4Keys122 ++ p36_front4Keys124 ++ p36_front4Keys126 ++ p36_front4Keys128 ++ p36_front4Keys130 ++ p36_front4Keys132 ++ p36_front4Keys134 ++ p36_front4Keys136 ++ p36_front4Keys138 ++ p36_front4Keys140 ++ p36_front4Keys142 ++ p36_front4Keys144 ++ p36_front4Keys146 ++ p36_front4Keys148 ++ p36_front4Keys150 ++ p36_front4Keys152 ++ p36_front4Keys154 ++ p36_front4Keys156 ++ p36_front4Keys158 ++ p36_front4Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front4Test0, p36_front4Test2, p36_front4Test4, p36_front4Test6, p36_front4Test8, p36_front4Test10, p36_front4Test12, p36_front4Test14, p36_front4Test16, p36_front4Test18, p36_front4Test20, p36_front4Test22, p36_front4Test24, p36_front4Test26, p36_front4Test28, p36_front4Test30, p36_front4Test32, p36_front4Test34, p36_front4Test36, p36_front4Test38, p36_front4Test40, p36_front4Test42, p36_front4Test44, p36_front4Test46, p36_front4Test48, p36_front4Test50, p36_front4Test52, p36_front4Test54, p36_front4Test56, p36_front4Test58, p36_front4Test60, p36_front4Test62, p36_front4Test64, p36_front4Test66, p36_front4Test68, p36_front4Test70, p36_front4Test72, p36_front4Test74, p36_front4Test76, p36_front4Test78, p36_front4Test80, p36_front4Test82, p36_front4Test84, p36_front4Test86, p36_front4Test88, p36_front4Test90, p36_front4Test92, p36_front4Test94, p36_front4Test96, p36_front4Test98, p36_front4Test100, p36_front4Test102, p36_front4Test104, p36_front4Test106, p36_front4Test108, p36_front4Test110, p36_front4Test112, p36_front4Test114, p36_front4Test116, p36_front4Test118, p36_front4Test120, p36_front4Test122, p36_front4Test124, p36_front4Test126, p36_front4Test128, p36_front4Test130, p36_front4Test132, p36_front4Test134, p36_front4Test136, p36_front4Test138, p36_front4Test140, p36_front4Test142, p36_front4Test144, p36_front4Test146, p36_front4Test148, p36_front4Test150, p36_front4Test152, p36_front4Test154, p36_front4Test156, p36_front4Test158, p36_front4Test160]

end Erdos151.Order67.Master
