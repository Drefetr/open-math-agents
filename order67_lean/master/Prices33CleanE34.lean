import order67_lean.master.CleanCheck

/-! Integer prices for H = 33 at 34 ≤ E ≤ 38. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-15946381884,0,37507104,0,2182953975,0,0,[(10,4994113877)],[]⟩
 else ⟨0,0,0,0,1547227436,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,37507104,0,38176873,0,0,[(10,1804837500)],[]⟩
 else (if j < 57 then ⟨0,0,-16021396091,0,37507104,0,2417870889,0,0,[],[]⟩
 else ⟨-181883083917,0,0,0,37507104,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-75014207,0,37507104,0,135351722,0,0,[(9,1705121002)],[]⟩
 else ⟨0,-195611094273,-15946381884,0,37507104,0,348074130,0,0,[(11,4346866333)],[]⟩)
 else (if j < 62 then ⟨0,-182033112332,0,0,37507104,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10051903770,0,0,37507104,0,37507104,0,0,[(9,1769196211)],[]⟩
 else ⟨-75014207,0,-16096410298,0,37507104,0,2706618080,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-82241541959,0,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨-75014207,0,-150028414,0,37507104,0,278769013,0,0,[(8,1350750776)],[]⟩)
 else (if j < 117 then ⟨0,-12114794469,-16021396091,0,37507104,0,2562018325,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-164633112332,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-12114794469,-75014207,0,37507104,0,130261157,0,0,[(8,1664579010)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-9976889562,-15946381884,0,37507104,0,2471705167,0,0,[],[]⟩
 else ⟨0,-82391570373,0,0,37507104,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-9976889562,0,0,37507104,0,37507104,0,0,[(8,1724644599)],[]⟩
 else (if j < 169 then ⟨-150028414,0,-16171424506,0,37507104,0,3068768075,0,0,[],[]⟩
 else ⟨-49027694639,0,0,0,37507104,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-150028414,0,-225042622,0,37507104,0,480090926,0,0,[(7,1282576896)],[]⟩
 else ⟨-75014207,-15160948315,-16096410298,0,37507104,0,2836089391,0,0,[],[]⟩)
 else (if j < 174 then ⟨-75014207,-147083083917,0,0,37507104,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-75014207,-15160948315,-150028414,0,37507104,0,247412243,0,0,[(7,1516335156)],[]⟩
 else ⟨0,-12114794469,-16021396091,0,37507104,0,2702448696,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-73691570373,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-12114794469,-75014207,0,37507104,0,113771548,0,0,[(7,1612453591)],[]⟩)
 else (if j < 181 then ⟨0,-9901875355,-15946381884,0,37507104,0,2626184252,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-49177723054,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-9901875355,0,0,37507104,0,37507104,0,0,[(7,1592012685)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-225042622,0,-16246438713,0,37507104,0,3533678151,0,0,[],[]⟩
 else ⟨-32420770979,0,0,0,37507104,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-225042622,0,-300056829,0,37507104,0,840500095,0,0,[(6,965668817)],[]⟩
 else (if j < 229 then ⟨-150028414,-18510538212,-16171424506,0,37507104,0,3158997788,0,0,[],[]⟩
 else ⟨-150028414,-129383027088,0,0,37507104,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-150028414,-18510538212,-225042622,0,37507104,0,448788806,0,0,[(6,1007763572),(8,172967411)],[]⟩
 else ⟨-75014207,-15160948315,-16096410298,0,37507104,0,2926690281,0,0,[],[]⟩)
 else (if j < 234 then ⟨-75014207,-64916556166,0,0,37507104,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-75014207,-15160948315,-150028414,0,37507104,0,205921867,0,0,[(6,1423597922)],[]⟩
 else ⟨0,-49714087264,-16021396091,0,37507104,0,37507104,0,0,[(9,1592012685)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-43377723054,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-12114794469,-75014207,0,37507104,0,86313274,215476033,0,[(6,1543206515)],[]⟩)
 else (if j < 241 then ⟨0,-36350360969,-15946381884,0,37507104,0,464098840,0,0,[(9,1165420949)],[]⟩
 else (if j < 242 then ⟨0,-32570799394,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-9871869672,0,0,37507104,0,38530025,0,0,[(6,1590989764)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-300056829,0,-16321452920,0,37507104,0,4146244275,0,0,[],[]⟩
 else ⟨-22456616783,0,0,0,37507104,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-225042622,-21860128109,-16246438713,0,37507104,0,3543012735,0,0,[],[]⟩
 else (if j < 288 then ⟨-225042622,-111532941845,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨-150028414,-18510538212,-16171424506,0,37507104,0,3132403294,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-150028414,-56066527751,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨-75014207,-15160948315,-16096410298,0,37507104,0,2914415952,0,0,[],[]⟩)
 else (if j < 294 then ⟨-75014207,-37527713582,0,0,37507104,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-75014207,-15160948315,-150028414,0,37507104,0,102387180,9283901235,0,[(10,1527132609)],[]⟩
 else ⟨0,-32010046884,-16021396091,0,37507104,0,512734419,0,0,[(9,1116785370)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-64424019701,-12114794469,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-12114794469,-75014207,0,37507104,0,37507104,9558213639,0,[(10,1592012685)],[]⟩)
 else (if j < 301 then ⟨0,-25694303845,-15946381884,0,37507104,0,522111195,0,0,[(9,1107408594)],[]⟩
 else (if j < 302 then ⟨0,-22606645198,0,0,37507104,0,0,0,0,[],[]⟩
 else ⟨0,-9841863989,0,0,37507104,0,37507104,9633227846,0,[(10,1592012685)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-4169479017,0,-38828535612,1629519789,0,37507104,8063028025,0,0,[],[]⟩
 else ⟨-9067039212,0,0,37507104,0,37507104,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-4094464810,-45846560033,-38753521405,1629519789,0,37507104,6370241270,0,0,[],[]⟩
 else (if j < 344 then ⟨8641636674,-97760447054,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-4019450603,-42994418230,-38678507198,1629519789,0,37507104,4908881815,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨8716650881,-44784447812,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-3944436396,-40142276426,-38603492991,1629519789,0,37507104,3678949660,0,0,[],[]⟩)
 else (if j < 352 then ⟨8791665088,-27075771927,0,37507104,0,37507104,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-3015065320,-34727064017,-37674121915,1522725181,106794609,37507104,2929632224,0,0,[],[]⟩
 else ⟨8866679295,-18183926880,0,37507104,0,37507104,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-6758339095,-20836827130,-33919742679,1062804552,172425818,37507104,2114122678,0,0,[(10,2166096811)],[]⟩
 else ⟨8941693503,-12818814169,0,37507104,0,37507104,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-19367124891,-33844728472,1062804552,229693380,37507104,1904285201,0,0,[(2,583659607),(10,2087802144)],[]⟩
 else (if j < 392 then ⟨0,-9217067626,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-4244493225,0,-38903549820,1629519789,0,37507104,11910840221,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5393196763,0,0,37507104,0,37507104,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-4169479017,-48698701836,-38828535612,1629519789,0,37507104,37507104,0,0,[(1,14656932018)],[]⟩
 else ⟨8566622466,-89302140557,0,37507104,0,37507104,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-4094464810,-45846560033,-38753521405,1629519789,0,37507104,6832479957,0,0,[],[]⟩
 else (if j < 404 then ⟨8641636674,-40630308771,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-4019450603,-42994418230,-38678507198,1629519789,0,37507104,4814011249,0,0,[(10,1542567712)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨8716650881,-24356355370,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-3944436396,-40142276426,-38603492991,1629519789,0,37507104,3070488136,0,0,[(2,288781419)],[]⟩)
 else (if j < 412 then ⟨8791665088,-16181871567,0,37507104,0,37507104,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-1049914569,-28903922679,-35964345502,1277081337,352438452,37507104,3177026672,0,0,[(10,1692408255)],[]⟩
 else ⟨8866679295,-11247175601,0,37507104,0,37507104,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨3050880111,-18579431253,-34401482063,773858778,855661012,37507104,2700295511,0,0,[],[]⟩
 else ⟨8941693503,-7932373556,0,37507104,0,37507104,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-18715197693,-33844728472,1014728469,373921628,37507104,1993176738,0,0,[(10,1830554025)],[]⟩
 else (if j < 452 then ⟨0,-5543225178,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-3644379567,-51550843639,-38903549820,1629519789,0,0,14235324767,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨8491608259,-80693805645,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨-3569365360,-48698701836,-38828535612,1629519789,0,0,10097622348,0,0,[],[]⟩)
 else (if j < 460 then ⟨8566622466,-36401155522,0,37507104,0,37507104,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-4094464810,-45846560033,-38753521405,1629519789,0,37507104,6575356814,0,0,[(10,1273263204)],[]⟩
 else ⟨8641636674,-21586929343,0,37507104,0,37507104,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-2256566427,-37705765701,-36915623022,1409159267,220360522,37507104,4857538564,0,0,[],[]⟩
 else ⟨8716650881,-14142309149,0,37507104,0,37507104,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨800687677,-26584229836,-35076551482,1036379280,593140509,37507104,4787221760,0,0,[],[]⟩
 else (if j < 472 then ⟨8791665088,-9645531351,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨193087805,-25102604642,-34465968790,1121706040,288594868,37507104,2463539018,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨8866679295,-6622674749,0,37507104,0,37507104,0,0,0,[],[]⟩
 else ⟨4997257107,-14865461122,-34401482063,530561653,1098958136,37507104,3716909831,0,0,[(10,1658129763)],[]⟩)
 else (if j < 480 then ⟨-13651603450,-678629215,0,0,37507104,37507104,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-13119696563,-34326467856,449106815,1180412974,37507104,2837376408,0,0,[(9,1888334717)],[]⟩
 else ⟨0,-2337758098,0,0,37507104,37507104,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-12497496046,-34369827923,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨-12427664466,-77900698337,0,2727430401,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10068008349,-34294813716,0,0,0,1629519789,0,0,[],[]⟩
 else (if j < 520 then ⟨8686645198,-18557454063,0,22504262,0,37507104,0,0,0,[],[]⟩
 else ⟨0,-7638520651,-34219799508,0,0,0,1629519789,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨8761659405,-11877704111,0,22504262,0,37507104,0,0,0,[],[]⟩
 else ⟨0,-5382714593,-34144785301,0,0,0,1629519789,0,0,[],[]⟩)
 else (if j < 528 then ⟨8926690661,-7506785376,0,0,0,37507104,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-3592953211,-34069771094,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨9001704868,-4830384543,0,0,0,37507104,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1945771755,-33994756887,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨9076719076,-2897237031,0,0,0,37507104,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-978686044,-33919742679,0,0,0,1629519789,0,0,[],[]⟩
 else (if j < 540 then ⟨3151784242,-678629215,0,0,0,37507104,0,0,0,[],[]⟩
 else ⟨0,-30359285,-33844728472,0,0,0,1629519789,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-269697544,0,0,0,37507104,0,0,0,[],[]⟩
 else ⟨-12493772711,-78099023071,0,2735693932,100139851,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9992994141,-34294813716,0,0,0,1629519789,0,0,[],[]⟩
 else (if j < 580 then ⟨8755894466,-11722922359,0,88862311,134257024,0,0,0,0,[],[]⟩
 else ⟨0,-7563506444,-34219799508,0,0,0,1629519789,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8761659405,-7833557590,0,22504262,408552195,37507104,0,0,0,[],[]⟩
 else ⟨0,-5307700385,-34144785301,0,0,0,1629519789,0,0,[],[]⟩)
 else (if j < 588 then ⟨8926690661,-5082657764,0,0,428100985,37507104,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-3517939004,-34069771094,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨9001704868,-3292896382,0,0,402831976,37507104,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-1870757548,-33994756887,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨8084346381,-1645714926,0,0,373921628,37507104,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-903671837,-33919742679,0,0,0,1629519789,0,0,[],[]⟩
 else (if j < 600 then ⟨8762975596,-822857463,0,0,373921628,37507104,0,0,0,[],[]⟩
 else ⟨0,0,-33844728472,0,0,0,1629519789,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-288456496,0,0,446035752,37507104,0,0,0,[],[]⟩
 else ⟨12102580617,-12827846183,0,0,0,0,0,0,0,[],[⟨1,2,122,181428592⟩,⟨1,1,136,773479826⟩]⟩)
 else (if j < 641 then ⟨0,-8191668927,-34219799508,0,0,0,1629519789,0,0,[],[]⟩
 else (if j < 644 then ⟨12472181160,-7637223216,0,0,0,0,0,0,0,[],[⟨1,2,122,328721760⟩,⟨1,1,136,319347813⟩]⟩
 else ⟨0,-5755828772,-34144785301,0,0,0,1629519789,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10618261034,-6741276757,0,0,0,15002841,0,0,0,[],[⟨2,1,286,413828377⟩]⟩
 else ⟨0,-4197972499,-34069771094,0,0,0,1629519789,0,0,[],[]⟩)
 else (if j < 652 then ⟨10209433605,-5055957568,0,0,0,37507104,0,0,0,[],[⟨2,1,286,402576246⟩]⟩
 else (if j < 653 then ⟨0,-3375115036,-33994756887,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨9267404328,-3534515969,0,0,0,37507104,0,0,0,[],[⟨2,1,286,403417784⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2573395531,-33919742679,0,0,0,1629519789,0,0,[],[]⟩
 else ⟨10011517396,-2805451866,0,0,0,37507104,0,0,0,[],[⟨2,1,286,416052289⟩]⟩)
 else (if j < 661 then ⟨0,-2038994563,-33844728472,0,0,0,1629519789,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-2076387763,0,0,0,37507104,0,0,0,[],[⟨1,2,122,8193055⟩,⟨2,1,286,424590266⟩]⟩
 else ⟨10799353024,-10153846154,0,0,0,0,0,0,0,[],[⟨1,1,162,1015384615⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11047092252,-6741276757,0,0,0,0,0,0,0,[],[⟨1,1,162,842659595⟩]⟩
 else ⟨11174616405,-4594620193,0,0,24379617,0,0,0,0,[],[⟨1,1,162,741390415⟩]⟩)
 else (if j < 717 then ⟨7320891877,-6115779469,0,0,1001567605,37507104,0,0,0,[],[⟨1,1,162,127925901⟩]⟩
 else (if j < 721 then ⟨8018419774,-5028172969,0,0,915982293,0,0,0,0,[],[⟨1,1,162,231469527⟩]⟩
 else ⟨0,-4808974667,0,0,486751250,37507104,0,0,0,[],[⟨1,1,162,690485496⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨8768583794,-15230769231,0,0,0,0,0,0,0,[],[⟨1,2,186,1523076923⟩]⟩
 else (if j < 769 then ⟨8620286476,-13758278812,0,0,0,0,0,0,0,[],[⟨1,2,186,1578904804⟩]⟩
 else ⟨8311740106,-12999143709,0,0,0,0,0,0,0,[],[⟨1,2,186,1674794949⟩]⟩))
 else (if j < 777 then ⟨8386754313,-11684445926,0,0,0,0,0,0,0,[],[⟨1,2,186,1674794949⟩]⟩
 else (if j < 781 then ⟨3364795902,-8698930346,0,27688128,0,0,0,0,0,[],[⟨1,2,186,1460188075⟩]⟩
 else ⟨0,-7522623921,0,0,0,0,0,0,0,[],[⟨1,2,186,1426070902⟩]⟩))))))))

def p33_clean34 : Book := ⟨33,true,false,-153926311801,-204234021595,0,-15946381884,5800000000,401008448570,37507104,37507104,⟨51,19,7,1,0,0,0,20⟩,p33_clean34Rates⟩
def p33_clean34Root : AcrossRates := ⟨0,0,0,0,-27923100959,27923100959,6,38⟩

theorem p33_clean34_upper : weightedUpper p33_clean34 = -683399708 := by decide +kernel

theorem p33_clean34_private : PrivOK p33_clean34 := by
  have a : groups.all (fun p => (p33_clean34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean34Test0 : p33_clean34Keys0.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean34Test2 : p33_clean34Keys2.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean34Test4 : p33_clean34Keys4.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean34Test6 : p33_clean34Keys6.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean34Test8 : p33_clean34Keys8.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean34Test10 : p33_clean34Keys10.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean34Test12 : p33_clean34Keys12.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean34Test14 : p33_clean34Keys14.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean34Test16 : p33_clean34Keys16.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean34Test18 : p33_clean34Keys18.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean34Test20 : p33_clean34Keys20.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean34Test22 : p33_clean34Keys22.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean34Test24 : p33_clean34Keys24.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean34Test26 : p33_clean34Keys26.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean34Test28 : p33_clean34Keys28.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean34Test30 : p33_clean34Keys30.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean34Test32 : p33_clean34Keys32.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean34Test34 : p33_clean34Keys34.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean34Test36 : p33_clean34Keys36.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean34Test38 : p33_clean34Keys38.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean34Test40 : p33_clean34Keys40.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean34Test42 : p33_clean34Keys42.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean34Test44 : p33_clean34Keys44.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean34Test46 : p33_clean34Keys46.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean34Test48 : p33_clean34Keys48.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean34Test50 : p33_clean34Keys50.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean34Test52 : p33_clean34Keys52.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean34Test54 : p33_clean34Keys54.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean34Test56 : p33_clean34Keys56.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean34Test58 : p33_clean34Keys58.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean34Test60 : p33_clean34Keys60.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean34Test62 : p33_clean34Keys62.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean34Test64 : p33_clean34Keys64.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean34Test66 : p33_clean34Keys66.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean34Test68 : p33_clean34Keys68.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean34Test70 : p33_clean34Keys70.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean34Test72 : p33_clean34Keys72.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean34Test74 : p33_clean34Keys74.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean34Test76 : p33_clean34Keys76.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean34Test78 : p33_clean34Keys78.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean34Test80 : p33_clean34Keys80.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean34Test82 : p33_clean34Keys82.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean34Test84 : p33_clean34Keys84.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean34Test86 : p33_clean34Keys86.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean34Test88 : p33_clean34Keys88.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean34Test90 : p33_clean34Keys90.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean34Test92 : p33_clean34Keys92.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean34Test94 : p33_clean34Keys94.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean34Test96 : p33_clean34Keys96.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean34Test98 : p33_clean34Keys98.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean34Test100 : p33_clean34Keys100.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean34Test102 : p33_clean34Keys102.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean34Test104 : p33_clean34Keys104.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean34Test106 : p33_clean34Keys106.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean34Test108 : p33_clean34Keys108.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean34Test110 : p33_clean34Keys110.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean34Test112 : p33_clean34Keys112.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean34Test114 : p33_clean34Keys114.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean34Test116 : p33_clean34Keys116.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean34Test118 : p33_clean34Keys118.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean34Test120 : p33_clean34Keys120.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean34Test122 : p33_clean34Keys122.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean34Test124 : p33_clean34Keys124.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean34Test126 : p33_clean34Keys126.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean34Test128 : p33_clean34Keys128.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean34Test130 : p33_clean34Keys130.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean34Test132 : p33_clean34Keys132.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean34Test134 : p33_clean34Keys134.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean34Test136 : p33_clean34Keys136.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean34Test138 : p33_clean34Keys138.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean34Test140 : p33_clean34Keys140.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean34Test142 : p33_clean34Keys142.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean34Test144 : p33_clean34Keys144.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean34Test146 : p33_clean34Keys146.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean34Test148 : p33_clean34Keys148.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean34Test150 : p33_clean34Keys150.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean34Test152 : p33_clean34Keys152.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean34Test154 : p33_clean34Keys154.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean34Test156 : p33_clean34Keys156.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean34Test158 : p33_clean34Keys158.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel
private def p33_clean34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean34Test160 : p33_clean34Keys160.all (cleanTest p33_clean34 p33_clean34Root) = true := by decide +kernel

theorem p33_clean34_checked : CleanChecked p33_clean34 p33_clean34Root := by
  apply clean_of_test
  rw [show groups = p33_clean34Keys0 ++ p33_clean34Keys2 ++ p33_clean34Keys4 ++ p33_clean34Keys6 ++ p33_clean34Keys8 ++ p33_clean34Keys10 ++ p33_clean34Keys12 ++ p33_clean34Keys14 ++ p33_clean34Keys16 ++ p33_clean34Keys18 ++ p33_clean34Keys20 ++ p33_clean34Keys22 ++ p33_clean34Keys24 ++ p33_clean34Keys26 ++ p33_clean34Keys28 ++ p33_clean34Keys30 ++ p33_clean34Keys32 ++ p33_clean34Keys34 ++ p33_clean34Keys36 ++ p33_clean34Keys38 ++ p33_clean34Keys40 ++ p33_clean34Keys42 ++ p33_clean34Keys44 ++ p33_clean34Keys46 ++ p33_clean34Keys48 ++ p33_clean34Keys50 ++ p33_clean34Keys52 ++ p33_clean34Keys54 ++ p33_clean34Keys56 ++ p33_clean34Keys58 ++ p33_clean34Keys60 ++ p33_clean34Keys62 ++ p33_clean34Keys64 ++ p33_clean34Keys66 ++ p33_clean34Keys68 ++ p33_clean34Keys70 ++ p33_clean34Keys72 ++ p33_clean34Keys74 ++ p33_clean34Keys76 ++ p33_clean34Keys78 ++ p33_clean34Keys80 ++ p33_clean34Keys82 ++ p33_clean34Keys84 ++ p33_clean34Keys86 ++ p33_clean34Keys88 ++ p33_clean34Keys90 ++ p33_clean34Keys92 ++ p33_clean34Keys94 ++ p33_clean34Keys96 ++ p33_clean34Keys98 ++ p33_clean34Keys100 ++ p33_clean34Keys102 ++ p33_clean34Keys104 ++ p33_clean34Keys106 ++ p33_clean34Keys108 ++ p33_clean34Keys110 ++ p33_clean34Keys112 ++ p33_clean34Keys114 ++ p33_clean34Keys116 ++ p33_clean34Keys118 ++ p33_clean34Keys120 ++ p33_clean34Keys122 ++ p33_clean34Keys124 ++ p33_clean34Keys126 ++ p33_clean34Keys128 ++ p33_clean34Keys130 ++ p33_clean34Keys132 ++ p33_clean34Keys134 ++ p33_clean34Keys136 ++ p33_clean34Keys138 ++ p33_clean34Keys140 ++ p33_clean34Keys142 ++ p33_clean34Keys144 ++ p33_clean34Keys146 ++ p33_clean34Keys148 ++ p33_clean34Keys150 ++ p33_clean34Keys152 ++ p33_clean34Keys154 ++ p33_clean34Keys156 ++ p33_clean34Keys158 ++ p33_clean34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean34Test0, p33_clean34Test2, p33_clean34Test4, p33_clean34Test6, p33_clean34Test8, p33_clean34Test10, p33_clean34Test12, p33_clean34Test14, p33_clean34Test16, p33_clean34Test18, p33_clean34Test20, p33_clean34Test22, p33_clean34Test24, p33_clean34Test26, p33_clean34Test28, p33_clean34Test30, p33_clean34Test32, p33_clean34Test34, p33_clean34Test36, p33_clean34Test38, p33_clean34Test40, p33_clean34Test42, p33_clean34Test44, p33_clean34Test46, p33_clean34Test48, p33_clean34Test50, p33_clean34Test52, p33_clean34Test54, p33_clean34Test56, p33_clean34Test58, p33_clean34Test60, p33_clean34Test62, p33_clean34Test64, p33_clean34Test66, p33_clean34Test68, p33_clean34Test70, p33_clean34Test72, p33_clean34Test74, p33_clean34Test76, p33_clean34Test78, p33_clean34Test80, p33_clean34Test82, p33_clean34Test84, p33_clean34Test86, p33_clean34Test88, p33_clean34Test90, p33_clean34Test92, p33_clean34Test94, p33_clean34Test96, p33_clean34Test98, p33_clean34Test100, p33_clean34Test102, p33_clean34Test104, p33_clean34Test106, p33_clean34Test108, p33_clean34Test110, p33_clean34Test112, p33_clean34Test114, p33_clean34Test116, p33_clean34Test118, p33_clean34Test120, p33_clean34Test122, p33_clean34Test124, p33_clean34Test126, p33_clean34Test128, p33_clean34Test130, p33_clean34Test132, p33_clean34Test134, p33_clean34Test136, p33_clean34Test138, p33_clean34Test140, p33_clean34Test142, p33_clean34Test144, p33_clean34Test146, p33_clean34Test148, p33_clean34Test150, p33_clean34Test152, p33_clean34Test154, p33_clean34Test156, p33_clean34Test158, p33_clean34Test160]

end Erdos151.Order67.Master
