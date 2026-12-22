import order67_lean.master.Frontier35

/-! Integer prices for the exposed vertices at 35 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p35_front3Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-4019590887088,0,47548837209,0,47548837209,0,0,[(10,570781901240)],[]⟩
 else ⟨0,0,0,0,47548837209,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,47548837209,0,47548837209,0,0,[(10,168822812532)],[]⟩
 else (if j < 57 then ⟨0,0,-3890070861833,0,47548837209,0,47548837209,0,0,[(10,514555568767)],[]⟩
 else ⟨0,0,0,0,47548837209,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-95097674419,0,47548837209,0,111546410516,0,0,[(9,150064722250)],[]⟩
 else ⟨0,-9329339534884,-3408475512996,0,47548837209,0,47548837209,0,0,[(10,509670363831)],[]⟩)
 else (if j < 62 then ⟨0,-9139144186047,0,0,47548837209,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-9329339534884,0,0,47548837209,0,61133670374,0,0,[(9,155237979367)],[]⟩
 else ⟨-95097674419,0,-3711066011690,0,47548837209,0,47548837209,0,0,[(11,412164321640)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-95097674419,0,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨-95097674419,0,-190195348837,0,47548837209,0,169044123193,0,0,[(8,126617109399)],[]⟩)
 else (if j < 117 then ⟨0,-10178637209302,-3147589056088,0,47548837209,0,47548837209,0,0,[(11,400279443811)],[]⟩
 else (if j < 118 then ⟨0,-10178637209302,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,99420175990,0,0,[(8,168822812532)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-9234241860465,-2738529859470,0,47548837209,0,47548837209,0,0,[(11,402432544071)],[]⟩
 else ⟨0,-9139144186047,0,0,47548837209,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-9234241860465,0,0,47548837209,0,52750219987,0,0,[(8,211028515664)],[]⟩
 else (if j < 169 then ⟨-190195348837,0,-285293023256,0,47548837209,0,577955148199,0,0,[(11,61390113648)],[]⟩
 else ⟨-190195348837,0,0,0,47548837209,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-190195348837,0,-285293023256,0,47548837209,0,245937674419,0,0,[(8,84411406266)],[]⟩
 else ⟨-95097674419,-11218130232558,-190195348837,0,47548837209,0,480345690834,0,0,[(10,101293687519)],[]⟩)
 else (if j < 174 then ⟨-95097674419,-11218130232558,0,0,47548837209,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-95097674419,-11218130232558,-190195348837,0,47548837209,0,148328217054,0,0,[(7,144705267884)],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,414216078431,0,0,[(7,192940357179)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-10178637209302,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,82198604651,0,0,[(7,192940357179)],[]⟩)
 else (if j < 181 then ⟨0,-9139144186047,0,0,47548837209,0,379566310990,0,0,[(9,187580902813)],[]⟩
 else (if j < 182 then ⟨0,-9139144186047,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-9139144186047,0,0,47548837209,0,47548837209,0,0,[(7,241175446474)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-285293023256,0,-380390697674,0,47548837209,0,587202801404,0,0,[(11,30695056824)],[]⟩
 else ⟨-285293023256,0,0,0,47548837209,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-285293023256,0,-380390697674,0,47548837209,0,386437632135,0,0,[(6,56274270844)],[]⟩
 else (if j < 229 then ⟨-190195348837,-11761190697674,-285293023256,0,47548837209,0,455365187652,0,0,[(10,67529125013)],[]⟩
 else ⟨-190195348837,-11761190697674,0,0,47548837209,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-190195348837,-11761190697674,-285293023256,0,47548837209,0,248607399577,0,0,[(8,84411406266)],[]⟩
 else ⟨-95097674419,-11218130232558,-190195348837,0,47548837209,0,343004216975,0,0,[(6,168822812532)],[]⟩)
 else (if j < 234 then ⟨-95097674419,-11218130232558,0,0,47548837209,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-95097674419,-11218130232558,-190195348837,0,47548837209,0,131139112051,0,0,[(6,168822812532)],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,282495925772,0,0,[(6,225097083375)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-10178637209302,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,67880443975,0,0,[(6,225097083375)],[]⟩)
 else (if j < 241 then ⟨0,-9139144186047,0,0,47548837209,0,263048301909,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-9139144186047,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-9139144186047,0,0,47548837209,0,47548837209,0,0,[(6,281371354219)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-380390697674,0,-475488372093,0,47548837209,0,568980848153,0,0,[],[]⟩
 else ⟨-380390697674,0,0,0,47548837209,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-285293023256,-12304251162791,-380390697674,0,47548837209,0,369599628716,0,0,[(4,84411406266)],[]⟩
 else (if j < 288 then ⟨-285293023256,-12304251162791,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨-190195348837,-11761190697674,-285293023256,0,47548837209,0,226361422709,0,0,[(5,135058250025)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-190195348837,-11761190697674,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨-95097674419,-11218130232558,-190195348837,0,47548837209,0,94577838577,0,0,[(5,202587375038)],[]⟩)
 else (if j < 294 then ⟨-95097674419,-11218130232558,0,0,47548837209,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-95097674419,-11218130232558,-190195348837,0,47548837209,0,97517151163,175608110591,0,[(10,118854498578)],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,47548837209,0,0,[(5,270116500050)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-10178637209302,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-10178637209302,-95097674419,0,47548837209,0,47548837209,337645625063,0,[(10,168822812532)],[]⟩)
 else (if j < 301 then ⟨0,-9139144186047,0,0,47548837209,0,56072503420,0,0,[(5,337645625063)],[]⟩
 else (if j < 302 then ⟨0,-9139144186047,0,0,47548837209,0,0,0,0,[],[]⟩
 else ⟨0,-9139144186047,0,0,47548837209,0,56605232558,0,0,[(10,159766417183)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨3582874418605,0,-2068618822990,0,184184993628,47548837209,1118610248511,0,0,[(5,157066844560)],[]⟩
 else ⟨8192150406276,0,0,0,454576548053,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3677972093023,-8495043881048,-1973521148571,0,178820550943,47548837209,879464798999,0,0,[(4,272698297938)],[]⟩
 else (if j < 344 then ⟨7775930615483,-3460774283213,0,7961532176,290567058936,47548837209,0,0,0,[],[]⟩
 else ⟨3773069767442,-7908402685471,-1878423474152,0,192964256430,47548837209,726637853439,0,0,[(8,155023371915)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨7902874418605,-2450158139535,0,0,258720930233,47548837209,0,0,0,[],[]⟩
 else ⟨3868167441860,-7394248161591,-1783325799734,0,200278321685,47548837209,592783365241,0,0,[(4,361054470188)],[]⟩)
 else (if j < 352 then ⟨7997972093023,-2581843602233,0,0,329162083219,47548837209,0,0,0,[],[]⟩
 else (if j < 353 then ⟨3963265116279,-6800462456584,-1688228125315,0,205642764370,47548837209,504198704372,0,0,[(4,415961441684)],[]⟩
 else ⟨8093069767442,-1767731949698,0,0,302237278762,47548837209,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨4058362790698,-6139146969824,-1593130450897,0,216371649741,47548837209,47548837209,0,0,[(7,168822812532)],[]⟩
 else ⟨8188167441860,-607984065461,0,0,256443195521,47548837209,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5420400848289,-1498032776478,0,178820550943,47548837209,389405827911,0,0,[(11,218500939008)],[]⟩
 else (if j < 392 then ⟨0,-115996416936,0,11599641694,200016959170,47548837209,0,0,0,[],[]⟩
 else ⟨253403382073,0,-2163716497408,0,184184993628,47548837209,131027998080,0,0,[(6,85343651660)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨7921111193798,0,0,0,476569240310,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨3582874418605,-9227614810322,-2068618822990,0,178820550943,47548837209,1162506091308,0,0,[(5,165649952857)],[]⟩
 else ⟨7712679069767,-3624702790175,0,0,233453720669,47548837209,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨3677972093023,-8613655053813,-1973521148571,0,189549436314,47548837209,899459691734,0,0,[(4,251240527196)],[]⟩
 else (if j < 404 then ⟨7799815212010,-3098524569210,0,1990383044,258720930233,47548837209,0,0,0,[],[]⟩
 else ⟨3773069767442,-7897475988872,-1878423474152,0,187500908131,47548837209,47548837209,0,0,[(6,168822812532)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨7896506354232,-3155624829979,0,1592016093,328551409792,47548837209,0,0,0,[],[]⟩
 else ⟨3868167441860,-7428651082278,-1783325799734,0,216371649741,47548837209,595432942133,0,0,[],[]⟩)
 else (if j < 412 then ⟨7997972093023,-2025760082615,0,0,273553731257,47548837209,0,0,0,[],[]⟩
 else (if j < 413 then ⟨3465379677431,-6800462456584,-1688228125315,0,216371649741,47548837209,436984008994,0,0,[],[]⟩
 else ⟨8129755077755,-1489912188911,0,0,276289568199,45714571694,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨4058362790698,-6110431652437,-1593130450897,0,216371649741,47548837209,492833621397,0,0,[],[]⟩
 else ⟨8188167441860,-539570051049,0,0,222236188315,47548837209,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5495503045885,-1498032776478,0,216371649741,47548837209,515521233659,0,0,[(4,525775384676)],[]⟩
 else (if j < 452 then ⟨0,-107758729994,0,8455944661,204974646566,45763733399,0,0,0,[],[]⟩
 else ⟨3510150633657,-9991914336344,-2163716497408,0,184184993628,46150469117,47548837209,0,0,[(3,168822812532)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨7617581395349,-4974822657787,0,0,307795638347,47548837209,0,0,0,[],[]⟩
 else ⟨3582874418605,-9275444202661,-2068618822990,0,178820550943,47548837209,47548837209,0,0,[(1,3966074593),(5,164856737938)],[]⟩)
 else (if j < 460 then ⟨7675233599493,-4395192852637,0,9361367569,307795638347,47548837209,0,0,0,[],[]⟩
 else (if j < 461 then ⟨3677972093023,-8861012851027,-1973521148571,0,216371649741,47548837209,861571016310,0,0,[(5,147347994903)],[]⟩
 else ⟨7807776744186,-3748605746942,0,0,321735709160,47548837209,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨3773069767442,-7989559845618,-1878423474152,0,194913878999,47548837209,509788538930,0,0,[(2,612294997384)],[]⟩
 else ⟨7902874418605,-2450158139535,0,0,258720930233,47548837209,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨3868167441860,-7332684547625,-1783325799734,0,200278321685,47548837209,376577551437,0,0,[(2,722108940376)],[]⟩
 else (if j < 472 then ⟨7997972093023,-1814458914729,0,0,247141085271,47548837209,0,0,0,[],[]⟩
 else ⟨3963265116279,-6800462456584,-1688228125315,0,216371649741,47548837209,364615470379,0,0,[(2,778278456514)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨8093069767442,-1178759689922,0,0,235561240310,47548837209,0,0,0,[],[]⟩
 else ⟨4058362790698,-6110431652437,-1593130450897,0,216371649741,47548837209,437891075428,0,0,[(4,457457306466)],[]⟩)
 else (if j < 480 then ⟨8188167441860,-541530159533,0,0,191091485039,47548837209,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5490506714333,-1498032776478,0,216371649741,45050671433,547088423206,0,0,[(4,523277218900)],[]⟩
 else ⟨0,-162394983711,0,11599641694,187499944143,47548837209,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-9723240310078,-2578589910796,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨7617581395349,-3770334883721,0,0,0,47548837209,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9014702325581,-2145846611315,0,0,0,216371649741,0,0,[],[]⟩
 else (if j < 520 then ⟨7712679069767,-3157795348837,0,0,0,47548837209,0,0,0,[],[]⟩
 else ⟨0,-8386537215152,-1973521148571,0,0,0,216371649741,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨7807776744186,-2545255813953,0,0,0,47548837209,0,0,0,[],[]⟩
 else ⟨0,-7875129966696,-1878423474152,0,0,0,216371649741,0,0,[],[]⟩)
 else (if j < 528 then ⟨7869512824803,-2133528205699,0,8340398450,0,47548837209,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7363722718241,-1783325799734,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨7962676607559,-1643231342098,0,8823871366,0,47548837209,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6852315469786,-1688228125315,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨8086603574411,-1076026518257,0,1616548258,0,47548837209,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6340908221331,-1593130450897,0,0,0,216371649741,0,0,[],[]⟩
 else (if j < 540 then ⟨8116734845033,-743310934990,0,17858149207,0,47548837209,0,0,0,[],[]⟩
 else ⟨0,-5420400848289,-1498032776478,0,0,0,216371649741,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-344053746770,0,21503359173,0,47548837209,0,0,0,[],[]⟩
 else ⟨7617581395349,-3770334883721,0,0,0,47548837209,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9206699224806,-2145846611315,0,0,0,216371649741,0,0,[],[]⟩
 else (if j < 580 then ⟨8438982992304,-4158703271126,0,9361367569,323155187005,9361367569,0,0,0,[],[]⟩
 else ⟨0,-8617013784046,-1973521148571,0,0,0,216371649741,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8589060886708,-3252689411482,0,7961532176,310938183232,0,0,0,0,[],[]⟩
 else ⟨0,-8105606535591,-1878423474152,0,0,0,216371649741,0,0,[],[]⟩)
 else (if j < 588 then ⟨7902874418605,-2450158139535,0,0,258720930233,47548837209,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7594199287136,-1783325799734,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨7997972093023,-1592502325581,0,0,136162790698,47548837209,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7082792038681,-1688228125315,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨8093069767442,-1439210147992,0,0,268117547569,47548837209,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6571384790226,-1593130450897,0,0,0,216371649741,0,0,[],[]⟩
 else (if j < 600 then ⟨8188167441860,-612539534884,0,0,258720930233,47548837209,0,0,0,[],[]⟩
 else ⟨0,-5548570293316,-1498032776478,0,0,0,216371649741,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-264018087855,0,0,233378552972,47548837209,0,0,0,[],[]⟩
 else ⟨8723418698441,-3402697860256,0,0,0,0,0,0,0,[],[⟨2,1,286,122000868113⟩]⟩)
 else (if j < 641 then ⟨0,-8847490352941,-1973521148571,0,0,0,216371649741,0,0,[],[]⟩
 else (if j < 644 then ⟨9629013237925,-2160071556351,0,0,0,0,0,0,0,[],[⟨1,2,122,145043291592⟩]⟩
 else ⟨0,-8336083104486,-1878423474152,0,0,0,216371649741,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨9242218604651,-2096530232558,0,0,0,0,0,0,0,[],[⟨2,1,286,129455813953⟩]⟩
 else ⟨0,-7824675856031,-1783325799734,0,0,0,216371649741,0,0,[],[]⟩)
 else (if j < 652 then ⟨8621320388926,-1449956884518,0,0,0,35764508421,0,0,0,[],[⟨1,2,122,17515391474⟩,⟨2,1,286,94189790429⟩]⟩
 else (if j < 653 then ⟨0,-7313268607576,-1688228125315,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨8702467009698,-1489912188911,0,0,0,38352823803,0,0,0,[],[⟨2,1,286,141825658045⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6801861359121,-1593130450897,0,0,0,216371649741,0,0,[],[]⟩
 else ⟨8790352232828,-453117152673,0,0,0,34668788093,0,0,0,[],[⟨2,1,286,114861269551⟩]⟩)
 else (if j < 661 then ⟨0,-5779046862211,-1498032776478,0,0,0,216371649741,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-347422072360,0,0,0,40831887574,0,0,0,[],[⟨2,1,286,124217950529⟩]⟩
 else ⟨9642548022473,-2819856425957,0,0,0,0,0,0,0,[],[⟨1,2,156,169465463066⟩,⟨1,1,162,102966340919⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨9846716279070,-2172241860465,0,0,0,0,0,0,0,[],[⟨1,2,156,224902325581⟩,⟨1,1,162,46627906977⟩]⟩
 else ⟨9492009302326,-1629181395349,0,0,0,0,0,0,0,[],[⟨1,1,162,271530232558⟩]⟩)
 else (if j < 717 then ⟨9677067906977,-1535557209302,0,0,0,0,0,0,0,[],[⟨1,1,162,316510697674⟩]⟩
 else (if j < 721 then ⟨9071841812148,-859640301914,0,2804265579,304660037697,2804265579,0,0,0,[],[]⟩
 else ⟨0,223175025668,0,0,63628313385,0,0,0,0,[],[⟨1,2,156,140693544345⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3383701823616,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨9058025140922,-3223173716996,0,16573705168,0,183660269,0,0,0,[],[⟨1,2,186,349711759469⟩]⟩
 else ⟨8980882469757,-3096586414661,0,41996940935,0,0,0,0,0,[],[⟨1,2,186,335791931614⟩]⟩))
 else (if j < 777 then ⟨8879043881592,-3176444301651,0,61994708600,0,0,0,0,0,[],[⟨1,2,186,354268992248⟩]⟩
 else (if j < 781 then ⟨8702111627907,-3012500775194,0,95998449612,0,0,0,0,0,[],[⟨1,2,186,354268992248⟩]⟩
 else ⟨0,-2254311578281,0,115238284447,0,0,0,0,0,[],[⟨1,2,186,255703624228⟩]⟩))))))))

def p35_front3 : Book := ⟨35,true,false,83728469767442,-84723915184679,-13801549931601,0,5280759507524,-229209407113543,47548837209,0,⟨81,12,8,1,0,0,0,4⟩,p35_front3Rates⟩
def p35_front3Root : AcrossRates := ⟨0,0,0,0,-2316107934337,2316107934337,1,24⟩
def p35_front3Ext : FrontRates := ⟨120000000000,0,2316107934337,4632215868673⟩

theorem p35_front3_upper : weightedUpper p35_front3 = -1744948812616 := by decide +kernel

theorem p35_front3_private : PrivOK p35_front3 := by
  have a : groups.all (fun p => (p35_front3.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_front3Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_front3Test0 : p35_front3Keys0.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_front3Test2 : p35_front3Keys2.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_front3Test4 : p35_front3Keys4.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_front3Test6 : p35_front3Keys6.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_front3Test8 : p35_front3Keys8.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_front3Test10 : p35_front3Keys10.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_front3Test12 : p35_front3Keys12.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_front3Test14 : p35_front3Keys14.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_front3Test16 : p35_front3Keys16.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_front3Test18 : p35_front3Keys18.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_front3Test20 : p35_front3Keys20.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_front3Test22 : p35_front3Keys22.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_front3Test24 : p35_front3Keys24.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_front3Test26 : p35_front3Keys26.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_front3Test28 : p35_front3Keys28.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_front3Test30 : p35_front3Keys30.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_front3Test32 : p35_front3Keys32.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_front3Test34 : p35_front3Keys34.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_front3Test36 : p35_front3Keys36.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_front3Test38 : p35_front3Keys38.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_front3Test40 : p35_front3Keys40.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_front3Test42 : p35_front3Keys42.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_front3Test44 : p35_front3Keys44.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_front3Test46 : p35_front3Keys46.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_front3Test48 : p35_front3Keys48.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_front3Test50 : p35_front3Keys50.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_front3Test52 : p35_front3Keys52.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_front3Test54 : p35_front3Keys54.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_front3Test56 : p35_front3Keys56.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_front3Test58 : p35_front3Keys58.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_front3Test60 : p35_front3Keys60.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_front3Test62 : p35_front3Keys62.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_front3Test64 : p35_front3Keys64.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_front3Test66 : p35_front3Keys66.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_front3Test68 : p35_front3Keys68.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_front3Test70 : p35_front3Keys70.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_front3Test72 : p35_front3Keys72.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_front3Test74 : p35_front3Keys74.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_front3Test76 : p35_front3Keys76.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_front3Test78 : p35_front3Keys78.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_front3Test80 : p35_front3Keys80.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_front3Test82 : p35_front3Keys82.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_front3Test84 : p35_front3Keys84.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_front3Test86 : p35_front3Keys86.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_front3Test88 : p35_front3Keys88.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_front3Test90 : p35_front3Keys90.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_front3Test92 : p35_front3Keys92.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_front3Test94 : p35_front3Keys94.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_front3Test96 : p35_front3Keys96.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_front3Test98 : p35_front3Keys98.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_front3Test100 : p35_front3Keys100.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_front3Test102 : p35_front3Keys102.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_front3Test104 : p35_front3Keys104.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_front3Test106 : p35_front3Keys106.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_front3Test108 : p35_front3Keys108.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_front3Test110 : p35_front3Keys110.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_front3Test112 : p35_front3Keys112.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_front3Test114 : p35_front3Keys114.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_front3Test116 : p35_front3Keys116.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_front3Test118 : p35_front3Keys118.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_front3Test120 : p35_front3Keys120.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_front3Test122 : p35_front3Keys122.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_front3Test124 : p35_front3Keys124.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_front3Test126 : p35_front3Keys126.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_front3Test128 : p35_front3Keys128.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_front3Test130 : p35_front3Keys130.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_front3Test132 : p35_front3Keys132.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_front3Test134 : p35_front3Keys134.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_front3Test136 : p35_front3Keys136.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_front3Test138 : p35_front3Keys138.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_front3Test140 : p35_front3Keys140.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_front3Test142 : p35_front3Keys142.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_front3Test144 : p35_front3Keys144.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_front3Test146 : p35_front3Keys146.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_front3Test148 : p35_front3Keys148.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_front3Test150 : p35_front3Keys150.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_front3Test152 : p35_front3Keys152.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_front3Test154 : p35_front3Keys154.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_front3Test156 : p35_front3Keys156.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_front3Test158 : p35_front3Keys158.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel
private def p35_front3Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_front3Test160 : p35_front3Keys160.all (frontier35Test p35_front3 p35_front3Root p35_front3Ext) = true := by decide +kernel

theorem p35_front3_checked : Frontier35Checked p35_front3 p35_front3Root p35_front3Ext := by
  apply frontier35_of_test
  rw [show groups = p35_front3Keys0 ++ p35_front3Keys2 ++ p35_front3Keys4 ++ p35_front3Keys6 ++ p35_front3Keys8 ++ p35_front3Keys10 ++ p35_front3Keys12 ++ p35_front3Keys14 ++ p35_front3Keys16 ++ p35_front3Keys18 ++ p35_front3Keys20 ++ p35_front3Keys22 ++ p35_front3Keys24 ++ p35_front3Keys26 ++ p35_front3Keys28 ++ p35_front3Keys30 ++ p35_front3Keys32 ++ p35_front3Keys34 ++ p35_front3Keys36 ++ p35_front3Keys38 ++ p35_front3Keys40 ++ p35_front3Keys42 ++ p35_front3Keys44 ++ p35_front3Keys46 ++ p35_front3Keys48 ++ p35_front3Keys50 ++ p35_front3Keys52 ++ p35_front3Keys54 ++ p35_front3Keys56 ++ p35_front3Keys58 ++ p35_front3Keys60 ++ p35_front3Keys62 ++ p35_front3Keys64 ++ p35_front3Keys66 ++ p35_front3Keys68 ++ p35_front3Keys70 ++ p35_front3Keys72 ++ p35_front3Keys74 ++ p35_front3Keys76 ++ p35_front3Keys78 ++ p35_front3Keys80 ++ p35_front3Keys82 ++ p35_front3Keys84 ++ p35_front3Keys86 ++ p35_front3Keys88 ++ p35_front3Keys90 ++ p35_front3Keys92 ++ p35_front3Keys94 ++ p35_front3Keys96 ++ p35_front3Keys98 ++ p35_front3Keys100 ++ p35_front3Keys102 ++ p35_front3Keys104 ++ p35_front3Keys106 ++ p35_front3Keys108 ++ p35_front3Keys110 ++ p35_front3Keys112 ++ p35_front3Keys114 ++ p35_front3Keys116 ++ p35_front3Keys118 ++ p35_front3Keys120 ++ p35_front3Keys122 ++ p35_front3Keys124 ++ p35_front3Keys126 ++ p35_front3Keys128 ++ p35_front3Keys130 ++ p35_front3Keys132 ++ p35_front3Keys134 ++ p35_front3Keys136 ++ p35_front3Keys138 ++ p35_front3Keys140 ++ p35_front3Keys142 ++ p35_front3Keys144 ++ p35_front3Keys146 ++ p35_front3Keys148 ++ p35_front3Keys150 ++ p35_front3Keys152 ++ p35_front3Keys154 ++ p35_front3Keys156 ++ p35_front3Keys158 ++ p35_front3Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_front3Test0, p35_front3Test2, p35_front3Test4, p35_front3Test6, p35_front3Test8, p35_front3Test10, p35_front3Test12, p35_front3Test14, p35_front3Test16, p35_front3Test18, p35_front3Test20, p35_front3Test22, p35_front3Test24, p35_front3Test26, p35_front3Test28, p35_front3Test30, p35_front3Test32, p35_front3Test34, p35_front3Test36, p35_front3Test38, p35_front3Test40, p35_front3Test42, p35_front3Test44, p35_front3Test46, p35_front3Test48, p35_front3Test50, p35_front3Test52, p35_front3Test54, p35_front3Test56, p35_front3Test58, p35_front3Test60, p35_front3Test62, p35_front3Test64, p35_front3Test66, p35_front3Test68, p35_front3Test70, p35_front3Test72, p35_front3Test74, p35_front3Test76, p35_front3Test78, p35_front3Test80, p35_front3Test82, p35_front3Test84, p35_front3Test86, p35_front3Test88, p35_front3Test90, p35_front3Test92, p35_front3Test94, p35_front3Test96, p35_front3Test98, p35_front3Test100, p35_front3Test102, p35_front3Test104, p35_front3Test106, p35_front3Test108, p35_front3Test110, p35_front3Test112, p35_front3Test114, p35_front3Test116, p35_front3Test118, p35_front3Test120, p35_front3Test122, p35_front3Test124, p35_front3Test126, p35_front3Test128, p35_front3Test130, p35_front3Test132, p35_front3Test134, p35_front3Test136, p35_front3Test138, p35_front3Test140, p35_front3Test142, p35_front3Test144, p35_front3Test146, p35_front3Test148, p35_front3Test150, p35_front3Test152, p35_front3Test154, p35_front3Test156, p35_front3Test158, p35_front3Test160]

end Erdos151.Order67.Master
