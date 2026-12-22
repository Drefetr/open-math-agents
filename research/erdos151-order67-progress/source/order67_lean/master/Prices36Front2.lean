import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front2Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,130022135470,0,130022135470,0,0,[(2,149078034490),(4,25607683902)],[]⟩
 else ⟨0,0,0,0,111447544689,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,18574590781,111447544689,0,130022135470,552122439450,111447544689,[(10,174685718393)],[]⟩
 else (if j < 57 then ⟨0,0,-260044270941,0,111447544689,0,301894616615,0,0,[(5,2813237248)],[]⟩
 else ⟨0,0,0,0,111447544689,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-148596726252,0,-260044270941,18574590781,111447544689,0,130022135470,717927391080,0,[(9,174685718393)],[]⟩
 else ⟨0,-14791825213530,0,0,130022135470,0,137444965142,0,0,[(2,153430150382),(5,13832738338)],[]⟩)
 else (if j < 62 then ⟨0,-14505563764257,0,0,111447544689,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-15089018666033,-37149181563,18574590781,111447544689,0,130022135470,355969584864,111447544689,[(9,174685718393)],[]⟩
 else ⟨-260044270941,0,-855393792426,0,111447544689,0,304707853863,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-260044270941,0,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-260044270941,0,-520088541882,0,111447544689,0,130022135470,669718020094,0,[(8,174685718393)],[]⟩)
 else (if j < 117 then ⟨0,-15638050498318,-270540896832,0,111447544689,0,304707853863,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-15638050498318,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-148596726252,-16046691495511,-297193452504,18574590781,111447544689,0,183031508850,106580316218,0,[(8,121676345013)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-14664894690693,0,0,126728620378,0,132270778794,0,0,[(2,172437075069)],[]⟩
 else ⟨0,-14505563764257,0,0,111447544689,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-14970770236393,-74298363126,18574590781,111447544689,0,131700956587,164554223499,111447544689,[(8,173006897276)],[]⟩
 else (if j < 169 then ⟨-520088541882,0,-1464809500152,0,111447544689,0,304707853863,0,0,[],[]⟩
 else ⟨-520088541882,0,0,0,111447544689,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-520088541882,0,-780132812823,0,111447544689,0,285334844785,0,0,[(8,47299536283)],[]⟩
 else ⟨-260044270941,-16807686413943,-879956604558,0,111447544689,0,304707853863,0,0,[],[]⟩)
 else (if j < 174 then ⟨-260044270941,-16807686413943,0,0,111447544689,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-408640997193,-17216327411136,-557237723445,18574590781,111447544689,0,236009231194,0,0,[(7,32129974255),(8,36568648414)],[]⟩
 else ⟨0,-15675199679881,-285816413574,0,116091192384,0,304707853863,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-15638050498318,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-148596726252,-16046691495511,-334342634067,18574590781,111447544689,0,165150288378,106773440471,111447544689,[(7,139557565485)],[]⟩)
 else (if j < 181 then ⟨0,-14596788306513,0,0,126651635065,0,179366985059,0,0,[(2,55865239033),(3,69475629772)],[]⟩
 else (if j < 182 then ⟨0,-14505563764257,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨0,-14877055579887,-111447544689,18574590781,111447544689,0,130022135470,0,111447544689,[(7,174685718393)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-780132812823,0,-2074225207878,0,111447544689,0,304707853863,0,0,[],[]⟩
 else ⟨-780132812823,0,0,0,111447544689,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-780132812823,0,-1040177083764,0,111447544689,0,412454835476,0,0,[(9,3224983720)],[]⟩
 else (if j < 229 then ⟨-520088541882,-17488263967010,-1489372312284,0,111447544689,0,304707853863,0,0,[],[]⟩
 else ⟨-520088541882,-17488263967010,0,0,111447544689,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-668685268134,-17896904964203,-817281994386,18574590781,111447544689,0,341601985981,0,111447544689,[(9,18676396701)],[]⟩
 else ⟨-260044270941,-16844835595506,-895232121300,0,116091192384,0,304707853863,0,0,[],[]⟩)
 else (if j < 234 then ⟨-260044270941,-16807686413943,0,0,111447544689,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-408640997193,-17216327411136,-594386905008,18574590781,111447544689,0,219787420453,0,0,[(6,81175273185),(9,3745160225)],[]⟩
 else ⟨0,-15712348861444,-301091930316,0,120734840080,0,304707853863,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-15638050498318,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-148596726252,-16046691495511,-371491815630,18574590781,111447544689,0,154924311230,25272663833,111447544689,[(6,149783542633)],[]⟩)
 else (if j < 241 then ⟨0,-14589149422773,0,0,125378487775,0,158368461206,0,0,[(2,145969917302),(3,369475355)],[]⟩
 else (if j < 242 then ⟨0,-14505563764257,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨0,-14877055579887,-148596726252,18574590781,111447544689,0,130022135470,0,111447544689,[(6,204349850465)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1040177083764,0,-2683640915604,0,111447544689,0,304707853863,0,0,[],[]⟩
 else ⟨-1040177083764,0,0,0,111447544689,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-780132812823,-18488923589604,-2098788020011,0,111447544689,0,304707853863,0,0,[],[]⟩
 else (if j < 288 then ⟨-780132812823,-18488923589604,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-520088541882,-17490295267672,-1523222419808,0,111447544689,0,304707853863,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-520088541882,-17490295267672,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-260044270941,-16881984777069,-910507638042,0,120734840080,0,304707853863,0,0,[],[]⟩)
 else (if j < 294 then ⟨-260044270941,-16807686413943,0,0,111447544689,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-408640997193,-17216327411136,-631536086571,18574590781,111447544689,0,180628966592,716731717533,0,[(10,124078887271)],[]⟩
 else ⟨0,-15786647224570,-307080151667,0,130022135470,0,304707853863,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-15638050498318,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨-148596726252,-16046691495511,-408640997193,18574590781,111447544689,0,130022135470,870129517923,111447544689,[(10,174685718393)],[]⟩)
 else (if j < 301 then ⟨0,-14630493310567,0,0,130022135470,0,165821481900,0,0,[(2,138886371963)],[]⟩
 else (if j < 302 then ⟨0,-14519045765878,0,0,111447544689,0,0,0,0,[],[]⟩
 else ⟨0,-14877055579887,-185745907815,18574590781,111447544689,0,132500237373,492677988077,111447544689,[(10,172207616490)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨7515879649805,0,-4667315876407,186799038257,101413395946,0,304707853863,0,0,[],[]⟩
 else ⟨2421197126599,0,0,18574590781,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨6207092136149,-13216558857457,-3228606334491,160007921954,144699931909,111447544689,307905156936,0,0,[],[]⟩
 else (if j < 344 then ⟨126590291020,-5338757602082,0,91766202980,0,111447544689,0,0,0,[],[]⟩
 else ⟨7656281802070,-9488242242521,-920675346471,11364747581,292362138552,111447544689,274387853841,0,0,[(2,30320000022)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨12714643594335,-27320119702614,0,18574590781,0,52396826933,0,0,0,[],[]⟩
 else ⟨7907963857213,-8666838115182,-661917260427,12410024556,292297829307,111447544689,130022135470,0,0,[(2,162275693837),(4,12410024556)],[]⟩)
 else (if j < 352 then ⟨11596995599112,-16914167257791,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else (if j < 353 then ⟨8169037076072,-7957152034144,-400586804589,12281406066,292426447797,111447544689,130022135470,0,0,[(4,174685718393)],[]⟩
 else ⟨11857039870053,-10815480383159,0,18574590781,0,111447544689,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨8429081347013,-7051342145239,-140542533648,12281406066,292426447797,111447544689,130022135470,0,0,[(4,182024616612)],[]⟩
 else ⟨12117084140994,-7052250550003,0,18574590781,0,111447544689,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6379855966792,73065260339,16925053762,287782800101,111447544689,130022135470,0,0,[(4,174685718393)],[]⟩
 else (if j < 392 then ⟨0,-4456749237585,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else ⟨6312564854017,0,-7447420001337,304707853863,0,0,998204802393,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨4868016178626,0,0,18574590781,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨7512609728880,-14718347166993,-4687496274537,187207778373,106057043641,0,660835472873,0,0,[],[]⟩
 else ⟨5248669136394,-4651369888596,0,27750391773,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨6363814065052,-12824754035198,-3018086253269,140417680841,164290173022,111447544689,538068395958,0,0,[],[]⟩
 else (if j < 404 then ⟨13441719500551,-23416326805163,0,18574590781,0,0,0,0,0,[],[]⟩
 else ⟨7382016034308,-9731203284100,-1295996810203,45647968552,162008539490,111447544689,304707853863,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨12714643594335,-14330524157554,0,18574590781,0,52396826933,0,0,0,[],[]⟩
 else ⟨7298391446293,-9955332513163,-1423882774078,88606575921,169533127089,111447544689,238962663518,0,0,[(3,65745190345)],[]⟩)
 else (if j < 412 then ⟨11596995599112,-10149334317007,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else (if j < 413 then ⟨8157810996021,-7895195942818,-414619404653,13684666073,283143666650,111447544689,484804805546,0,0,[],[]⟩
 else ⟨11857039870053,-6847740359636,0,18574590781,0,111447544689,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨8318093676865,-7231229981720,-279277121334,26154864835,278552989028,111447544689,524173993436,0,0,[(3,136392248259)],[]⟩
 else ⟨12117084140994,-4460520409197,0,18574590781,0,111447544689,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6231462808486,54084140930,7841022685,257158057340,111447544689,404439878345,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-2681064938615,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else ⟨6945122731273,-16489667102473,-6182304246827,225638119206,0,0,1293639296009,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-9319171708662,-72002550422277,0,2798674924198,0,0,0,0,0,[],[]⟩
 else ⟨9010271955862,-10230462927570,-2388279969659,0,144699931909,0,791403207793,0,0,[],[]⟩)
 else (if j < 460 then ⟨13181675229610,-20107677936845,0,18574590781,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨9270316226803,-9386573613614,-1803427074066,0,222069435897,0,918357964564,0,0,[],[]⟩
 else ⟨13441719500551,-11903025372461,0,18574590781,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨7919184142254,-9255652116074,-1191259221299,26819937978,231975037109,87288553229,1156691060554,0,0,[],[]⟩
 else ⟨13701763771492,-7670676954799,0,18574590781,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨7618867667216,-9012688410206,-1023287497925,48547048306,206303560436,111447544689,1008030642207,0,0,[],[]⟩
 else (if j < 472 then ⟨11596995599112,-6104787730866,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else ⟨7930578975832,-8149643923531,-698659429889,42088668596,203682041947,111447544689,944771744008,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨11857039870053,-4202580343955,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else ⟨8422139187242,-7044935806338,-213205936312,11463925835,238844215190,111447544689,812475465885,0,0,[(1,492033339710)],[]⟩)
 else (if j < 480 then ⟨12117084140994,-2609284594336,0,18574590781,0,111447544689,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6170157492259,16934959367,0,243954745727,111447544689,1126145777158,0,0,[(2,280701050825)],[]⟩
 else ⟨0,-1098544738837,0,0,18574590781,111447544689,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-11079454683051,-3508496923877,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨-839939435858,-46569956045390,0,1738770890097,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10235565369095,-2932931323674,0,0,0,304707853863,0,0,[],[]⟩
 else (if j < 520 then ⟨13330271955862,-10137334442138,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9391676055139,-2357365723471,0,0,0,304707853863,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨13573537401880,-6596770984812,0,2097353115,0,0,0,0,0,[],[]⟩
 else ⟨0,-8604278985129,-1781800123269,0,0,0,304707853863,0,0,[],[]⟩)
 else (if j < 528 then ⟨11730845510300,-2630856149777,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7883318852062,-1206234523066,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨11596995599112,-3567379011402,0,0,0,111447544689,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7162358718995,-630668922863,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨11857039870053,-2299402496830,0,0,0,111447544689,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6441398585928,-243109311574,0,0,0,304707853863,0,0,[],[]⟩
 else (if j < 540 then ⟨12117084140994,-1208802126757,0,0,0,111447544689,0,0,0,[],[]⟩
 else ⟨0,-5720438452861,-20214222196,0,0,0,304707853863,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-302769778714,0,0,0,111447544689,0,0,0,[],[]⟩
 else ⟨-5921234516893,-61818943730020,0,2373932775227,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10240667810620,-2966781431197,0,0,0,304707853863,0,0,[],[]⟩
 else (if j < 580 then ⟨11353423087572,-9931214415490,0,247106108536,0,0,0,0,0,[],[]⟩
 else ⟨0,-9396778496664,-2391215830995,0,0,0,304707853863,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨13442198201349,-3319901136524,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8552889182708,-1815650230792,0,0,0,304707853863,0,0,[],[]⟩)
 else (if j < 588 then ⟨12502645630183,-2950007612971,0,15957573160,150437826965,62271008724,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7821984356644,-1240084630589,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨12430613574889,-2392517854090,0,19835231132,183729799951,76713462365,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7101024223577,-664519030387,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨12158279990940,-2093499868474,0,38724126660,226444650526,98895872985,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6380064090510,-280258493137,0,0,0,304707853863,0,0,[],[]⟩
 else (if j < 600 then ⟨12658912287268,-745784541573,0,0,285568781424,87323489362,0,0,0,[],[]⟩
 else ⟨0,-5659103957443,-57363403759,0,0,0,304707853863,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-285060626564,0,0,246552587211,111447544689,0,0,0,[],[]⟩
 else ⟨13849505208923,-6998332009419,0,125442584925,0,0,0,0,0,[],[⟨1,2,122,253795655410⟩]⟩)
 else (if j < 641 then ⟨0,-9401880938189,-2425065938518,0,0,0,304707853863,0,0,[],[]⟩
 else (if j < 644 then ⟨14467665890878,-2691718417373,0,4574296410,0,0,0,0,0,[],[⟨1,2,122,186878542147⟩]⟩
 else ⟨0,-8557991624233,-1849500338315,0,0,0,304707853863,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨15004460549863,-1848159606806,0,0,0,0,0,0,0,[],[⟨1,2,122,194597008957⟩]⟩
 else ⟨0,-7760649861226,-1273934738113,0,0,0,304707853863,0,0,[],[]⟩)
 else (if j < 652 then ⟨13658067928822,-1837949487415,0,0,0,40055489699,0,0,0,[],[⟨2,1,286,133134712435⟩]⟩
 else (if j < 653 then ⟨0,-7039689728159,-698369137910,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨13736764040857,-1100327152106,0,0,0,46857328253,0,0,0,[],[⟨2,1,286,130413977013⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6318729595092,-317407674700,0,0,0,304707853863,0,0,[],[]⟩
 else ⟨13636616192450,-534280597958,0,0,0,61158583518,0,0,0,[],[⟨2,1,286,136854650306⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-94512585322,0,0,0,304707853863,0,0,[],[]⟩
 else (if j < 701 then ⟨0,90684476465,0,0,0,75615646941,0,0,0,[],[⟨2,1,286,112589598196⟩,⟨1,1,136,16726615830⟩]⟩
 else ⟨14613876509409,-3414008371194,0,0,0,0,0,0,0,[],[⟨1,2,156,192963755358⟩,⟨1,1,162,132593631397⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨14777846039676,-2722310212266,0,0,0,0,0,0,0,[],[⟨1,2,156,148769586025⟩,⟨1,1,162,191519190508⟩]⟩
 else ⟨14735805451258,-2172146636213,0,0,0,0,0,0,0,[],[⟨1,1,162,356590523660⟩]⟩)
 else (if j < 717 then ⟨14377464216516,-1480741130310,0,0,0,26296787996,0,0,0,[],[⟨1,1,162,328940241559⟩]⟩
 else (if j < 721 then ⟨14304268422949,-991747262214,0,0,395658824287,0,0,0,0,[],[]⟩
 else ⟨0,-284899528811,0,0,329812818825,30667247709,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-4258648771391,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨13940531653359,-3821029486561,0,18213511811,0,0,0,0,0,[],[⟨1,2,186,422988150386⟩]⟩
 else ⟨13992508642397,-3560695889829,0,0,0,0,0,0,0,[],[⟨1,2,186,502135994049⟩]⟩))
 else (if j < 777 then ⟨14114793283595,-3077265196617,0,0,0,0,0,0,0,[],[⟨1,2,186,518904402079⟩]⟩
 else (if j < 781 then ⟨14337688372973,-2564970243421,0,19590241113,0,0,0,0,0,[],[⟨1,2,186,499314160966⟩]⟩
 else ⟨0,-1108590046840,0,2551220762,0,0,0,0,0,[],[⟨1,2,186,421944656978⟩]⟩))))))))

def p36_front2 : Book := ⟨36,true,false,90751562355659,-166104637300717,50749682315844,1063072977590,-1803907000501,1943583925597501,111447544689,18574590781,⟨281,13,9,1,0,3,0,70⟩,p36_front2Rates⟩
def p36_front2Root : AcrossRates := ⟨11272359906,2254471981,81160991321,3093297610298,-9506559761631,9623792304650,3,30⟩
def p36_front2Ext : FrontRates := ⟨120000000000,9506559761631,0,31094217984848⟩

theorem p36_front2_upper : weightedUpper p36_front2 = -73019614039878 := by decide +kernel

theorem p36_front2_private : PrivOK p36_front2 := by
  have a : groups.all (fun p => (p36_front2.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front2Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front2Test0 : p36_front2Keys0.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front2Test2 : p36_front2Keys2.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front2Test4 : p36_front2Keys4.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front2Test6 : p36_front2Keys6.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front2Test8 : p36_front2Keys8.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front2Test10 : p36_front2Keys10.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front2Test12 : p36_front2Keys12.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front2Test14 : p36_front2Keys14.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front2Test16 : p36_front2Keys16.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front2Test18 : p36_front2Keys18.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front2Test20 : p36_front2Keys20.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front2Test22 : p36_front2Keys22.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front2Test24 : p36_front2Keys24.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front2Test26 : p36_front2Keys26.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front2Test28 : p36_front2Keys28.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front2Test30 : p36_front2Keys30.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front2Test32 : p36_front2Keys32.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front2Test34 : p36_front2Keys34.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front2Test36 : p36_front2Keys36.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front2Test38 : p36_front2Keys38.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front2Test40 : p36_front2Keys40.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front2Test42 : p36_front2Keys42.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front2Test44 : p36_front2Keys44.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front2Test46 : p36_front2Keys46.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front2Test48 : p36_front2Keys48.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front2Test50 : p36_front2Keys50.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front2Test52 : p36_front2Keys52.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front2Test54 : p36_front2Keys54.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front2Test56 : p36_front2Keys56.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front2Test58 : p36_front2Keys58.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front2Test60 : p36_front2Keys60.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front2Test62 : p36_front2Keys62.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front2Test64 : p36_front2Keys64.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front2Test66 : p36_front2Keys66.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front2Test68 : p36_front2Keys68.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front2Test70 : p36_front2Keys70.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front2Test72 : p36_front2Keys72.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front2Test74 : p36_front2Keys74.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front2Test76 : p36_front2Keys76.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front2Test78 : p36_front2Keys78.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front2Test80 : p36_front2Keys80.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front2Test82 : p36_front2Keys82.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front2Test84 : p36_front2Keys84.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front2Test86 : p36_front2Keys86.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front2Test88 : p36_front2Keys88.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front2Test90 : p36_front2Keys90.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front2Test92 : p36_front2Keys92.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front2Test94 : p36_front2Keys94.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front2Test96 : p36_front2Keys96.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front2Test98 : p36_front2Keys98.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front2Test100 : p36_front2Keys100.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front2Test102 : p36_front2Keys102.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front2Test104 : p36_front2Keys104.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front2Test106 : p36_front2Keys106.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front2Test108 : p36_front2Keys108.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front2Test110 : p36_front2Keys110.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front2Test112 : p36_front2Keys112.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front2Test114 : p36_front2Keys114.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front2Test116 : p36_front2Keys116.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front2Test118 : p36_front2Keys118.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front2Test120 : p36_front2Keys120.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front2Test122 : p36_front2Keys122.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front2Test124 : p36_front2Keys124.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front2Test126 : p36_front2Keys126.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front2Test128 : p36_front2Keys128.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front2Test130 : p36_front2Keys130.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front2Test132 : p36_front2Keys132.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front2Test134 : p36_front2Keys134.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front2Test136 : p36_front2Keys136.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front2Test138 : p36_front2Keys138.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front2Test140 : p36_front2Keys140.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front2Test142 : p36_front2Keys142.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front2Test144 : p36_front2Keys144.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front2Test146 : p36_front2Keys146.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front2Test148 : p36_front2Keys148.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front2Test150 : p36_front2Keys150.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front2Test152 : p36_front2Keys152.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front2Test154 : p36_front2Keys154.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front2Test156 : p36_front2Keys156.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front2Test158 : p36_front2Keys158.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel
private def p36_front2Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front2Test160 : p36_front2Keys160.all (frontier36Test p36_front2 p36_front2Root p36_front2Ext) = true := by decide +kernel

theorem p36_front2_checked : Frontier36Checked p36_front2 p36_front2Root p36_front2Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front2Keys0 ++ p36_front2Keys2 ++ p36_front2Keys4 ++ p36_front2Keys6 ++ p36_front2Keys8 ++ p36_front2Keys10 ++ p36_front2Keys12 ++ p36_front2Keys14 ++ p36_front2Keys16 ++ p36_front2Keys18 ++ p36_front2Keys20 ++ p36_front2Keys22 ++ p36_front2Keys24 ++ p36_front2Keys26 ++ p36_front2Keys28 ++ p36_front2Keys30 ++ p36_front2Keys32 ++ p36_front2Keys34 ++ p36_front2Keys36 ++ p36_front2Keys38 ++ p36_front2Keys40 ++ p36_front2Keys42 ++ p36_front2Keys44 ++ p36_front2Keys46 ++ p36_front2Keys48 ++ p36_front2Keys50 ++ p36_front2Keys52 ++ p36_front2Keys54 ++ p36_front2Keys56 ++ p36_front2Keys58 ++ p36_front2Keys60 ++ p36_front2Keys62 ++ p36_front2Keys64 ++ p36_front2Keys66 ++ p36_front2Keys68 ++ p36_front2Keys70 ++ p36_front2Keys72 ++ p36_front2Keys74 ++ p36_front2Keys76 ++ p36_front2Keys78 ++ p36_front2Keys80 ++ p36_front2Keys82 ++ p36_front2Keys84 ++ p36_front2Keys86 ++ p36_front2Keys88 ++ p36_front2Keys90 ++ p36_front2Keys92 ++ p36_front2Keys94 ++ p36_front2Keys96 ++ p36_front2Keys98 ++ p36_front2Keys100 ++ p36_front2Keys102 ++ p36_front2Keys104 ++ p36_front2Keys106 ++ p36_front2Keys108 ++ p36_front2Keys110 ++ p36_front2Keys112 ++ p36_front2Keys114 ++ p36_front2Keys116 ++ p36_front2Keys118 ++ p36_front2Keys120 ++ p36_front2Keys122 ++ p36_front2Keys124 ++ p36_front2Keys126 ++ p36_front2Keys128 ++ p36_front2Keys130 ++ p36_front2Keys132 ++ p36_front2Keys134 ++ p36_front2Keys136 ++ p36_front2Keys138 ++ p36_front2Keys140 ++ p36_front2Keys142 ++ p36_front2Keys144 ++ p36_front2Keys146 ++ p36_front2Keys148 ++ p36_front2Keys150 ++ p36_front2Keys152 ++ p36_front2Keys154 ++ p36_front2Keys156 ++ p36_front2Keys158 ++ p36_front2Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front2Test0, p36_front2Test2, p36_front2Test4, p36_front2Test6, p36_front2Test8, p36_front2Test10, p36_front2Test12, p36_front2Test14, p36_front2Test16, p36_front2Test18, p36_front2Test20, p36_front2Test22, p36_front2Test24, p36_front2Test26, p36_front2Test28, p36_front2Test30, p36_front2Test32, p36_front2Test34, p36_front2Test36, p36_front2Test38, p36_front2Test40, p36_front2Test42, p36_front2Test44, p36_front2Test46, p36_front2Test48, p36_front2Test50, p36_front2Test52, p36_front2Test54, p36_front2Test56, p36_front2Test58, p36_front2Test60, p36_front2Test62, p36_front2Test64, p36_front2Test66, p36_front2Test68, p36_front2Test70, p36_front2Test72, p36_front2Test74, p36_front2Test76, p36_front2Test78, p36_front2Test80, p36_front2Test82, p36_front2Test84, p36_front2Test86, p36_front2Test88, p36_front2Test90, p36_front2Test92, p36_front2Test94, p36_front2Test96, p36_front2Test98, p36_front2Test100, p36_front2Test102, p36_front2Test104, p36_front2Test106, p36_front2Test108, p36_front2Test110, p36_front2Test112, p36_front2Test114, p36_front2Test116, p36_front2Test118, p36_front2Test120, p36_front2Test122, p36_front2Test124, p36_front2Test126, p36_front2Test128, p36_front2Test130, p36_front2Test132, p36_front2Test134, p36_front2Test136, p36_front2Test138, p36_front2Test140, p36_front2Test142, p36_front2Test144, p36_front2Test146, p36_front2Test148, p36_front2Test150, p36_front2Test152, p36_front2Test154, p36_front2Test156, p36_front2Test158, p36_front2Test160]

end Erdos151.Order67.Master
