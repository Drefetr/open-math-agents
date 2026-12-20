import order67_lean.master.CleanCheck

/-! Integer prices for H = 34 at 54 ≤ E ≤ 82. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-27672696016,0,4441109818,0,31793335398,0,0,[(10,14735254381)],[]⟩
 else ⟨0,0,0,0,12731535520,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,7978204822,5373936340,0,13352141162,0,11444692425,[],[]⟩
 else (if j < 57 then ⟨0,0,-54376978341,3665753010,4441109818,0,38402493220,0,0,[],[]⟩
 else ⟨-1014242024821,0,0,0,4441109818,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-37637230085,0,-35208493071,8828625897,4523515266,0,13555008168,6803368597,11444692425,[],[]⟩
 else ⟨0,-1588038637061,-43629105661,0,4441109818,0,18263390073,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-1127862334782,0,0,4441109818,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-427233460261,-16267351819,8133675909,5218465253,0,13352141162,0,11444692425,[(9,103647391)],[]⟩
 else ⟨-19879478665,0,-81081260666,5498629515,4441109818,0,44765280085,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-450493077065,0,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-46519449720,0,-61912775396,8828625897,4523515266,0,15638336485,6803368597,0,[],[]⟩)
 else (if j < 117 then ⟨-10997259030,-1572924950992,-70333387986,5498629515,4441109818,0,27750212071,0,0,[],[]⟩
 else (if j < 118 then ⟨-7331506020,-1007274958071,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-37637230085,-482996701083,-49921134019,8828625897,4523515266,0,13352141162,3236873402,11444692425,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-806555204398,-59585515305,0,4441109818,0,18473115567,0,0,[(8,19196423412)],[]⟩
 else ⟨0,-564113387026,0,0,4441109818,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-422383296725,-33571177551,8392794388,4866107266,0,13352141162,1453376753,11351452916,[(9,258243046)],[]⟩
 else (if j < 169 then ⟨-50299142907,0,-107785542991,8133675909,4441109818,0,55428681004,0,0,[],[]⟩
 else ⟨-262576761147,0,0,0,4441109818,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-51415459945,0,-83634295958,8330349720,4523515266,0,18286342329,4810263892,0,[],[]⟩
 else ⟨-31790593253,-403696372511,-97037670310,5727093404,4441109818,0,46699776582,0,0,[],[]⟩)
 else (if j < 174 then ⟨-23545231675,-854260130051,0,0,4441109818,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-46519449720,-638983533409,-76625416344,8828625897,4523515266,0,13352141162,3236873402,11444692425,[],[]⟩
 else ⟨-21994518060,-854635012282,-86289797630,5498629515,4441109818,0,28929592313,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-14663012040,-500153945661,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-37637230085,-442249178723,-64633774966,8828625897,4523515266,0,13824029876,1371220357,11444692425,[],[]⟩)
 else (if j < 181 then ⟨0,-545920909848,-75541924949,0,4441109818,0,18724786159,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-376197071107,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨0,-421906707961,-53466188069,8911031345,4441109818,0,13352141162,0,11444692425,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-76006872880,0,-134489825316,8133675909,4441109818,0,60229973432,0,0,[],[]⟩
 else ⟨-168618603188,0,0,0,4441109818,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-75384988531,0,-106817129300,7978204822,4441109818,0,22715661381,3731306091,0,[],[]⟩
 else (if j < 229 then ⟨-59464897531,-437860503043,-123741952635,6259939705,4441109818,0,50855619087,0,0,[],[]⟩
 else ⟨-39758957330,-668817850721,0,0,4441109818,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-67746537593,-758218552086,-98346936905,8330349720,4441109818,0,13352141162,1573390489,0,[],[]⟩
 else ⟨-56669043120,-867626222266,-112994079955,7822733735,4441109818,0,35374460232,0,0,[],[]⟩)
 else (if j < 234 then ⟨-30876737695,-419980778641,0,0,4441109818,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-62348407705,-473239703996,-92162111772,8911031345,4441109818,0,13352141162,161419368547,11444692425,[],[]⟩
 else ⟨-47000128240,-655444222364,-102246207274,7667262648,4441109818,0,36154078742,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-21994518060,-331113608191,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-53466188069,-443064362688,-80170470394,8911031345,4441109818,0,13352141162,52310224038,11444692425,[],[]⟩)
 else (if j < 241 then ⟨0,-415463945577,-91498334593,0,4441109818,0,19032383550,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-282238913148,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨0,-413591629152,-68546829679,8454127832,4875309439,0,13352141162,0,11421988533,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-100837815184,0,-161194107641,7914478992,4441109818,0,64148326824,0,0,[],[]⟩
 else ⟨-112243708412,0,0,0,4441109818,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-97934909665,-532080477000,-153957870922,8911031345,4441109818,0,62866240816,0,0,[],[]⟩
 else (if j < 288 then ⟨-60132868683,-434307377287,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-82084510536,-806872775955,-139698362280,7749668096,4441109818,0,36239035553,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-51085838152,-317600823762,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-72707858212,-626919105368,-128950489599,7667262648,4441109818,0,37335303294,0,0,[],[]⟩)
 else (if j < 294 then ⟨-42038807621,-272667285567,0,0,4441109818,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-80170470394,-472736400792,-106874752719,8911031345,4441109818,0,17149785037,0,11444692425,[],[]⟩
 else ⟨-63038943333,-530792631132,-118202616918,7511791561,4441109818,0,38212374118,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-32991777089,-245677001203,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨-69778341145,-437024724232,-96482623470,8659379743,4441109818,0,13749792077,1642015288,11193040823,[],[]⟩)
 else (if j < 301 then ⟨0,-460622152277,-107454744238,7356320474,4441109818,0,41485841709,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-225864018373,0,0,4441109818,0,0,0,0,[],[]⟩
 else ⟨0,-396576343225,-79782048222,7356320474,5995820689,0,13352141162,11304873272,11444692425,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨74635790897,0,-206395005126,13352141162,0,4441109818,79335778772,0,0,[],[]⟩
 else ⟨57447602039,0,0,1907448737,0,4441109818,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨83518010532,-415758756491,-196644386248,13352141162,0,4441109818,68331245142,0,0,[],[]⟩
 else (if j < 344 then ⟨175075549932,-625141273246,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨92400230167,-396778217466,-186893767371,13352141162,0,4441109818,57768838667,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨183957769567,-290021868838,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨101282449802,-377797678441,-177143148493,13352141162,0,4441109818,48047958808,0,0,[],[]⟩)
 else (if j < 352 then ⟨192839989202,-166003529567,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else (if j < 353 then ⟨110164669438,-358817139417,-167392529616,13352141162,0,4441109818,38580815489,0,0,[(3,904274950),(10,2221845009)],[]⟩
 else ⟨201722208837,-99553250113,0,1907448737,0,4441109818,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨140136486324,-280075699150,-136552313487,10715941506,919200152,4441109818,24925923208,0,0,[(10,2572545468)],[]⟩
 else ⟨210604428473,-56130194587,0,1907448737,0,4441109818,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-174421283019,-101915408521,6423493951,0,4441109818,13352141162,0,0,[(10,4259792038)],[]⟩
 else (if j < 392 then ⟨0,-24220751024,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨58475762894,0,-233053879667,13352141162,0,4441109818,105056210621,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-215382204963,0,0,47584387145,0,4441109818,0,0,0,[],[]⟩
 else (if j < 397 then ⟨74635790897,-426200131313,-223303260789,13352141162,0,4180585653,90213977325,0,0,[],[]⟩
 else ⟨166193330297,-652716529525,0,1907448737,0,4180585653,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨83518010532,-407608270006,-213552641912,13352141162,0,4374924512,75173793429,0,0,[],[]⟩
 else (if j < 404 then ⟨174016585049,-324112609266,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨92400230167,-388760101592,-203802023034,13352141162,0,4441109818,60755658820,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨183957769567,-202807502459,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨101282449802,-392614183426,-194051404157,13352141162,0,4441109818,40944586876,0,0,[],[]⟩)
 else (if j < 412 then ⟨192839989202,-131597339600,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else (if j < 413 then ⟨131072635552,-298529108256,-163392819164,10738645398,2613495764,4441109818,40058551806,0,0,[(10,2558923133)],[]⟩
 else ⟨201722208837,-85318354030,0,1907448737,0,4441109818,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨171549535538,-221401210770,-128619690846,6423493951,6928647212,4441109818,28696046332,0,0,[(10,4259792038)],[]⟩
 else ⟨210604428473,-51504957106,0,1907448737,0,4441109818,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-195205051608,-117871818165,5573072876,7779068286,4441109818,18401330159,0,0,[(10,4205510060)],[]⟩
 else (if j < 452 then ⟨0,-24814753692,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨65753571262,-1513888995963,-249962135330,13352141162,0,3066706735,13352141162,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨157311110662,-575862645426,0,1907448737,0,3066706735,0,0,0,[],[]⟩
 else ⟨74635790897,-832910383523,-240211516452,13352141162,0,3261045594,13352141162,0,0,[],[]⟩)
 else (if j < 460 then ⟨166193330297,-290892486415,0,1907448737,0,3261045594,0,0,0,[],[]⟩
 else (if j < 461 then ⟨67746404702,-401746118332,-230460897575,13352141162,0,4441109818,74165457073,0,0,[],[]⟩
 else ⟨159303944102,-201013594499,0,1907448737,0,4441109818,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨79738046080,-381780787170,-220710278697,13352141162,0,4441109818,54319216807,0,0,[],[]⟩
 else ⟨171295585480,-146538135182,0,1907448737,0,4441109818,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨112456022435,-309945609249,-190233324842,10761349290,2590791872,4441109818,49566836890,0,0,[(10,2545300798)],[]⟩
 else (if j < 472 then ⟨182935838560,-105011135235,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨154639644942,-234703263027,-158707119360,6987351649,6364789513,4441109818,46393964504,0,0,[(10,3921477419)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨191818058195,-72527039761,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else ⟨163521864577,-200613096090,-144576100490,5573072876,7779068286,4441109818,36558852111,0,0,[(10,4205510060)],[]⟩)
 else (if j < 480 then ⟨200700277830,-46786337385,0,1907448737,0,4441109818,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-183425188322,-135529069959,5366098330,7986042833,4441109818,30823110370,0,0,[(9,3943529402)],[]⟩
 else ⟨0,-13226700429,0,944764316,962684421,4441109818,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-133326070060,-225019746218,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨36093155358,-511892779505,0,17059693150,0,2147166676,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-114345531035,-214271873538,0,0,0,13352141162,0,0,[],[]⟩
 else (if j < 520 then ⟨181452920197,-143580189720,0,0,0,2341505535,0,0,0,[],[]⟩
 else ⟨0,-97423126715,-203524000857,0,0,0,13352141162,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨148760288065,-101757721659,0,0,0,4441109818,0,0,0,[],[]⟩
 else ⟨0,-80648761083,-192776128176,0,0,0,13352141162,0,0,[],[]⟩)
 else (if j < 528 then ⟨159197218571,-78893491284,0,0,0,4441109818,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-69841172606,-182028255496,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨169634149078,-56976498509,0,0,0,4441109818,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-59591746586,-171280382815,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨180071079584,-38339523524,0,0,0,4441109818,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-50709526951,-160532510134,0,0,0,13352141162,0,0,[],[]⟩
 else (if j < 540 then ⟨137932720100,-15180648411,0,0,0,4441109818,0,0,0,[],[]⟩
 else ⟨0,-41827307316,-149784637454,0,0,0,13352141162,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-6532269875,0,0,0,4441109818,0,0,0,[],[]⟩
 else ⟨100214951028,-315849232258,0,9044468692,0,1227626617,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-105463311400,-230228283182,0,0,0,13352141162,0,0,[],[]⟩
 else (if j < 580 then ⟨181452920197,-78816652495,0,0,0,1416746654,0,0,0,[],[]⟩
 else ⟨0,-88540907079,-219480410501,0,0,0,13352141162,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨177062985097,-61894248174,0,0,0,2445814006,0,0,0,[],[]⟩
 else ⟨0,-73656070081,-208732537821,0,0,0,13352141162,0,0,[],[]⟩)
 else (if j < 588 then ⟨142929866753,-67367400867,0,741035705,0,4441109818,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-63406644061,-197984665140,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨153366797259,-46410802453,0,388677718,0,4441109818,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-54524424426,-187236792459,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨163803727766,-27877765521,0,0,115840131,4441109818,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-45642204791,-176488919779,0,0,0,13352141162,0,0,[],[]⟩
 else (if j < 600 then ⟨172685947401,-18995545886,0,0,1084339228,4441109818,0,0,0,[],[]⟩
 else ⟨0,-36759985156,-165741047098,0,0,0,13352141162,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-10113326251,0,0,1810713551,4441109818,0,0,0,[],[]⟩
 else ⟨211496626651,-96356725397,0,0,0,868727108,0,0,0,[],[⟨1,2,122,5984088920⟩]⟩)
 else (if j < 641 then ⟨0,-79658687444,-235436820146,0,0,0,13352141162,0,0,[],[]⟩
 else (if j < 644 then ⟨219315603873,-69736692562,0,0,0,967020800,0,0,0,[],[⟨1,2,122,5550761405⟩]⟩
 else ⟨0,-67221541536,-224688947465,0,0,0,13352141162,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨207787196181,-52834620882,0,0,0,891103134,0,0,0,[],[⟨2,1,286,2856612238⟩]⟩
 else ⟨0,-58339321901,-213941074784,0,0,0,13352141162,0,0,[],[]⟩)
 else (if j < 652 then ⟨140344272130,-39625965661,0,0,0,4441109818,0,0,0,[],[⟨2,1,286,1081608896⟩]⟩
 else (if j < 653 then ⟨0,-49457102266,-203193202104,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨153747794592,-47674313279,0,0,0,4441109818,0,0,0,[],[⟨2,1,286,2588709839⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-40574882631,-192445329423,0,0,0,13352141162,0,0,[],[]⟩
 else ⟨162262565925,-36733019438,0,0,0,4441109818,0,0,0,[],[⟨2,1,286,2466227071⟩]⟩)
 else (if j < 661 then ⟨0,-31692662996,-181697456742,0,0,0,13352141162,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-22717773429,0,0,0,4441109818,0,0,0,[],[⟨2,1,286,2010046171⟩]⟩
 else ⟨197608251153,-98825389683,0,0,0,251651602,0,0,0,[],[⟨1,2,156,944186902⟩,⟨1,1,162,8686700464⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨207226862068,-79389976562,0,0,0,251651602,0,0,0,[],[⟨1,2,156,1331669466⟩,⟨1,1,162,8115120080⟩]⟩
 else ⟨221308234323,-39625965661,0,0,0,0,0,0,0,[],[⟨1,1,162,6604327610⟩]⟩)
 else (if j < 717 then ⟨151473992221,-58477563723,0,0,2012670262,3548418104,0,0,0,[],[⟨1,1,162,5407847435⟩]⟩
 else (if j < 721 then ⟨118768131635,-37900074961,0,0,1878302471,4009057937,0,0,0,[],[⟨1,1,162,3602909104⟩]⟩
 else ⟨0,-35066581653,0,0,4166905295,4441109818,0,0,0,[],[⟨1,2,156,882254400⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨160311747789,-159421028449,0,460868247,0,0,0,0,0,[],[⟨1,2,186,14836019052⟩]⟩
 else (if j < 769 then ⟨174081457361,-129294767687,0,0,0,0,0,0,0,[],[⟨1,2,186,14235747072⟩]⟩
 else ⟨184539722926,-106132860051,0,0,0,0,0,0,0,[],[⟨1,2,186,13447724107⟩]⟩))
 else (if j < 777 then ⟨194505460150,-86812037185,0,0,0,0,0,0,0,[],[⟨1,2,186,12905965312⟩]⟩
 else (if j < 781 then ⟨156766675156,-46078268224,0,0,0,0,0,0,0,[],[⟨1,2,186,10171785618⟩]⟩
 else ⟨0,-40975334475,0,0,0,2244340910,0,0,0,[],[⟨1,2,186,7738324671⟩]⟩))))))))

def p34_clean54 : Book := ⟨34,true,false,370836067048,-1731488830701,613477572417,-27672696016,4371428571,32929900316421,4441109818,1907448737,⟨171,16,7,1,0,3,0,27⟩,p34_clean54Rates⟩
def p34_clean54Root : AcrossRates := ⟨0,4792793535,95855870690,-38342348276,-164903150920,270344608679,1,82⟩

theorem p34_clean54_upper : weightedUpper p34_clean54 = -22395150778 := by decide +kernel

theorem p34_clean54_private : PrivOK p34_clean54 := by
  have a : groups.all (fun p => (p34_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_clean54Test0 : p34_clean54Keys0.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_clean54Test2 : p34_clean54Keys2.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_clean54Test4 : p34_clean54Keys4.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_clean54Test6 : p34_clean54Keys6.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_clean54Test8 : p34_clean54Keys8.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_clean54Test10 : p34_clean54Keys10.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_clean54Test12 : p34_clean54Keys12.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_clean54Test14 : p34_clean54Keys14.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_clean54Test16 : p34_clean54Keys16.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_clean54Test18 : p34_clean54Keys18.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_clean54Test20 : p34_clean54Keys20.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_clean54Test22 : p34_clean54Keys22.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_clean54Test24 : p34_clean54Keys24.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_clean54Test26 : p34_clean54Keys26.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_clean54Test28 : p34_clean54Keys28.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_clean54Test30 : p34_clean54Keys30.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_clean54Test32 : p34_clean54Keys32.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_clean54Test34 : p34_clean54Keys34.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_clean54Test36 : p34_clean54Keys36.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_clean54Test38 : p34_clean54Keys38.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_clean54Test40 : p34_clean54Keys40.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_clean54Test42 : p34_clean54Keys42.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_clean54Test44 : p34_clean54Keys44.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_clean54Test46 : p34_clean54Keys46.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_clean54Test48 : p34_clean54Keys48.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_clean54Test50 : p34_clean54Keys50.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_clean54Test52 : p34_clean54Keys52.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_clean54Test54 : p34_clean54Keys54.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_clean54Test56 : p34_clean54Keys56.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_clean54Test58 : p34_clean54Keys58.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_clean54Test60 : p34_clean54Keys60.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_clean54Test62 : p34_clean54Keys62.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_clean54Test64 : p34_clean54Keys64.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_clean54Test66 : p34_clean54Keys66.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_clean54Test68 : p34_clean54Keys68.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_clean54Test70 : p34_clean54Keys70.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_clean54Test72 : p34_clean54Keys72.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_clean54Test74 : p34_clean54Keys74.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_clean54Test76 : p34_clean54Keys76.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_clean54Test78 : p34_clean54Keys78.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_clean54Test80 : p34_clean54Keys80.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_clean54Test82 : p34_clean54Keys82.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_clean54Test84 : p34_clean54Keys84.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_clean54Test86 : p34_clean54Keys86.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_clean54Test88 : p34_clean54Keys88.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_clean54Test90 : p34_clean54Keys90.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_clean54Test92 : p34_clean54Keys92.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_clean54Test94 : p34_clean54Keys94.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_clean54Test96 : p34_clean54Keys96.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_clean54Test98 : p34_clean54Keys98.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_clean54Test100 : p34_clean54Keys100.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_clean54Test102 : p34_clean54Keys102.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_clean54Test104 : p34_clean54Keys104.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_clean54Test106 : p34_clean54Keys106.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_clean54Test108 : p34_clean54Keys108.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_clean54Test110 : p34_clean54Keys110.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_clean54Test112 : p34_clean54Keys112.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_clean54Test114 : p34_clean54Keys114.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_clean54Test116 : p34_clean54Keys116.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_clean54Test118 : p34_clean54Keys118.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_clean54Test120 : p34_clean54Keys120.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_clean54Test122 : p34_clean54Keys122.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_clean54Test124 : p34_clean54Keys124.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_clean54Test126 : p34_clean54Keys126.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_clean54Test128 : p34_clean54Keys128.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_clean54Test130 : p34_clean54Keys130.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_clean54Test132 : p34_clean54Keys132.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_clean54Test134 : p34_clean54Keys134.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_clean54Test136 : p34_clean54Keys136.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_clean54Test138 : p34_clean54Keys138.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_clean54Test140 : p34_clean54Keys140.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_clean54Test142 : p34_clean54Keys142.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_clean54Test144 : p34_clean54Keys144.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_clean54Test146 : p34_clean54Keys146.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_clean54Test148 : p34_clean54Keys148.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_clean54Test150 : p34_clean54Keys150.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_clean54Test152 : p34_clean54Keys152.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_clean54Test154 : p34_clean54Keys154.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_clean54Test156 : p34_clean54Keys156.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_clean54Test158 : p34_clean54Keys158.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel
private def p34_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_clean54Test160 : p34_clean54Keys160.all (cleanTest p34_clean54 p34_clean54Root) = true := by decide +kernel

theorem p34_clean54_checked : CleanChecked p34_clean54 p34_clean54Root := by
  apply clean_of_test
  rw [show groups = p34_clean54Keys0 ++ p34_clean54Keys2 ++ p34_clean54Keys4 ++ p34_clean54Keys6 ++ p34_clean54Keys8 ++ p34_clean54Keys10 ++ p34_clean54Keys12 ++ p34_clean54Keys14 ++ p34_clean54Keys16 ++ p34_clean54Keys18 ++ p34_clean54Keys20 ++ p34_clean54Keys22 ++ p34_clean54Keys24 ++ p34_clean54Keys26 ++ p34_clean54Keys28 ++ p34_clean54Keys30 ++ p34_clean54Keys32 ++ p34_clean54Keys34 ++ p34_clean54Keys36 ++ p34_clean54Keys38 ++ p34_clean54Keys40 ++ p34_clean54Keys42 ++ p34_clean54Keys44 ++ p34_clean54Keys46 ++ p34_clean54Keys48 ++ p34_clean54Keys50 ++ p34_clean54Keys52 ++ p34_clean54Keys54 ++ p34_clean54Keys56 ++ p34_clean54Keys58 ++ p34_clean54Keys60 ++ p34_clean54Keys62 ++ p34_clean54Keys64 ++ p34_clean54Keys66 ++ p34_clean54Keys68 ++ p34_clean54Keys70 ++ p34_clean54Keys72 ++ p34_clean54Keys74 ++ p34_clean54Keys76 ++ p34_clean54Keys78 ++ p34_clean54Keys80 ++ p34_clean54Keys82 ++ p34_clean54Keys84 ++ p34_clean54Keys86 ++ p34_clean54Keys88 ++ p34_clean54Keys90 ++ p34_clean54Keys92 ++ p34_clean54Keys94 ++ p34_clean54Keys96 ++ p34_clean54Keys98 ++ p34_clean54Keys100 ++ p34_clean54Keys102 ++ p34_clean54Keys104 ++ p34_clean54Keys106 ++ p34_clean54Keys108 ++ p34_clean54Keys110 ++ p34_clean54Keys112 ++ p34_clean54Keys114 ++ p34_clean54Keys116 ++ p34_clean54Keys118 ++ p34_clean54Keys120 ++ p34_clean54Keys122 ++ p34_clean54Keys124 ++ p34_clean54Keys126 ++ p34_clean54Keys128 ++ p34_clean54Keys130 ++ p34_clean54Keys132 ++ p34_clean54Keys134 ++ p34_clean54Keys136 ++ p34_clean54Keys138 ++ p34_clean54Keys140 ++ p34_clean54Keys142 ++ p34_clean54Keys144 ++ p34_clean54Keys146 ++ p34_clean54Keys148 ++ p34_clean54Keys150 ++ p34_clean54Keys152 ++ p34_clean54Keys154 ++ p34_clean54Keys156 ++ p34_clean54Keys158 ++ p34_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_clean54Test0, p34_clean54Test2, p34_clean54Test4, p34_clean54Test6, p34_clean54Test8, p34_clean54Test10, p34_clean54Test12, p34_clean54Test14, p34_clean54Test16, p34_clean54Test18, p34_clean54Test20, p34_clean54Test22, p34_clean54Test24, p34_clean54Test26, p34_clean54Test28, p34_clean54Test30, p34_clean54Test32, p34_clean54Test34, p34_clean54Test36, p34_clean54Test38, p34_clean54Test40, p34_clean54Test42, p34_clean54Test44, p34_clean54Test46, p34_clean54Test48, p34_clean54Test50, p34_clean54Test52, p34_clean54Test54, p34_clean54Test56, p34_clean54Test58, p34_clean54Test60, p34_clean54Test62, p34_clean54Test64, p34_clean54Test66, p34_clean54Test68, p34_clean54Test70, p34_clean54Test72, p34_clean54Test74, p34_clean54Test76, p34_clean54Test78, p34_clean54Test80, p34_clean54Test82, p34_clean54Test84, p34_clean54Test86, p34_clean54Test88, p34_clean54Test90, p34_clean54Test92, p34_clean54Test94, p34_clean54Test96, p34_clean54Test98, p34_clean54Test100, p34_clean54Test102, p34_clean54Test104, p34_clean54Test106, p34_clean54Test108, p34_clean54Test110, p34_clean54Test112, p34_clean54Test114, p34_clean54Test116, p34_clean54Test118, p34_clean54Test120, p34_clean54Test122, p34_clean54Test124, p34_clean54Test126, p34_clean54Test128, p34_clean54Test130, p34_clean54Test132, p34_clean54Test134, p34_clean54Test136, p34_clean54Test138, p34_clean54Test140, p34_clean54Test142, p34_clean54Test144, p34_clean54Test146, p34_clean54Test148, p34_clean54Test150, p34_clean54Test152, p34_clean54Test154, p34_clean54Test156, p34_clean54Test158, p34_clean54Test160]

end Erdos151.Order67.Master
