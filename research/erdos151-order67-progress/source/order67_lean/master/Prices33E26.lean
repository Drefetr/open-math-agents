import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 26 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_e26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,579363680,0,675924293,0,0,[(4,747744471)],[]⟩
 else ⟨0,0,0,0,3463204798,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,96560613,579363680,0,675924293,0,579363680,[(10,747744471)],[]⟩
 else (if j < 57 then ⟨0,0,-1158727359,0,579363680,0,675924293,0,0,[(8,844305084)],[]⟩
 else ⟨-337102068102,0,0,0,579363680,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-147151642,0,-1351848586,34081063,579363680,0,675924293,0,204486378,[(9,775736508)],[]⟩
 else ⟨0,-43692653016,0,0,579363680,0,675924293,0,0,[(3,747744471)],[]⟩)
 else (if j < 62 then ⟨0,-350194625096,0,0,579363680,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-45524314087,-193121227,95711610,579363680,0,675924293,0,574269659,[(9,783184376)],[]⟩
 else ⟨-1158727359,0,-2317454719,0,579363680,0,790439951,0,0,[(8,633228813)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-146768554263,0,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨-1931212266,0,-2703697172,96560613,579363680,0,1002571522,0,0,[(8,560808353)],[]⟩)
 else (if j < 117 then ⟨0,-46520215338,-1158727359,0,579363680,0,675924293,0,0,[(8,764868758)],[]⟩
 else (if j < 118 then ⟨-205183814,-307417375725,0,43753092,579363680,0,0,0,0,[],[]⟩
 else ⟨-205183814,-47311569396,-1544969813,43753092,579363680,0,675924293,0,262518551,[(8,798063341)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-43499073650,0,0,579363680,0,675924293,0,0,[(2,747744471)],[]⟩
 else ⟨0,-160854005277,0,0,579363680,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-44827691394,-386242453,92635319,579363680,0,675924293,0,555811912,[(8,831938832)],[]⟩
 else (if j < 169 then ⟨-2510575945,0,-3669303305,0,579363680,0,828611837,0,0,[(6,595056927)],[]⟩
 else ⟨-83324049650,0,0,0,579363680,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-3283060852,0,-4055545758,96560613,579363680,0,675924293,17263509843,0,[(7,2893498247)],[]⟩
 else ⟨-1207007666,-50256155236,-2369658337,0,581325336,0,675924293,0,0,[(6,747744471)],[]⟩)
 else (if j < 174 then ⟨-1207007666,-262636478651,0,0,579363680,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1979492572,-52372642105,-2896818399,96560613,579363680,0,959320502,0,579363680,[(7,577728206)],[]⟩
 else ⟨0,-46326635972,-1158727359,0,579363680,0,1423668764,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-140064419508,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨-424749048,-47631139337,-1738091039,65163708,579363680,0,675924293,0,390982246,[(7,799938213)],[]⟩)
 else (if j < 181 then ⟨0,-43305494284,0,0,579363680,0,1706237407,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-98402394683,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨0,-44271100417,-579363680,96560613,579363680,0,675924293,0,579363680,[(7,865414801)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-3862424531,0,-5021151891,0,579363680,0,1008698240,0,0,[(5,414970524)],[]⟩
 else ⟨-51601797344,0,0,0,579363680,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-3862424531,0,-5407394344,0,579363680,0,1388734715,0,0,[(7,434351251)],[]⟩
 else (if j < 229 then ⟨-2558856252,-53181429023,-3717583611,0,579363680,0,827042512,0,0,[(5,596626252)],[]⟩
 else ⟨-2558856252,-214801859670,0,0,579363680,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-3331341158,-55405950994,-4248666985,96560613,579363680,0,1291633606,0,0,[(6,424768083)],[]⟩
 else ⟨-1332536463,-50449685162,-2510575945,9656061,579363680,0,675924293,0,57936368,[(5,724056677),(9,23687794)],[]⟩)
 else (if j < 234 then ⟨-1255287973,-118019545767,0,0,579363680,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2027772879,-52361585305,-3089939625,96560613,579363680,0,675924293,12009385066,579363680,[(6,2601852187)],[]⟩
 else ⟨-57334736,-46186480968,-1351848586,0,579363680,0,1359512691,0,0,[(6,807994807)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-57334736,-84854523932,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨-724204600,-48310814461,-1931212266,96560613,579363680,0,675924293,2849006945,579363680,[(6,1235236935)],[]⟩)
 else (if j < 241 then ⟨0,-43111914918,-193121227,0,579363680,0,1297271960,0,0,[(6,936706184)],[]⟩
 else (if j < 242 then ⟨0,-67673036396,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨0,-44149475614,-776045210,91032213,579363680,0,675924293,0,546193279,[(6,935852663)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-5986758024,0,-7338606610,96560613,579363680,0,1423668764,0,579363680,[],[]⟩
 else ⟨-32568445960,0,0,0,579363680,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-4490068518,-58572805207,-5841917104,72420460,603503833,0,1223496431,0,434522760,[(4,287420043)],[]⟩
 else (if j < 288 then ⟨-3910704838,-164263543518,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨-2639323430,-53603486212,-3926798274,0,643737422,0,759949505,0,0,[(4,656037820),(8,7681440)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-2607136559,-94574543133,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨-1351848586,-50805558692,-2703697172,0,675924293,0,675924293,0,0,[(5,747744471)],[]⟩)
 else (if j < 294 then ⟨-1303568279,-70475830818,0,0,579363680,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-2076053186,-52350528505,-3283060852,96560613,579363680,0,854441497,2625346949,579363680,[(10,569227267)],[]⟩
 else ⟨-193121227,-47141030301,-1544969813,24140153,651784140,0,675924293,0,144840920,[(5,820889435)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-46397065412,-46175424168,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨-772484906,-48299757660,-2124333492,96560613,579363680,0,675924293,3449832380,579363680,[(10,747744471)],[]⟩)
 else (if j < 301 then ⟨0,-44248986816,-965606133,96560613,579363680,0,735283794,0,579363680,[(5,718555705)],[]⟩
 else (if j < 302 then ⟨0,-49632579031,0,0,579363680,0,0,0,0,[],[]⟩
 else ⟨0,-44248986816,-965606133,96560613,579363680,0,675924293,3305302506,579363680,[(10,747744471)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨19521938384,0,-19608756477,1087248328,336420435,579363680,1423668764,0,0,[],[]⟩
 else ⟨-10172098258,0,0,96560613,0,579363680,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨19943010190,-41713531209,-19056634554,1179455273,244213491,579363680,1423668764,0,0,[],[]⟩
 else (if j < 344 then ⟨25153015265,-201322705736,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨20776232942,-39177657669,-18304787953,1220143348,203525415,579363680,1285217302,0,0,[(4,138451462)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨26311742625,-97180663956,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨25160517540,-27996219878,-13535654561,816948694,606720070,579363680,675924293,0,0,[(4,461817297),(8,285927174)],[]⟩)
 else (if j < 352 then ⟨27470469984,-60356780829,0,96560613,0,579363680,0,0,0,[],[]⟩
 else (if j < 353 then ⟨25212446520,-27163425532,-13338884661,955298491,468370273,579363680,959923597,0,0,[(4,1048189372)],[]⟩
 else ⟨28629197343,-41048036515,0,96560613,0,579363680,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨29787924703,-16237538005,-8233745221,482573997,931207164,579363680,1141714031,0,0,[(4,281954732)],[]⟩
 else ⟨29787924703,-28999298982,0,96560613,0,579363680,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-12692801067,-6775028797,458170955,965497809,579363680,675924293,0,0,[(2,1038057128)],[]⟩
 else (if j < 392 then ⟨0,-20580564840,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨26332521312,0,-27265170286,1225671749,197997015,0,4715470713,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨7964844118,0,0,96560613,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨29828328307,-38575608533,-19794894188,933536794,490131970,0,1423668764,0,0,[],[]⟩
 else ⟨36524137754,-176873129204,0,96560613,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨20384415856,-39968582256,-18456597165,1100139411,323529353,579363680,2418723563,0,0,[],[]⟩
 else (if j < 404 then ⟨25153015265,-81950022509,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨23793640279,-30348704121,-14902531822,818827278,604841486,579363680,1850485083,0,0,[(4,657920825)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨26311742625,-52643853738,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨27000758028,-23331084410,-11388187092,551721679,834981255,579363680,1359650227,0,0,[(3,1412548045)],[]⟩)
 else (if j < 412 then ⟨27470469984,-37101358631,0,96560613,0,579363680,0,0,0,[],[]⟩
 else (if j < 413 then ⟨28422134879,-19133669866,-9620446902,486059306,931207164,579363680,1136645778,0,0,[(3,1398197654)],[]⟩
 else ⟨28629197343,-26545369891,0,96560613,0,579363680,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨29692415643,-15540138595,-8126877383,458170955,965497809,579363680,819399972,0,0,[(2,727209189)],[]⟩
 else ⟨29787924703,-19087348721,0,96560613,0,579363680,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-11915204637,-6453902208,404649857,1019018907,579363680,696068839,0,0,[(2,1454561435),(5,146178351)],[]⟩
 else (if j < 452 then ⟨0,-13429125783,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨26509131894,-47416826269,-27068764328,1179455273,244213491,0,3978409983,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨35172289168,-153029454628,0,96560613,0,0,0,0,0,[],[]⟩
 else ⟨33374304830,-28293089722,-15118546714,466149575,957519189,0,3738525133,0,0,[],[]⟩)
 else (if j < 460 then ⟨36331016527,-69642317573,0,96560613,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨29145897964,-27101909241,-14029697434,540741906,882926858,299399724,2177611148,0,0,[(2,564340010)],[]⟩
 else ⟨32099881750,-43206994474,0,96560613,0,289910909,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨27813207934,-24069407448,-12230294862,466149575,957519189,488263176,1313290781,0,0,[(2,1447438803)],[]⟩
 else ⟨26311742625,-30871895639,0,96560613,0,579363680,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨27194498060,-21546266208,-10799919075,455006364,965745415,579363680,869563464,0,0,[(2,1449681455)],[]⟩
 else (if j < 472 then ⟨27470469984,-23230792249,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨31359458058,-15031442269,-8443050842,285558434,1138110330,462941634,675924293,0,0,[(2,1025211072)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨28629197343,-16876925476,0,96560613,0,579363680,0,0,0,[],[]⟩
 else ⟨32869510018,-11927537544,-7284323482,317745305,1105923459,438938030,675924293,0,0,[(2,791411541)],[]⟩)
 else (if j < 480 then ⟨29787924703,-12007384249,0,96560613,0,579363680,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-11340985399,-6310462027,363961781,1059706983,579363680,885491007,0,0,[(2,690896177)],[]⟩
 else ⟨0,-6906819130,0,0,96560613,579363680,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-22064301811,-14429808866,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨-8657807218,-152338279924,0,5551182508,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-18786160486,-13271081506,0,0,0,1423668764,0,0,[],[]⟩
 else (if j < 520 then ⟨36866153006,-34279086078,0,5528400,0,0,0,0,0,[],[]⟩
 else ⟨0,-15508019161,-12112354147,0,0,0,1423668764,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨38024880365,-21737752307,0,5528400,0,0,0,0,0,[],[]⟩
 else ⟨0,-12540581305,-10953626787,0,0,0,1423668764,0,0,[],[]⟩)
 else (if j < 528 then ⟨26311742625,-17063523759,0,0,0,579363680,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-9779416896,-9794899428,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨25512193477,-12018194662,0,0,0,579363680,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7018252488,-8636172068,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨27836606681,-8928471685,0,0,0,579363680,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-4257088079,-7477444709,0,0,0,1423668764,0,0,[],[]⟩
 else (if j < 540 then ⟨28630400338,-5838748708,0,0,0,579363680,0,0,0,[],[]⟩
 else ⟨0,-1495923671,-6318717350,0,0,0,1423668764,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-3259232246,0,0,0,579363680,0,0,0,[],[]⟩
 else ⟨-16907207164,-176507116081,0,6558217348,244213491,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-18355356689,-13464202733,0,0,0,1423668764,0,0,[],[]⟩
 else (if j < 580 then ⟨32717589422,-27838186853,0,499958695,324358322,0,0,0,0,[],[]⟩
 else ⟨0,-15077215364,-12305475373,0,0,0,1423668764,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨37875986340,-13802490217,0,0,893332831,0,0,0,0,[],[]⟩
 else ⟨0,-11799074039,-11146748014,0,0,0,1423668764,0,0,[],[]⟩)
 else (if j < 588 then ⟨33370976496,-11868437277,0,0,1163718321,282519232,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-9288538572,-9988020654,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨32771991039,-10619643016,0,70437573,1137691061,358090666,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6565378380,-8829293295,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨35576063828,-5792474812,0,0,1158207794,289910909,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-3842218189,-7670565936,0,0,0,1423668764,0,0,[],[]⟩
 else (if j < 600 then ⟨33775011017,-2896237406,0,0,1144387396,303731307,0,0,0,[],[]⟩
 else ⟨0,-1119057997,-6511838576,0,0,0,1423668764,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-2437143268,0,0,888948837,491633367,0,0,0,[],[]⟩
 else ⟨39332726312,-23123846367,0,314049820,0,0,0,0,0,[],[⟨1,2,122,886831187⟩]⟩)
 else (if j < 641 then ⟨0,-14646411567,-12498596600,0,0,0,1423668764,0,0,[],[]⟩
 else (if j < 644 then ⟨39741920976,-15619030837,0,0,0,5528400,0,0,0,[],[⟨2,1,286,715836755⟩]⟩
 else ⟨0,-11368270242,-11426466002,0,0,0,1423668764,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨40917023525,-11584949624,0,0,0,5528400,0,0,0,[],[⟨2,1,286,721295151⟩]⟩
 else ⟨0,-8915519240,-10489725457,0,0,0,1423668764,0,0,[],[]⟩)
 else (if j < 652 then ⟨35367320140,-8688712218,0,0,0,317548435,0,0,0,[],[⟨2,1,286,565285134⟩]⟩
 else (if j < 653 then ⟨0,-6192359048,-9552984911,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨37184875819,-5792474812,0,0,0,286905257,0,0,0,[],[⟨2,1,286,580606723⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-3469198856,-8616244366,0,0,0,1423668764,0,0,[],[]⟩
 else ⟨35018814897,-2050574091,0,0,0,218982171,0,0,0,[],[⟨3,1,432,26421592⟩,⟨2,1,286,540035043⟩]⟩)
 else (if j < 661 then ⟨0,-746038665,-7679503820,0,0,0,1423668764,0,0,[],[]⟩
 else (if j < 701 then ⟨0,1410084516,0,0,0,186509666,0,0,0,[],[⟨2,1,286,470028172⟩]⟩
 else ⟨39287319370,-15277112445,0,0,220615365,0,0,0,0,[],[⟨1,1,162,1307095879⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨40957538122,-11584949624,0,0,293585265,0,0,0,0,[],[⟨1,1,162,1154533438⟩]⟩
 else ⟨42027811079,-8688712218,0,0,288056865,5528400,0,0,0,[],[⟨1,1,162,1154533438⟩]⟩)
 else (if j < 717 then ⟨38368012547,-7702695809,0,0,1555894977,131001351,0,0,0,[],[]⟩
 else (if j < 721 then ⟨32180775212,-3183487360,0,0,1437420233,82510958,0,0,0,[],[]⟩
 else ⟨0,-1380536538,0,0,1518302676,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨37794296837,-17765483333,0,0,0,0,0,0,0,[],[⟨1,2,186,1776548333⟩]⟩
 else (if j < 769 then ⟨38411939461,-15446767147,0,0,0,0,0,0,0,[],[⟨1,2,186,1850218964⟩]⟩
 else ⟨37801424494,-14663247949,0,0,0,0,0,0,0,[],[⟨1,2,186,2077409293⟩]⟩))
 else (if j < 777 then ⟨40835956156,-9323420465,0,0,0,0,0,0,0,[],[⟨1,2,186,1848968793⟩]⟩
 else (if j < 781 then ⟨26494017522,-5395605724,0,0,0,0,0,0,0,[],[⟨1,2,186,1715505605⟩]⟩
 else ⟨0,-3785151113,0,0,0,0,0,0,0,[],[⟨1,2,186,1635360774⟩]⟩))))))))

def p33_e26 : Book := ⟨33,true,false,57184330431,-457143033399,35001237764,579363680,22148176744,2063040280326,579363680,96560613,⟨121,14,9,1,0,2,0,294⟩,p33_e26Rates⟩
def p33_e26Root : AcrossRates := ⟨248223505,312511051,9782208256,-4500299087,-2628663505,11857566592,6,30⟩

theorem p33_e26_upper : weightedUpper p33_e26 = -30460019991 := by decide +kernel

theorem p33_e26_private : PrivOK p33_e26 := by
  have a : groups.all (fun p => (p33_e26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_e26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_e26Test0 : p33_e26Keys0.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_e26Test2 : p33_e26Keys2.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_e26Test4 : p33_e26Keys4.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_e26Test6 : p33_e26Keys6.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_e26Test8 : p33_e26Keys8.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_e26Test10 : p33_e26Keys10.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_e26Test12 : p33_e26Keys12.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_e26Test14 : p33_e26Keys14.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_e26Test16 : p33_e26Keys16.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_e26Test18 : p33_e26Keys18.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_e26Test20 : p33_e26Keys20.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_e26Test22 : p33_e26Keys22.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_e26Test24 : p33_e26Keys24.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_e26Test26 : p33_e26Keys26.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_e26Test28 : p33_e26Keys28.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_e26Test30 : p33_e26Keys30.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_e26Test32 : p33_e26Keys32.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_e26Test34 : p33_e26Keys34.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_e26Test36 : p33_e26Keys36.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_e26Test38 : p33_e26Keys38.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_e26Test40 : p33_e26Keys40.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_e26Test42 : p33_e26Keys42.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_e26Test44 : p33_e26Keys44.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_e26Test46 : p33_e26Keys46.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_e26Test48 : p33_e26Keys48.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_e26Test50 : p33_e26Keys50.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_e26Test52 : p33_e26Keys52.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_e26Test54 : p33_e26Keys54.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_e26Test56 : p33_e26Keys56.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_e26Test58 : p33_e26Keys58.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_e26Test60 : p33_e26Keys60.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_e26Test62 : p33_e26Keys62.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_e26Test64 : p33_e26Keys64.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_e26Test66 : p33_e26Keys66.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_e26Test68 : p33_e26Keys68.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_e26Test70 : p33_e26Keys70.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_e26Test72 : p33_e26Keys72.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_e26Test74 : p33_e26Keys74.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_e26Test76 : p33_e26Keys76.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_e26Test78 : p33_e26Keys78.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_e26Test80 : p33_e26Keys80.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_e26Test82 : p33_e26Keys82.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_e26Test84 : p33_e26Keys84.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_e26Test86 : p33_e26Keys86.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_e26Test88 : p33_e26Keys88.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_e26Test90 : p33_e26Keys90.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_e26Test92 : p33_e26Keys92.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_e26Test94 : p33_e26Keys94.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_e26Test96 : p33_e26Keys96.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_e26Test98 : p33_e26Keys98.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_e26Test100 : p33_e26Keys100.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_e26Test102 : p33_e26Keys102.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_e26Test104 : p33_e26Keys104.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_e26Test106 : p33_e26Keys106.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_e26Test108 : p33_e26Keys108.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_e26Test110 : p33_e26Keys110.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_e26Test112 : p33_e26Keys112.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_e26Test114 : p33_e26Keys114.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_e26Test116 : p33_e26Keys116.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_e26Test118 : p33_e26Keys118.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_e26Test120 : p33_e26Keys120.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_e26Test122 : p33_e26Keys122.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_e26Test124 : p33_e26Keys124.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_e26Test126 : p33_e26Keys126.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_e26Test128 : p33_e26Keys128.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_e26Test130 : p33_e26Keys130.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_e26Test132 : p33_e26Keys132.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_e26Test134 : p33_e26Keys134.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_e26Test136 : p33_e26Keys136.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_e26Test138 : p33_e26Keys138.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_e26Test140 : p33_e26Keys140.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_e26Test142 : p33_e26Keys142.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_e26Test144 : p33_e26Keys144.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_e26Test146 : p33_e26Keys146.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_e26Test148 : p33_e26Keys148.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_e26Test150 : p33_e26Keys150.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_e26Test152 : p33_e26Keys152.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_e26Test154 : p33_e26Keys154.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_e26Test156 : p33_e26Keys156.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_e26Test158 : p33_e26Keys158.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel
private def p33_e26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_e26Test160 : p33_e26Keys160.all (acrossTest p33_e26 p33_e26Root) = true := by decide +kernel

theorem p33_e26_checked : AcrossChecked p33_e26 p33_e26Root := by
  apply across_of_test
  rw [show groups = p33_e26Keys0 ++ p33_e26Keys2 ++ p33_e26Keys4 ++ p33_e26Keys6 ++ p33_e26Keys8 ++ p33_e26Keys10 ++ p33_e26Keys12 ++ p33_e26Keys14 ++ p33_e26Keys16 ++ p33_e26Keys18 ++ p33_e26Keys20 ++ p33_e26Keys22 ++ p33_e26Keys24 ++ p33_e26Keys26 ++ p33_e26Keys28 ++ p33_e26Keys30 ++ p33_e26Keys32 ++ p33_e26Keys34 ++ p33_e26Keys36 ++ p33_e26Keys38 ++ p33_e26Keys40 ++ p33_e26Keys42 ++ p33_e26Keys44 ++ p33_e26Keys46 ++ p33_e26Keys48 ++ p33_e26Keys50 ++ p33_e26Keys52 ++ p33_e26Keys54 ++ p33_e26Keys56 ++ p33_e26Keys58 ++ p33_e26Keys60 ++ p33_e26Keys62 ++ p33_e26Keys64 ++ p33_e26Keys66 ++ p33_e26Keys68 ++ p33_e26Keys70 ++ p33_e26Keys72 ++ p33_e26Keys74 ++ p33_e26Keys76 ++ p33_e26Keys78 ++ p33_e26Keys80 ++ p33_e26Keys82 ++ p33_e26Keys84 ++ p33_e26Keys86 ++ p33_e26Keys88 ++ p33_e26Keys90 ++ p33_e26Keys92 ++ p33_e26Keys94 ++ p33_e26Keys96 ++ p33_e26Keys98 ++ p33_e26Keys100 ++ p33_e26Keys102 ++ p33_e26Keys104 ++ p33_e26Keys106 ++ p33_e26Keys108 ++ p33_e26Keys110 ++ p33_e26Keys112 ++ p33_e26Keys114 ++ p33_e26Keys116 ++ p33_e26Keys118 ++ p33_e26Keys120 ++ p33_e26Keys122 ++ p33_e26Keys124 ++ p33_e26Keys126 ++ p33_e26Keys128 ++ p33_e26Keys130 ++ p33_e26Keys132 ++ p33_e26Keys134 ++ p33_e26Keys136 ++ p33_e26Keys138 ++ p33_e26Keys140 ++ p33_e26Keys142 ++ p33_e26Keys144 ++ p33_e26Keys146 ++ p33_e26Keys148 ++ p33_e26Keys150 ++ p33_e26Keys152 ++ p33_e26Keys154 ++ p33_e26Keys156 ++ p33_e26Keys158 ++ p33_e26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_e26Test0, p33_e26Test2, p33_e26Test4, p33_e26Test6, p33_e26Test8, p33_e26Test10, p33_e26Test12, p33_e26Test14, p33_e26Test16, p33_e26Test18, p33_e26Test20, p33_e26Test22, p33_e26Test24, p33_e26Test26, p33_e26Test28, p33_e26Test30, p33_e26Test32, p33_e26Test34, p33_e26Test36, p33_e26Test38, p33_e26Test40, p33_e26Test42, p33_e26Test44, p33_e26Test46, p33_e26Test48, p33_e26Test50, p33_e26Test52, p33_e26Test54, p33_e26Test56, p33_e26Test58, p33_e26Test60, p33_e26Test62, p33_e26Test64, p33_e26Test66, p33_e26Test68, p33_e26Test70, p33_e26Test72, p33_e26Test74, p33_e26Test76, p33_e26Test78, p33_e26Test80, p33_e26Test82, p33_e26Test84, p33_e26Test86, p33_e26Test88, p33_e26Test90, p33_e26Test92, p33_e26Test94, p33_e26Test96, p33_e26Test98, p33_e26Test100, p33_e26Test102, p33_e26Test104, p33_e26Test106, p33_e26Test108, p33_e26Test110, p33_e26Test112, p33_e26Test114, p33_e26Test116, p33_e26Test118, p33_e26Test120, p33_e26Test122, p33_e26Test124, p33_e26Test126, p33_e26Test128, p33_e26Test130, p33_e26Test132, p33_e26Test134, p33_e26Test136, p33_e26Test138, p33_e26Test140, p33_e26Test142, p33_e26Test144, p33_e26Test146, p33_e26Test148, p33_e26Test150, p33_e26Test152, p33_e26Test154, p33_e26Test156, p33_e26Test158, p33_e26Test160]

end Erdos151.Order67.Master
