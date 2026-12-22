import order67_lean.master.CleanCheck

/-! Integer prices for H = 33 at 22 ≤ E ≤ 24. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean22Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-234710919407,0,3584510573,0,73955383932,0,0,[],[]⟩
 else ⟨0,0,0,0,48123938303,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,3584510573,0,3742206624,0,0,[(10,55995455458)],[]⟩
 else (if j < 57 then ⟨0,0,-241879940553,0,3584510573,0,81430704867,0,0,[(10,95951301907)],[]⟩
 else ⟨-5333804460441,0,0,0,3584510573,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-7169021145,0,3584510573,0,6964545056,0,0,[(9,54454575584)],[]⟩
 else ⟨0,-745667510765,-234710919407,0,3584510573,0,76948777050,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5380142502732,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-745667510765,0,0,3584510573,0,3776488374,0,0,[(9,54897986824)],[]⟩
 else ⟨-7169021145,0,-249048961698,0,3584510573,0,90500772983,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2394202230220,0,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-7169021145,0,-14338042291,0,3584510573,0,11220934438,0,0,[(8,49715853633)],[]⟩)
 else (if j < 117 then ⟨0,-801024708457,-241879940553,0,3584510573,0,84533807308,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-4866742502732,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-801024708457,-7169021145,0,3584510573,0,6822429150,0,0,[(8,53027313385)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-738498489620,-234710919407,0,3584510573,0,80023609994,0,0,[],[]⟩
 else ⟨0,-2472540272511,0,0,3584510573,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-738498489620,0,0,3584510573,0,3920064341,0,0,[(8,53526151031)],[]⟩
 else (if j < 169 then ⟨-14338042291,0,-256217982843,0,3584510573,0,101693853932,0,0,[],[]⟩
 else ⟨-1414334820147,0,0,0,3584510573,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-14338042291,0,-21507063436,0,3584510573,0,15932669195,0,0,[(7,43200590043)],[]⟩
 else ⟨-7169021145,-883413206226,-249048961698,0,3584510573,0,93148706134,0,0,[],[]⟩)
 else (if j < 174 then ⟨-7169021145,-4339004460441,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-7169021145,-883413206226,-14338042291,0,3584510573,0,9520854730,0,0,[(7,46985115474)],[]⟩
 else ⟨0,-796654772158,-241879940553,0,3584510573,0,87256538766,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2231840272511,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-796654772158,-7169021145,0,3584510573,0,5762020695,0,0,[(7,50769640905)],[]⟩)
 else (if j < 181 then ⟨0,-1832188353150,-234710919407,0,3584510573,0,27902751077,0,0,[(9,23343108880)],[]⟩
 else (if j < 182 then ⟨0,-1524672862438,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-731329468475,0,0,3584510573,0,3584510573,0,0,[(7,51762362154)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-21507063436,0,-263387003989,0,3584510573,0,115765298373,0,0,[],[]⟩
 else ⟨-924401115110,0,0,0,3584510573,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-21507063436,0,-28676084581,0,3584510573,0,24581162613,0,0,[(6,34513571922)],[]⟩
 else (if j < 229 then ⟨-14338042291,-970171640295,-256217982843,0,3584510573,0,103237074877,0,0,[],[]⟩
 else ⟨-14338042291,-3796928375860,0,0,3584510573,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-14338042291,-970171640295,-21507063436,0,3584510573,0,14392565321,0,0,[(6,38928851591)],[]⟩
 else ⟨-7169021145,-883413206226,-249048961698,0,3584510573,0,94169260639,0,0,[],[]⟩)
 else (if j < 234 then ⟨-7169021145,-1983971251366,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-7169021145,-883413206226,-14338042291,0,3584510573,0,7809027552,556206862,0,[(6,43436832405)],[]⟩
 else ⟨0,-1691436909922,-241879940553,0,3584510573,0,30206498847,0,0,[(9,21039361110)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1374872862438,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-796654772158,-7169021145,0,3584510573,0,4868472501,0,0,[(6,46377387456)],[]⟩)
 else (if j < 241 then ⟨0,-1326687630239,-234710919407,0,3584510573,0,32780834529,0,0,[(9,18465025427)],[]⟩
 else (if j < 242 then ⟨0,-1066739157401,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-731329468475,0,0,3584510573,0,3584510573,0,0,[(6,49410643651)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-28676084581,0,-270556025134,0,3584510573,0,3584510573,0,0,[(9,47661349384)],[]⟩
 else ⟨-630440892088,0,0,0,3584510573,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-21507063436,-1056930074364,-263387003989,0,3584510573,0,114967309431,0,0,[],[]⟩
 else (if j < 288 then ⟨-21507063436,-3240514248988,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-14338042291,-970171640295,-256217982843,0,3584510573,0,100828813316,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-14338042291,-1728933209075,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨-7169021145,-883413206226,-249048961698,0,3584510573,0,91372047374,0,0,[],[]⟩)
 else (if j < 294 then ⟨-7169021145,-1220293515007,0,0,3584510573,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-7169021145,-883413206226,-14338042291,0,3584510573,0,4657986079,282937112807,0,[(10,46587873878)],[]⟩
 else ⟨0,-1226879725561,-241879940553,0,3584510573,0,35982311203,0,0,[(9,15263548754)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-662937540973,-796654772158,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-796654772158,-7169021145,0,3584510573,0,3584510573,275472330700,0,[(10,47661349384)],[]⟩)
 else (if j < 301 then ⟨0,-1033748154766,-234710919407,0,3584510573,0,38878438846,0,0,[(9,12367421111)],[]⟩
 else (if j < 302 then ⟨0,-804778934379,0,0,3584510573,0,0,0,0,[],[]⟩
 else ⟨0,-733160847455,0,0,3584510573,0,3850293785,279983519718,0,[(10,47395566171)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨229996692912,0,-969817745550,51245859957,0,3584510573,230281773991,0,0,[],[]⟩
 else ⟨45638042291,0,0,0,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨237165714058,-1393739959262,-962648724405,51245859957,0,3584510573,184808009152,0,0,[],[]⟩
 else (if j < 344 then ⟨630963172440,-3215325650749,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨244334735203,-1315138186659,-955479703260,51245859957,0,3584510573,145286973601,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨638132193586,-1473688302590,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨251503756348,-1236536414056,-948310682114,51245859957,0,3584510573,111718667338,0,0,[],[]⟩)
 else (if j < 352 then ⟨645301214731,-888363172440,0,0,0,3584510573,0,0,0,[],[]⟩
 else (if j < 353 then ⟨266738703708,-903058799613,-839667427702,38561580798,12684279158,3584510573,97657906485,0,0,[],[]⟩
 else ⟨652470235876,-576116096793,0,0,0,3584510573,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨400484595292,-730657069013,-799329843171,34415510375,8538208735,3584510573,77275935659,0,0,[],[]⟩
 else ⟨659639257022,-373100242946,0,0,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-643037206538,-780327431701,32936336585,5579861154,3584510573,3584510573,0,0,[(1,74056979025),(10,34769190057)],[]⟩
 else (if j < 392 then ⟨0,-235366666667,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨222827671767,0,-976986766696,51245859957,0,3584510573,332766847684,0,0,[(10,8021071546)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨201366613719,0,0,0,0,3584510573,0,0,0,[],[]⟩
 else (if j < 397 then ⟨229996692912,-1475926242438,-969817745550,51245859957,0,3584510573,260867621548,0,0,[],[]⟩
 else ⟨603961972064,-2769551981275,0,4500200063,0,3584510573,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨237165714058,-1393739959262,-962648724405,51245859957,0,3584510573,198345553166,0,0,[(10,13319407150)],[]⟩
 else (if j < 404 then ⟨630963172440,-1238962825374,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨244334735203,-1315138186659,-955479703260,51245859957,0,3584510573,144528546806,0,0,[(10,15968574951)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨638132193586,-747325535060,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨251503756348,-1257124224243,-948310682114,51245859957,0,3584510573,94493681831,0,0,[(10,18617742753)],[]⟩)
 else (if j < 412 then ⟨645301214731,-497922379330,0,0,0,3584510573,0,0,0,[],[]⟩
 else (if j < 413 then ⟨360147010760,-899397773563,-839667427702,38561580798,12684279158,3584510573,106187976519,0,0,[(2,13619371571),(10,28690459567)],[]⟩
 else ⟨652470235876,-332612877434,0,0,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨412317985617,-743657417135,-809997429702,32936336585,16830349582,3584510573,76355576512,0,0,[(10,38859531813)],[]⟩
 else ⟨659639257022,-209350202455,0,0,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-407674788301,-780327431701,16636808221,21879389518,3584510573,29398507594,0,0,[(9,21847352362)],[]⟩
 else (if j < 452 then ⟨0,-119257142857,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨280179840930,-1550943504468,-976986766696,51245859957,0,0,402156894477,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨596792950918,-2327597564538,0,4500200063,0,3584510573,0,0,0,[],[]⟩
 else ⟨287348862075,-1472341731865,-969817745550,51245859957,0,0,289050837718,0,0,[(10,2649167802)],[]⟩)
 else (if j < 460 then ⟨603961972064,-1086078391391,0,4500200063,0,3584510573,0,0,0,[],[]⟩
 else (if j < 461 then ⟨237165714058,-1393739959262,-962648724405,51245859957,0,3584510573,195966548166,0,0,[],[]⟩
 else ⟨630963172440,-601508550250,0,0,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨244334735203,-1315138186659,-955479703260,51245859957,0,3584510573,118602613135,0,0,[(10,9381307634)],[]⟩
 else ⟨638132193586,-400144151295,0,0,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨352977989615,-950313251427,-846836448848,38561580798,12684279158,3584510573,142825981414,0,0,[],[]⟩
 else (if j < 472 then ⟨645301214731,-276457903464,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨393315574147,-833558637277,-823083146009,34415510375,16830349582,3584510573,112282177615,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨652470235876,-191610731195,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨491141412868,-632248107231,-815914124864,23083408178,28162451779,3584510573,85124144042,0,0,[(10,31664026909)],[]⟩)
 else (if j < 480 then ⟨659639257022,-115243030676,0,0,0,3584510573,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-284586869856,-780327431701,6976900112,31539297626,3584510573,58616876060,0,0,[(9,52530692264)],[]⟩
 else ⟨0,-52175000000,0,0,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-351550329069,-830510579718,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨74462220477,-2168096365827,0,76960562513,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-283833599212,-823341558573,0,0,0,51245859957,0,0,[],[]⟩
 else (if j < 520 then ⟨689990225808,-508953323692,0,915689490,0,0,0,0,0,[],[]⟩
 else ⟨0,-217948248336,-816172537428,0,0,0,51245859957,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨616625130150,-385510347709,0,3584510573,0,3584510573,0,0,0,[],[]⟩
 else ⟨0,-167104810002,-809003516282,0,0,0,51245859957,0,0,[],[]⟩)
 else (if j < 528 then ⟨638132193586,-223835321036,0,0,0,3584510573,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-116261371668,-801834495137,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨645301214731,-155481586220,0,0,0,3584510573,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-78525237983,-794665473992,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨652470235876,-100037769596,0,0,0,3584510573,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-53600661282,-787496452846,0,0,0,51245859957,0,0,[],[]⟩
 else (if j < 540 then ⟨501734655898,-24924576701,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨0,-28676084581,-780327431701,0,0,0,51245859957,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,3584510573,0,0,0,[],[]⟩
 else ⟨328536701224,-1405872923584,0,45201252420,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-283990093988,-823341558573,0,0,0,51245859957,0,0,[],[]⟩
 else (if j < 580 then ⟨689990225808,-275302683414,0,915689490,7234776660,0,0,0,0,[],[]⟩
 else ⟨0,-213742477591,-816172537428,0,0,0,51245859957,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨697159246953,-207585953557,0,915689490,14469553319,0,0,0,0,[],[]⟩
 else ⟨0,-159935788857,-809003516282,0,0,0,51245859957,0,0,[],[]⟩)
 else (if j < 588 then ⟨631684174120,-180400971614,0,1612004866,13597835433,3584510573,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-109092350523,-801834495137,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨645301214731,-87585287087,0,0,5325312179,3584510573,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-71356216838,-794665473992,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨652470235876,-49849153402,0,0,2933172859,3584510573,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-46431640137,-787496452846,0,0,0,51245859957,0,0,[],[]⟩
 else (if j < 600 then ⟨676006485350,-24924576701,0,0,9696139194,2766149156,0,0,0,[],[]⟩
 else ⟨0,-21507063436,-780327431701,0,0,0,51245859957,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,8877777778,3584510573,0,0,0,[],[]⟩
 else ⟨769980504528,-274752680208,0,0,0,0,0,0,0,[],[⟨1,2,122,11139343433⟩,⟨3,1,435,2553360394⟩]⟩)
 else (if j < 641 then ⟨0,-220527256670,-816172537428,0,0,0,51245859957,0,0,[],[]⟩
 else (if j < 644 then ⟨787888605746,-205949718054,0,1479630523,0,0,0,0,0,[],[⟨1,2,122,15873481176⟩]⟩
 else ⟨0,-152766767711,-809003516282,0,0,0,51245859957,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨734207301240,-130052779742,0,0,0,0,0,0,0,[],[⟨2,1,286,8128298734⟩]⟩
 else ⟨0,-101923329377,-801834495137,0,0,0,51245859957,0,0,[],[]⟩)
 else (if j < 652 then ⟨668620533453,-97539584806,0,0,0,3584510573,0,0,0,[],[⟨2,1,286,4898980654⟩,⟨1,1,136,2874125586⟩]⟩
 else (if j < 653 then ⟨0,-66685054349,-794665473992,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨685684554492,-132664428591,0,0,0,3584510573,0,0,0,[],[⟨2,1,286,11071439538⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-48356310896,-787496452846,0,0,0,51245859957,0,0,[],[]⟩
 else ⟨549906059668,-62325980485,0,0,0,3584510573,0,0,0,[],[⟨2,1,286,9215379886⟩]⟩)
 else (if j < 661 then ⟨0,-30027567442,-780327431701,0,0,0,51245859957,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-64945027915,0,0,0,3584510573,0,0,0,[],[⟨2,1,286,10918604297⟩]⟩
 else ⟨749023534846,-212011648930,0,0,0,0,0,0,0,[],[⟨1,2,156,2114961373⟩,⟨1,1,162,18955152730⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨760645671120,-173802944417,0,0,0,0,0,0,0,[],[⟨1,2,156,7223330450⟩,⟨1,1,162,14502037602⟩]⟩
 else ⟨760541628639,-141687614885,0,0,0,0,0,0,0,[],[⟨1,1,162,21775101228⟩]⟩)
 else (if j < 717 then ⟨645153493622,-145151327045,0,0,15430343249,1830513025,0,0,0,[],[⟨1,1,162,10027395682⟩]⟩
 else (if j < 721 then ⟨624681256322,-153813045518,0,0,18084316708,3584510573,0,0,0,[],[⟨1,1,162,9562645084⟩]⟩
 else ⟨0,-151142864508,0,0,23614579235,3584510573,0,0,0,[],[⟨1,1,162,6659275121⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨681220253508,-433792170344,0,0,0,0,0,0,0,[],[⟨1,2,186,43379217034⟩]⟩
 else (if j < 769 then ⟨685755929640,-361081999857,0,0,0,0,0,0,0,[],[⟨1,2,186,40453273596⟩]⟩
 else ⟨695558295798,-358594471888,0,0,0,0,0,0,0,[],[⟨1,2,186,43379217034⟩]⟩))
 else (if j < 777 then ⟨594736833086,-355547989958,0,0,0,0,0,0,0,[],[⟨1,2,186,48327918247⟩]⟩
 else (if j < 781 then ⟨455153830244,-254261116723,0,0,0,0,0,0,0,[],[⟨1,2,186,41093141588⟩]⟩
 else ⟨0,-229169542714,0,0,0,0,0,0,0,[],[⟨1,2,186,39300886302⟩]⟩))))))))

def p33_clean22 : Book := ⟨33,true,false,5882893437882,-6352359856032,0,-234710919407,2640000000,10491663654477,3584510573,0,⟨63,20,20,1,0,0,0,0⟩,p33_clean22Rates⟩
def p33_clean22Root : AcrossRates := ⟨8000000000,0,0,128000000000,-652410176429,716410176429,6,24⟩

theorem p33_clean22_upper : weightedUpper p33_clean22 = -270111967422 := by decide +kernel

theorem p33_clean22_private : PrivOK p33_clean22 := by
  have a : groups.all (fun p => (p33_clean22.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean22Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean22Test0 : p33_clean22Keys0.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean22Test2 : p33_clean22Keys2.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean22Test4 : p33_clean22Keys4.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean22Test6 : p33_clean22Keys6.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean22Test8 : p33_clean22Keys8.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean22Test10 : p33_clean22Keys10.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean22Test12 : p33_clean22Keys12.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean22Test14 : p33_clean22Keys14.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean22Test16 : p33_clean22Keys16.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean22Test18 : p33_clean22Keys18.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean22Test20 : p33_clean22Keys20.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean22Test22 : p33_clean22Keys22.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean22Test24 : p33_clean22Keys24.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean22Test26 : p33_clean22Keys26.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean22Test28 : p33_clean22Keys28.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean22Test30 : p33_clean22Keys30.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean22Test32 : p33_clean22Keys32.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean22Test34 : p33_clean22Keys34.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean22Test36 : p33_clean22Keys36.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean22Test38 : p33_clean22Keys38.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean22Test40 : p33_clean22Keys40.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean22Test42 : p33_clean22Keys42.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean22Test44 : p33_clean22Keys44.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean22Test46 : p33_clean22Keys46.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean22Test48 : p33_clean22Keys48.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean22Test50 : p33_clean22Keys50.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean22Test52 : p33_clean22Keys52.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean22Test54 : p33_clean22Keys54.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean22Test56 : p33_clean22Keys56.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean22Test58 : p33_clean22Keys58.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean22Test60 : p33_clean22Keys60.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean22Test62 : p33_clean22Keys62.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean22Test64 : p33_clean22Keys64.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean22Test66 : p33_clean22Keys66.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean22Test68 : p33_clean22Keys68.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean22Test70 : p33_clean22Keys70.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean22Test72 : p33_clean22Keys72.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean22Test74 : p33_clean22Keys74.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean22Test76 : p33_clean22Keys76.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean22Test78 : p33_clean22Keys78.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean22Test80 : p33_clean22Keys80.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean22Test82 : p33_clean22Keys82.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean22Test84 : p33_clean22Keys84.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean22Test86 : p33_clean22Keys86.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean22Test88 : p33_clean22Keys88.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean22Test90 : p33_clean22Keys90.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean22Test92 : p33_clean22Keys92.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean22Test94 : p33_clean22Keys94.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean22Test96 : p33_clean22Keys96.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean22Test98 : p33_clean22Keys98.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean22Test100 : p33_clean22Keys100.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean22Test102 : p33_clean22Keys102.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean22Test104 : p33_clean22Keys104.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean22Test106 : p33_clean22Keys106.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean22Test108 : p33_clean22Keys108.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean22Test110 : p33_clean22Keys110.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean22Test112 : p33_clean22Keys112.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean22Test114 : p33_clean22Keys114.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean22Test116 : p33_clean22Keys116.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean22Test118 : p33_clean22Keys118.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean22Test120 : p33_clean22Keys120.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean22Test122 : p33_clean22Keys122.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean22Test124 : p33_clean22Keys124.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean22Test126 : p33_clean22Keys126.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean22Test128 : p33_clean22Keys128.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean22Test130 : p33_clean22Keys130.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean22Test132 : p33_clean22Keys132.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean22Test134 : p33_clean22Keys134.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean22Test136 : p33_clean22Keys136.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean22Test138 : p33_clean22Keys138.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean22Test140 : p33_clean22Keys140.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean22Test142 : p33_clean22Keys142.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean22Test144 : p33_clean22Keys144.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean22Test146 : p33_clean22Keys146.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean22Test148 : p33_clean22Keys148.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean22Test150 : p33_clean22Keys150.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean22Test152 : p33_clean22Keys152.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean22Test154 : p33_clean22Keys154.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean22Test156 : p33_clean22Keys156.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean22Test158 : p33_clean22Keys158.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel
private def p33_clean22Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean22Test160 : p33_clean22Keys160.all (cleanTest p33_clean22 p33_clean22Root) = true := by decide +kernel

theorem p33_clean22_checked : CleanChecked p33_clean22 p33_clean22Root := by
  apply clean_of_test
  rw [show groups = p33_clean22Keys0 ++ p33_clean22Keys2 ++ p33_clean22Keys4 ++ p33_clean22Keys6 ++ p33_clean22Keys8 ++ p33_clean22Keys10 ++ p33_clean22Keys12 ++ p33_clean22Keys14 ++ p33_clean22Keys16 ++ p33_clean22Keys18 ++ p33_clean22Keys20 ++ p33_clean22Keys22 ++ p33_clean22Keys24 ++ p33_clean22Keys26 ++ p33_clean22Keys28 ++ p33_clean22Keys30 ++ p33_clean22Keys32 ++ p33_clean22Keys34 ++ p33_clean22Keys36 ++ p33_clean22Keys38 ++ p33_clean22Keys40 ++ p33_clean22Keys42 ++ p33_clean22Keys44 ++ p33_clean22Keys46 ++ p33_clean22Keys48 ++ p33_clean22Keys50 ++ p33_clean22Keys52 ++ p33_clean22Keys54 ++ p33_clean22Keys56 ++ p33_clean22Keys58 ++ p33_clean22Keys60 ++ p33_clean22Keys62 ++ p33_clean22Keys64 ++ p33_clean22Keys66 ++ p33_clean22Keys68 ++ p33_clean22Keys70 ++ p33_clean22Keys72 ++ p33_clean22Keys74 ++ p33_clean22Keys76 ++ p33_clean22Keys78 ++ p33_clean22Keys80 ++ p33_clean22Keys82 ++ p33_clean22Keys84 ++ p33_clean22Keys86 ++ p33_clean22Keys88 ++ p33_clean22Keys90 ++ p33_clean22Keys92 ++ p33_clean22Keys94 ++ p33_clean22Keys96 ++ p33_clean22Keys98 ++ p33_clean22Keys100 ++ p33_clean22Keys102 ++ p33_clean22Keys104 ++ p33_clean22Keys106 ++ p33_clean22Keys108 ++ p33_clean22Keys110 ++ p33_clean22Keys112 ++ p33_clean22Keys114 ++ p33_clean22Keys116 ++ p33_clean22Keys118 ++ p33_clean22Keys120 ++ p33_clean22Keys122 ++ p33_clean22Keys124 ++ p33_clean22Keys126 ++ p33_clean22Keys128 ++ p33_clean22Keys130 ++ p33_clean22Keys132 ++ p33_clean22Keys134 ++ p33_clean22Keys136 ++ p33_clean22Keys138 ++ p33_clean22Keys140 ++ p33_clean22Keys142 ++ p33_clean22Keys144 ++ p33_clean22Keys146 ++ p33_clean22Keys148 ++ p33_clean22Keys150 ++ p33_clean22Keys152 ++ p33_clean22Keys154 ++ p33_clean22Keys156 ++ p33_clean22Keys158 ++ p33_clean22Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean22Test0, p33_clean22Test2, p33_clean22Test4, p33_clean22Test6, p33_clean22Test8, p33_clean22Test10, p33_clean22Test12, p33_clean22Test14, p33_clean22Test16, p33_clean22Test18, p33_clean22Test20, p33_clean22Test22, p33_clean22Test24, p33_clean22Test26, p33_clean22Test28, p33_clean22Test30, p33_clean22Test32, p33_clean22Test34, p33_clean22Test36, p33_clean22Test38, p33_clean22Test40, p33_clean22Test42, p33_clean22Test44, p33_clean22Test46, p33_clean22Test48, p33_clean22Test50, p33_clean22Test52, p33_clean22Test54, p33_clean22Test56, p33_clean22Test58, p33_clean22Test60, p33_clean22Test62, p33_clean22Test64, p33_clean22Test66, p33_clean22Test68, p33_clean22Test70, p33_clean22Test72, p33_clean22Test74, p33_clean22Test76, p33_clean22Test78, p33_clean22Test80, p33_clean22Test82, p33_clean22Test84, p33_clean22Test86, p33_clean22Test88, p33_clean22Test90, p33_clean22Test92, p33_clean22Test94, p33_clean22Test96, p33_clean22Test98, p33_clean22Test100, p33_clean22Test102, p33_clean22Test104, p33_clean22Test106, p33_clean22Test108, p33_clean22Test110, p33_clean22Test112, p33_clean22Test114, p33_clean22Test116, p33_clean22Test118, p33_clean22Test120, p33_clean22Test122, p33_clean22Test124, p33_clean22Test126, p33_clean22Test128, p33_clean22Test130, p33_clean22Test132, p33_clean22Test134, p33_clean22Test136, p33_clean22Test138, p33_clean22Test140, p33_clean22Test142, p33_clean22Test144, p33_clean22Test146, p33_clean22Test148, p33_clean22Test150, p33_clean22Test152, p33_clean22Test154, p33_clean22Test156, p33_clean22Test158, p33_clean22Test160]

end Erdos151.Order67.Master
