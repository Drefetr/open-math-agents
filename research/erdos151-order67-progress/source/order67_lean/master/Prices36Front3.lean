import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front3Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,37856099125,0,204306128009,0,0,[],[]⟩
 else ⟨0,0,0,0,37856099125,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,37856099125,0,41449843327,463412644639,0,[(10,162856284683)],[]⟩
 else (if j < 57 then ⟨0,0,-75712198251,0,37856099125,0,151128995282,0,0,[(11,53177132727)],[]⟩
 else ⟨0,0,0,0,37856099125,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-75712198251,0,37856099125,0,37856099125,665800115536,0,[(9,166450028884)],[]⟩
 else ⟨0,-11068424439603,0,0,37856099125,0,204306128009,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-10966033357178,0,0,37856099125,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-11068424439603,0,0,37856099125,0,37856099125,332900057768,0,[(9,166450028884)],[]⟩
 else ⟨-75712198251,0,-151424396501,0,37856099125,0,153896447563,0,0,[(5,50409680447)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-75712198251,0,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨-75712198251,0,-151424396501,0,37856099125,0,174438295176,0,0,[(8,62418760832)],[]⟩)
 else (if j < 117 then ⟨0,-12137435202087,-75712198251,0,37856099125,0,204306128009,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-12137435202087,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,92579204621,61565242689,0,[(8,111726923389)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10992712241352,0,0,37856099125,0,204306128009,0,0,[],[]⟩
 else ⟨0,-10966033357178,0,0,37856099125,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10992712241352,0,0,37856099125,0,37856099125,166450028884,0,[(8,166450028884)],[]⟩
 else (if j < 169 then ⟨-151424396501,0,-307988250286,0,37856099125,0,204306128009,0,0,[],[]⟩
 else ⟨-151424396501,0,0,0,37856099125,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-151424396501,0,-227136594752,0,37856099125,0,264565248282,0,0,[(9,18494447654)],[]⟩
 else ⟨-75712198251,-13308837046996,-151424396501,0,37856099125,0,204306128009,0,0,[],[]⟩)
 else (if j < 174 then ⟨-75712198251,-13308837046996,0,0,37856099125,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-75712198251,-13308837046996,-151424396501,0,37856099125,0,152472543675,0,0,[(7,71335726665)],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,204306128009,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-12137435202087,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,74312698566,77703861682,0,[(7,129993429443)],[]⟩)
 else (if j < 181 then ⟨0,-10966033357178,0,0,37856099125,0,356367054552,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-10966033357178,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-10966033357178,0,0,37856099125,0,37856099125,0,0,[(7,166450028884)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-227136594752,0,-716600506305,0,37856099125,0,204306128009,0,0,[],[]⟩
 else ⟨-227136594752,0,0,0,37856099125,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-227136594752,0,-302848793003,0,37856099125,0,424180293004,166450028884,0,[],[]⟩
 else (if j < 229 then ⟨-151424396501,-13924242548434,-307988250286,0,37856099125,0,204306128009,0,0,[],[]⟩
 else ⟨-151424396501,-13924242548434,0,0,37856099125,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-151424396501,-13924242548434,-227136594752,0,37856099125,0,268366629197,0,0,[(9,18494447654)],[]⟩
 else ⟨-75712198251,-13308837046996,-151424396501,0,37856099125,0,204306128009,0,0,[],[]⟩)
 else (if j < 234 then ⟨-75712198251,-13308837046996,0,0,37856099125,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-75712198251,-13308837046996,-151424396501,0,37856099125,0,133301523969,0,0,[(7,69845674855),(9,1158929185)],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,204306128009,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-12137435202087,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,59899774679,34187975565,0,[(6,144406353331)],[]⟩)
 else (if j < 241 then ⟨0,-10966033357178,0,0,37856099125,0,204306128009,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-10966033357178,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-10966033357178,0,0,37856099125,0,37856099125,0,0,[(6,188166597139)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-302848793003,0,-1125212762324,0,37856099125,0,204306128009,0,0,[],[]⟩
 else ⟨-302848793003,0,0,0,37856099125,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-227136594752,-14880493686557,-716600506305,0,37856099125,0,204306128009,0,0,[],[]⟩
 else (if j < 288 then ⟨-227136594752,-14880493686557,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨-151424396501,-13924242548434,-307988250286,0,37856099125,0,204306128009,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-151424396501,-13924242548434,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨-75712198251,-13308837046996,-151424396501,0,37856099125,0,141294027451,0,0,[(4,63012100559)],[]⟩)
 else (if j < 294 then ⟨-75712198251,-13308837046996,0,0,37856099125,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-75712198251,-13308837046996,-151424396501,0,37856099125,0,95880942979,584901763653,0,[(10,108425185031)],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,37856099125,0,0,[(2,40425827767),(4,126024201117)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-12137435202087,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-12137435202087,-75712198251,0,37856099125,0,37856099125,832250144420,0,[(10,166450028884)],[]⟩)
 else (if j < 301 then ⟨0,-11032950215179,0,0,37856099125,0,37856099125,0,0,[(5,166450028884)],[]⟩
 else (if j < 302 then ⟨0,-11032950215179,0,0,37856099125,0,0,0,0,[],[]⟩
 else ⟨0,-11032950215179,0,0,37856099125,0,37856099125,584948460002,0,[(10,166450028884)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5422880555591,0,-3148646524923,113938583542,8401403243,0,204306128009,0,0,[],[]⟩
 else ⟨490037422415,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4859289554864,-11229964213782,-2562686501159,118139285163,54968701837,37856099125,204306128009,0,0,[],[]⟩
 else (if j < 344 then ⟨-505154411977,-2870899940191,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨5074081335307,-10108816300377,-1991217914814,100754337389,76554351232,37856099125,146654710980,0,0,[(2,57651417029)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-1298990874931,-2544766034298,0,18752052567,0,37856099125,0,0,0,[],[]⟩
 else ⟨5662926473765,-7959021652429,-1274089541305,36612719863,149387048214,37856099125,318639442155,0,0,[(4,171846800754)],[]⟩)
 else (if j < 352 then ⟨9906062581668,-14830062075963,0,37856099125,0,37856099125,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5886937953506,-6884542179624,-1026300375832,18075309677,168155508655,37856099125,211308956870,0,0,[(4,230821033832)],[]⟩
 else ⟨10035132548266,-9417407534344,0,24516657039,0,37856099125,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6107252629173,-5819304717006,-842136319520,0,186923969096,37856099125,164051460970,0,0,[(4,304315242671)],[]⟩
 else ⟨10110844746517,-6155537260577,0,24516657039,0,37856099125,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5329985387755,-766424121269,0,204306128009,37856099125,152136762497,0,0,[(4,274597157272)],[]⟩
 else (if j < 392 then ⟨0,-3882169707532,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨5313562744369,0,-3641272813371,118139285163,0,0,1130305498551,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨2856244658444,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5389274942619,-12292960177280,-3122723153679,118139285163,54968701837,0,821016766637,0,0,[],[]⟩
 else ⟨2488635131185,-3609579002569,0,0,0,37856099125,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4998369137056,-10991795109789,-2284527336775,100754337389,76554351232,37856099125,540955852825,0,0,[],[]⟩
 else (if j < 404 then ⟨2405347271278,-2870899940191,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨5328978293220,-9407849666115,-1672596717423,68892217650,135413910359,37856099125,395157008284,0,0,[(2,94378217119)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10538146188425,-12740579632899,0,33458429000,0,0,0,0,0,[],[]⟩
 else ⟨5906466069730,-7374444841644,-1030582338227,6170270368,191965587274,37856099125,284891545496,0,0,[(3,216935625347)],[]⟩)
 else (if j < 412 then ⟨10814608960677,-7896235343886,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6031540430922,-6597567861371,-917848517770,0,204306128009,37856099125,188642467521,0,0,[(3,289609052014)],[]⟩
 else ⟨10035132548266,-5606889497947,0,24516657039,0,37856099125,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6073647016202,-5923801853502,-875741932491,4200701621,200105426388,37856099125,157896287524,0,0,[(3,315407886752)],[]⟩
 else ⟨10159878060594,-3441307676700,0,0,0,37856099125,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5254273189504,-766424121269,0,200105426388,37856099125,132800810795,0,0,[(3,301372358325)],[]⟩
 else (if j < 452 then ⟨0,-2005921885947,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨5313562744369,-13355956140778,-3641272813371,118139285163,0,0,922653487913,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4772645899267,-5092350513905,0,33822384044,35818750838,37856099125,0,0,0,[],[]⟩
 else ⟨5954618187121,-10835277637199,-2098602580253,47471379601,129837309021,0,761194239049,0,0,[],[]⟩)
 else (if j < 460 then ⟨10386721791924,-19112572789451,0,33458429000,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6410101422176,-8871315756712,-1144985112522,0,185999768078,0,529343229205,0,0,[(3,9662168019)],[]⟩
 else ⟨10462433990174,-11196288125589,0,33458429000,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5880116034421,-8046666986638,-1069272914272,0,204306128009,37856099125,336646105959,0,0,[(2,183430039436)],[]⟩
 else ⟨9830350383418,-7587170122975,0,37856099125,0,37856099125,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5955828232672,-7263379975025,-993560716021,0,204306128009,37856099125,151736090593,0,0,[(2,294960988525)],[]⟩
 else (if j < 472 then ⟨10814608960677,-4451204838197,0,0,0,0,0,0,0,[],[]⟩
 else ⟨6031540430922,-6597567861371,-917848517770,0,204306128009,37856099125,37856099125,0,0,[(2,333659240632)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10084165862343,-3218212589702,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨6107252629173,-5902885445523,-842136319520,0,204306128009,37856099125,62205302273,0,0,[(2,350771843343)],[]⟩)
 else (if j < 480 then ⟨10159878060594,-1905759394664,0,0,0,37856099125,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5418560991254,-766424121269,0,204306128009,37856099125,37856099125,0,0,[(2,166450028884)],[]⟩
 else ⟨0,-902491448823,0,0,0,37856099125,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10699682939442,-2223601391412,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨-3252458501232,-45953089520161,0,1728891940863,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9815756618526,-1814989135393,0,0,0,204306128009,0,0,[],[]⟩
 else (if j < 520 then ⟨10386721791924,-10087530505949,0,33458429000,0,0,0,0,0,[],[]⟩
 else ⟨0,-8931830297610,-1406376879374,0,0,0,204306128009,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10462433990174,-6528079750554,0,33458429000,0,0,0,0,0,[],[]⟩
 else ⟨0,-8047903976693,-1069272914272,0,0,0,204306128009,0,0,[],[]⟩)
 else (if j < 528 then ⟨10738896762426,-3920473155214,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7163977655777,-993560716021,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨10008453664093,-2794985184287,0,0,0,37856099125,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6414862753057,-917848517770,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨10084165862343,-1645105222022,0,0,0,37856099125,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5688612256019,-842136319520,0,0,0,204306128009,0,0,[],[]⟩
 else (if j < 540 then ⟨8041647229505,-489319329251,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨0,-5280000000000,-766424121269,0,0,0,204306128009,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-44267775504,0,0,0,37856099125,0,0,0,[],[]⟩
 else ⟨-9336983496997,-64385734150038,0,2489457565334,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9994826261107,-1814989135393,0,0,0,204306128009,0,0,[],[]⟩
 else (if j < 580 then ⟨8624678784586,-9843957579126,0,253713804917,0,0,0,0,0,[],[]⟩
 else ⟨0,-9110899940191,-1406376879374,0,0,0,204306128009,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10368671386037,-2870899940191,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8226973619275,-1069272914272,0,0,0,204306128009,0,0,[],[]⟩)
 else (if j < 588 then ⟨9932741465842,-2169724982948,0,0,42985698309,37856099125,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7343047298359,-993560716021,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨10008453664093,-1596739165113,0,0,142749445635,37856099125,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6459120977443,-917848517770,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨10084165862343,-978638658502,0,0,165442852400,37856099125,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5852900057768,-842136319520,0,0,0,204306128009,0,0,[],[]⟩
 else (if j < 600 then ⟨10159878060594,-572040755451,0,0,248164278600,37856099125,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-766424121269,0,0,0,204306128009,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,206803565500,37856099125,0,0,0,[],[]⟩
 else ⟨10987443346402,-7114812488277,0,139074005519,0,0,0,0,0,[],[⟨1,2,122,240941027771⟩]⟩)
 else (if j < 641 then ⟨0,-9289969582773,-1406376879374,0,0,0,204306128009,0,0,[],[]⟩
 else (if j < 644 then ⟨12066518192387,-2930014614117,0,0,0,0,0,0,0,[],[⟨1,2,122,259145927174⟩]⟩
 else ⟨0,-8406043261857,-1069272914272,0,0,0,204306128009,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11616603280481,-1493112019492,0,0,0,0,0,0,0,[],[⟨1,2,122,146284419676⟩]⟩
 else ⟨0,-7522116940941,-993560716021,0,0,0,204306128009,0,0,[],[]⟩)
 else (if j < 652 then ⟨10604448811775,-1435539908880,0,0,0,25253994261,0,0,0,[],[⟨2,1,286,107001328609⟩]⟩
 else (if j < 653 then ⟨0,-6638190620025,-917848517770,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨10894293210902,-839066119256,0,0,0,16121362549,0,0,0,[],[⟨2,1,286,110654381294⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6017187859517,-842136319520,0,0,0,204306128009,0,0,[],[]⟩
 else ⟨10731208327029,-669487927755,0,0,0,30442449496,0,0,0,[],[⟨2,1,286,136076658194⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-766424121269,0,0,0,204306128009,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-122218288393,0,0,0,25002006432,0,0,0,[],[⟨2,1,286,130745451243⟩]⟩
 else ⟨11526088034261,-3492176201950,0,0,0,0,0,0,0,[],[⟨1,2,156,82234114848⟩,⟨1,1,162,266983505347⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11850889449367,-2461622005752,0,0,0,0,0,0,0,[],[⟨1,2,156,248293592752⟩,⟨1,1,162,59409157967⟩]⟩
 else ⟨11430014462115,-1846216504314,0,0,0,0,0,0,0,[],[⟨1,1,162,307702750719⟩]⟩)
 else (if j < 717 then ⟨11556133272582,-1462705274478,0,0,0,0,0,0,0,[],[⟨1,1,162,332906056827⟩]⟩
 else (if j < 721 then ⟨10550423681152,-1280820493508,0,0,383312669044,0,0,0,0,[],[]⟩
 else ⟨0,-822495371699,0,0,369339531189,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3408108867936,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨11072415522266,-3490980184953,0,0,0,0,0,0,0,[],[⟨1,2,186,418941542534⟩]⟩
 else ⟨10817139018736,-3623430936610,0,10865714853,0,0,0,0,0,[],[⟨1,2,186,478125569062⟩]⟩))
 else (if j < 777 then ⟨10399598026329,-3723157161454,0,25998629596,0,0,0,0,0,[],[⟨1,2,186,524649303151⟩]⟩
 else (if j < 781 then ⟨8952038512021,-3506674982159,0,77223054413,0,0,0,0,0,[],[⟨1,2,186,468486844094⟩]⟩
 else ⟨0,-3160358447624,0,89534821291,0,0,0,0,0,[],[⟨1,2,186,441963160458⟩]⟩))))))))

def p36_front3 : Book := ⟨36,true,false,81900536152549,-111148431367292,7518797476807,247301684418,7810395518748,491586319639182,37856099125,0,⟨132,18,6,0,0,0,0,9⟩,p36_front3Rates⟩
def p36_front3Root : AcrossRates := ⟨1502171626,0,0,1483810106509,-181082348738,190095378493,3,24⟩
def p36_front3Ext : FrontRates := ⟨120000000000,181082348738,0,0⟩

theorem p36_front3_upper : weightedUpper p36_front3 = -6027448725601 := by decide +kernel

theorem p36_front3_private : PrivOK p36_front3 := by
  have a : groups.all (fun p => (p36_front3.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front3Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front3Test0 : p36_front3Keys0.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front3Test2 : p36_front3Keys2.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front3Test4 : p36_front3Keys4.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front3Test6 : p36_front3Keys6.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front3Test8 : p36_front3Keys8.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front3Test10 : p36_front3Keys10.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front3Test12 : p36_front3Keys12.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front3Test14 : p36_front3Keys14.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front3Test16 : p36_front3Keys16.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front3Test18 : p36_front3Keys18.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front3Test20 : p36_front3Keys20.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front3Test22 : p36_front3Keys22.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front3Test24 : p36_front3Keys24.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front3Test26 : p36_front3Keys26.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front3Test28 : p36_front3Keys28.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front3Test30 : p36_front3Keys30.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front3Test32 : p36_front3Keys32.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front3Test34 : p36_front3Keys34.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front3Test36 : p36_front3Keys36.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front3Test38 : p36_front3Keys38.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front3Test40 : p36_front3Keys40.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front3Test42 : p36_front3Keys42.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front3Test44 : p36_front3Keys44.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front3Test46 : p36_front3Keys46.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front3Test48 : p36_front3Keys48.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front3Test50 : p36_front3Keys50.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front3Test52 : p36_front3Keys52.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front3Test54 : p36_front3Keys54.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front3Test56 : p36_front3Keys56.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front3Test58 : p36_front3Keys58.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front3Test60 : p36_front3Keys60.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front3Test62 : p36_front3Keys62.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front3Test64 : p36_front3Keys64.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front3Test66 : p36_front3Keys66.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front3Test68 : p36_front3Keys68.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front3Test70 : p36_front3Keys70.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front3Test72 : p36_front3Keys72.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front3Test74 : p36_front3Keys74.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front3Test76 : p36_front3Keys76.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front3Test78 : p36_front3Keys78.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front3Test80 : p36_front3Keys80.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front3Test82 : p36_front3Keys82.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front3Test84 : p36_front3Keys84.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front3Test86 : p36_front3Keys86.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front3Test88 : p36_front3Keys88.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front3Test90 : p36_front3Keys90.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front3Test92 : p36_front3Keys92.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front3Test94 : p36_front3Keys94.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front3Test96 : p36_front3Keys96.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front3Test98 : p36_front3Keys98.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front3Test100 : p36_front3Keys100.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front3Test102 : p36_front3Keys102.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front3Test104 : p36_front3Keys104.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front3Test106 : p36_front3Keys106.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front3Test108 : p36_front3Keys108.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front3Test110 : p36_front3Keys110.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front3Test112 : p36_front3Keys112.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front3Test114 : p36_front3Keys114.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front3Test116 : p36_front3Keys116.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front3Test118 : p36_front3Keys118.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front3Test120 : p36_front3Keys120.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front3Test122 : p36_front3Keys122.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front3Test124 : p36_front3Keys124.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front3Test126 : p36_front3Keys126.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front3Test128 : p36_front3Keys128.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front3Test130 : p36_front3Keys130.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front3Test132 : p36_front3Keys132.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front3Test134 : p36_front3Keys134.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front3Test136 : p36_front3Keys136.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front3Test138 : p36_front3Keys138.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front3Test140 : p36_front3Keys140.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front3Test142 : p36_front3Keys142.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front3Test144 : p36_front3Keys144.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front3Test146 : p36_front3Keys146.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front3Test148 : p36_front3Keys148.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front3Test150 : p36_front3Keys150.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front3Test152 : p36_front3Keys152.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front3Test154 : p36_front3Keys154.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front3Test156 : p36_front3Keys156.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front3Test158 : p36_front3Keys158.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel
private def p36_front3Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front3Test160 : p36_front3Keys160.all (frontier36Test p36_front3 p36_front3Root p36_front3Ext) = true := by decide +kernel

theorem p36_front3_checked : Frontier36Checked p36_front3 p36_front3Root p36_front3Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front3Keys0 ++ p36_front3Keys2 ++ p36_front3Keys4 ++ p36_front3Keys6 ++ p36_front3Keys8 ++ p36_front3Keys10 ++ p36_front3Keys12 ++ p36_front3Keys14 ++ p36_front3Keys16 ++ p36_front3Keys18 ++ p36_front3Keys20 ++ p36_front3Keys22 ++ p36_front3Keys24 ++ p36_front3Keys26 ++ p36_front3Keys28 ++ p36_front3Keys30 ++ p36_front3Keys32 ++ p36_front3Keys34 ++ p36_front3Keys36 ++ p36_front3Keys38 ++ p36_front3Keys40 ++ p36_front3Keys42 ++ p36_front3Keys44 ++ p36_front3Keys46 ++ p36_front3Keys48 ++ p36_front3Keys50 ++ p36_front3Keys52 ++ p36_front3Keys54 ++ p36_front3Keys56 ++ p36_front3Keys58 ++ p36_front3Keys60 ++ p36_front3Keys62 ++ p36_front3Keys64 ++ p36_front3Keys66 ++ p36_front3Keys68 ++ p36_front3Keys70 ++ p36_front3Keys72 ++ p36_front3Keys74 ++ p36_front3Keys76 ++ p36_front3Keys78 ++ p36_front3Keys80 ++ p36_front3Keys82 ++ p36_front3Keys84 ++ p36_front3Keys86 ++ p36_front3Keys88 ++ p36_front3Keys90 ++ p36_front3Keys92 ++ p36_front3Keys94 ++ p36_front3Keys96 ++ p36_front3Keys98 ++ p36_front3Keys100 ++ p36_front3Keys102 ++ p36_front3Keys104 ++ p36_front3Keys106 ++ p36_front3Keys108 ++ p36_front3Keys110 ++ p36_front3Keys112 ++ p36_front3Keys114 ++ p36_front3Keys116 ++ p36_front3Keys118 ++ p36_front3Keys120 ++ p36_front3Keys122 ++ p36_front3Keys124 ++ p36_front3Keys126 ++ p36_front3Keys128 ++ p36_front3Keys130 ++ p36_front3Keys132 ++ p36_front3Keys134 ++ p36_front3Keys136 ++ p36_front3Keys138 ++ p36_front3Keys140 ++ p36_front3Keys142 ++ p36_front3Keys144 ++ p36_front3Keys146 ++ p36_front3Keys148 ++ p36_front3Keys150 ++ p36_front3Keys152 ++ p36_front3Keys154 ++ p36_front3Keys156 ++ p36_front3Keys158 ++ p36_front3Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front3Test0, p36_front3Test2, p36_front3Test4, p36_front3Test6, p36_front3Test8, p36_front3Test10, p36_front3Test12, p36_front3Test14, p36_front3Test16, p36_front3Test18, p36_front3Test20, p36_front3Test22, p36_front3Test24, p36_front3Test26, p36_front3Test28, p36_front3Test30, p36_front3Test32, p36_front3Test34, p36_front3Test36, p36_front3Test38, p36_front3Test40, p36_front3Test42, p36_front3Test44, p36_front3Test46, p36_front3Test48, p36_front3Test50, p36_front3Test52, p36_front3Test54, p36_front3Test56, p36_front3Test58, p36_front3Test60, p36_front3Test62, p36_front3Test64, p36_front3Test66, p36_front3Test68, p36_front3Test70, p36_front3Test72, p36_front3Test74, p36_front3Test76, p36_front3Test78, p36_front3Test80, p36_front3Test82, p36_front3Test84, p36_front3Test86, p36_front3Test88, p36_front3Test90, p36_front3Test92, p36_front3Test94, p36_front3Test96, p36_front3Test98, p36_front3Test100, p36_front3Test102, p36_front3Test104, p36_front3Test106, p36_front3Test108, p36_front3Test110, p36_front3Test112, p36_front3Test114, p36_front3Test116, p36_front3Test118, p36_front3Test120, p36_front3Test122, p36_front3Test124, p36_front3Test126, p36_front3Test128, p36_front3Test130, p36_front3Test132, p36_front3Test134, p36_front3Test136, p36_front3Test138, p36_front3Test140, p36_front3Test142, p36_front3Test144, p36_front3Test146, p36_front3Test148, p36_front3Test150, p36_front3Test152, p36_front3Test154, p36_front3Test156, p36_front3Test158, p36_front3Test160]

end Erdos151.Order67.Master
