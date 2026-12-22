import order67_lean.master.SecCheck

/-! Integer prices for the final order 28 cells with 34 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p34_sec3Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,7659643145,0,20494378354,0,0,[],[]⟩
 else ⟨0,0,0,0,86391014003,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,7659643145,0,9664003015,16025582287,0,[(10,10830375339)],[]⟩
 else (if j < 57 then ⟨0,0,-15319286291,0,7659643145,0,20494378354,0,0,[],[]⟩
 else ⟨-9579020411076,0,0,0,7659643145,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-21659840716,0,-15319286291,0,7659643145,0,13093411611,0,0,[(9,7400966743)],[]⟩
 else ⟨0,-1257230590240,0,0,7659643145,0,20494378354,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-9850705009180,0,0,7659643145,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1257230590240,0,0,7659643145,0,8530665044,15395248682,0,[(9,11963713310)],[]⟩
 else ⟨-15319286291,0,-30638572581,0,7659643145,0,14645916887,0,0,[(7,5848461467)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-4225287192776,0,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨-15319286291,0,-30638572581,0,7659643145,0,18664357567,0,0,[(8,5117403784)],[]⟩)
 else (if j < 117 then ⟨0,-1324835239637,-15319286291,0,7659643145,0,20494378354,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-8782258983657,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,12164158048,33061760,0,[(8,8330220306)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-1244274397606,0,0,7659643145,0,44579407419,0,0,[],[]⟩
 else ⟨0,-4556971790881,0,0,7659643145,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1244274397606,0,0,7659643145,0,8023798532,7486467470,0,[(8,12470579822)],[]⟩
 else (if j < 169 then ⟨-30638572581,0,-45957858872,0,7659643145,0,16676938391,0,0,[(4,3817439964)],[]⟩
 else ⟨-2440709453343,0,0,0,7659643145,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-30638572581,0,-45957858872,0,7659643145,0,25394976761,0,0,[(7,2181394265)],[]⟩
 else ⟨-15319286291,-1418352274301,-30638572581,0,7659643145,0,13671173309,0,0,[(6,6823205045)],[]⟩)
 else (if j < 174 then ⟨-3147730341916,-1418352274301,0,0,7659643145,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-15319286291,-1418352274301,-30638572581,0,7659643145,0,16576421303,0,0,[(7,3917957051)],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,20494378354,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-4052748778119,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,10177468519,5609668159,0,[(7,10316909836)],[]⟩)
 else (if j < 181 then ⟨0,-1231318204973,0,0,7659643145,0,20494378354,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-2832394051447,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1231318204973,0,0,7659643145,0,7659643145,0,0,[(7,13182595872)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-45957858872,0,-71676855726,0,7659643145,0,20494378354,0,0,[],[]⟩
 else ⟨-1548420583627,0,0,0,7659643145,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-45957858872,0,-61277145162,0,7659643145,0,37632614565,10399710564,0,[],[]⟩
 else (if j < 229 then ⟨-30638572581,-1497303378294,-45957858872,0,7659643145,0,17440426383,0,0,[(5,3053951971)],[]⟩
 else ⟨-30638572581,-6553451214867,0,0,7659643145,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-30638572581,-1497303378294,-45957858872,0,7659643145,0,25079309232,0,0,[(6,2544959976)],[]⟩
 else ⟨-15319286291,-1418352274301,-30638572581,0,7659643145,0,10259570786,0,0,[(4,10234807568)],[]⟩)
 else (if j < 234 then ⟨-15319286291,-3533206479067,0,0,7659643145,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-15319286291,-1418352274301,-30638572581,0,7659643145,0,15182002191,0,0,[(6,6823205045)],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,20494378354,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-2516245376273,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,7659643145,66463715649,0,[(6,22178736056)],[]⟩)
 else (if j < 241 then ⟨0,-1231318204973,0,0,7659643145,0,20494378354,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-2000105181731,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1231318204973,0,0,7659643145,0,7659643145,0,0,[(6,12834735209)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-61277145162,0,-112665612434,0,7659643145,0,20494378354,0,0,[],[]⟩
 else ⟨-1013047261797,0,0,0,7659643145,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-45957858872,-1583537447623,-71676855726,0,7659643145,0,20494378354,0,0,[],[]⟩
 else (if j < 288 then ⟨-998345864866,-1583537447623,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨-30638572581,-1497303378294,-45957858872,0,7659643145,0,16676938391,0,0,[(4,3817439964)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1031332916201,-1497303378294,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨-15319286291,-1418352274301,-30638572581,0,7659643145,0,7659643145,0,0,[(3,10399710564),(4,2435024645)],[]⟩)
 else (if j < 294 then ⟨-15319286291,-2189883843572,0,0,7659643145,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-15319286291,-1418352274301,-30638572581,0,7659643145,0,12544716083,38557392441,0,[(10,7949662271)],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,7659643145,0,0,[(5,13321740138)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1777993675350,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1324835239637,-15319286291,0,7659643145,0,7659643145,61738651399,0,[(10,12834735209)],[]⟩)
 else (if j < 301 then ⟨0,-1234715969395,0,0,7659643145,0,7659643145,0,0,[(5,15965406424)],[]⟩
 else (if j < 302 then ⟨0,-1524731859901,0,0,7659643145,0,0,0,0,[],[]⟩
 else ⟨0,-1234715969395,0,0,7659643145,0,7659643145,48520319968,0,[(10,12834735209)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨364006735347,0,-319080351195,16444814034,4049564320,7659643145,20494378354,0,0,[],[]⟩
 else ⟨116877647503,0,0,1698882211,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨379326021637,-1416808507554,-290233031330,16444814034,4049564320,7659643145,18759887376,0,0,[(7,1734490978)],[]⟩
 else (if j < 344 then ⟨1010052668059,-5706262643097,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨382654407150,-1350138437263,-289902371012,17943676631,2550701723,7659643145,18356138101,0,0,[(9,2138240253)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨1025371954350,-2622525735249,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨491718550541,-1006775450342,-157402013347,6225569494,14268808861,7659643145,34809865985,0,0,[],[]⟩)
 else (if j < 352 then ⟨1040691240641,-1552091982534,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else (if j < 353 then ⟨531940114806,-871357455685,-110954879588,3112784747,14268808861,7659643145,20494378354,0,0,[],[]⟩
 else ⟨1056010526931,-1009215463031,0,1698882211,0,7659643145,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨572161679071,-773292877989,-76958884817,0,20494378354,7659643145,22764200656,0,0,[],[]⟩
 else ⟨1071329813222,-677361836813,0,1698882211,0,7659643145,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-706279603241,-61639598526,0,20494378354,7659643145,22175089698,0,0,[(4,22641390729)],[]⟩
 else (if j < 392 then ⟨0,-451019657237,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨438845224819,0,-452687984857,20494378354,0,0,130192549960,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨370909139373,0,0,1698882211,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨486561025672,-1507411400175,-349718923776,16444814034,4049564320,0,80419967445,0,0,[],[]⟩
 else ⟨1144528480252,-4839278169568,0,1698882211,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨379644488569,-1422209854975,-289834947666,16405005667,4089372687,7659643145,45103324695,0,0,[(3,4073684525)],[]⟩
 else (if j < 404 then ⟨1010052668059,-2219817908084,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨476399264250,-1098617211719,-172721299637,6225569494,14268808861,7659643145,34070415641,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨1025371954350,-1346141547857,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨491718550541,-998972164289,-157402013347,6225569494,14268808861,7659643145,20853931512,0,0,[(3,24114998432)],[]⟩)
 else (if j < 412 then ⟨1040691240641,-877412280168,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else (if j < 413 then ⟨556842392780,-833498985077,-92278171107,0,20494378354,7659643145,20072750226,0,0,[(3,26151081386)],[]⟩
 else ⟨1056010526931,-590047005039,0,1698882211,0,7659643145,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨572161679071,-750831194339,-76958884817,0,18910129851,7659643145,16405889535,0,0,[(3,26912859175)],[]⟩
 else ⟨1071329813222,-393363726189,0,1698882211,0,7659643145,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-693348818933,-62356149121,119425099,17206456249,7659643145,9854405111,0,0,[(3,27674636963)],[]⟩
 else (if j < 452 then ⟨0,-248498730928,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨445893763337,-1683040513207,-435066638561,19613311039,881067315,0,104607076113,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-910871645172,-6591574604106,0,256708987103,0,0,0,0,0,[],[]⟩
 else ⟨571824052090,-1279215209005,-221824384148,5786935732,14707442623,0,62647769764,0,0,[],[]⟩)
 else (if j < 460 then ⟨1144528480252,-1816325671320,0,1698882211,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨510884533908,-1067576861771,-138236029979,0,20494378354,7659643145,36206746580,0,0,[(2,22954166218)],[]⟩
 else ⟨1159847766543,-1061368149795,0,1698882211,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨526203820199,-981342792443,-122916743688,0,20494378354,7659643145,14841716559,0,0,[(2,30001965695)],[]⟩
 else ⟨1025371954350,-748564298617,0,1698882211,0,7659643145,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨541523106490,-895108723114,-107597457398,0,20494378354,7659643145,7659643145,0,0,[(2,26391886870)],[]⟩
 else (if j < 472 then ⟨1040691240641,-532604458749,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨556842392780,-820542792443,-92278171107,0,20494378354,7659643145,7659643145,0,0,[(2,19613311039)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨1056010526931,-360601366378,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else ⟨572161679071,-762904474452,-76958884817,0,20494378354,7659643145,7659643145,0,0,[(2,12834735209)],[]⟩)
 else (if j < 480 then ⟨1071329813222,-233365075744,0,1698882211,0,7659643145,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-705402180461,-61639598526,0,20494378354,7540218046,14677069174,0,0,[(2,5817309180)],[]⟩
 else ⟨0,-134108036196,0,1698882211,0,7659643145,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-1218245752818,-203231175348,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨-82006972832,-4111257718566,0,153100903060,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-1124585272473,-162242418640,0,0,0,20494378354,0,0,[],[]⟩
 else (if j < 520 then ⟨1144528480252,-908674838570,0,1698882211,0,0,0,0,0,[],[]⟩
 else ⟨0,-1030924792128,-138236029979,0,0,0,20494378354,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨1159847766543,-584369405614,0,1698882211,0,0,0,0,0,[],[]⟩
 else ⟨0,-937264311783,-122916743688,0,0,0,20494378354,0,0,[],[]⟩)
 else (if j < 528 then ⟨1027441295881,-412601666929,0,0,0,7659643145,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-852724266350,-107597457398,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨1042760582172,-278284015399,0,0,0,7659643145,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-767890048148,-92278171107,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨1058079868462,-175460093626,0,0,0,7659643145,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-700988756708,-76958884817,0,0,0,20494378354,0,0,[],[]⟩
 else (if j < 540 then ⟨577538293766,-32529723101,0,0,0,7659643145,0,0,0,[],[]⟩
 else ⟨0,-661038294964,-61639598526,0,0,0,20494378354,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-28148673735,0,0,0,7659643145,0,0,0,[],[]⟩
 else ⟨-221490154923,-4535984396322,0,170536300822,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-1130509977029,-162242418640,0,0,0,20494378354,0,0,[],[]⟩
 else (if j < 580 then ⟨971375769125,-766054392662,0,17358404017,0,2992283543,0,0,0,[],[]⟩
 else ⟨0,-1036849496683,-138236029979,0,0,0,20494378354,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨1170041059810,-299037271386,0,0,12103472263,0,0,0,0,[],[]⟩
 else ⟨0,-943189016338,-122916743688,0,0,0,20494378354,0,0,[],[]⟩)
 else (if j < 588 then ⟨1027441295881,-226187572789,0,0,7482318880,7659643145,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-849528535993,-107597457398,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨1071117706056,-153337874191,0,0,8298763736,6478096317,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-771977513416,-92278171107,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨1003956746036,-101243708729,0,0,18531839613,6779087569,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-715908320616,-76958884817,0,0,0,20494378354,0,0,[],[]⟩
 else (if j < 600 then ⟨1073399154753,-57263443792,0,0,12316869584,7659643145,0,0,0,[],[]⟩
 else ⟨0,-690000000000,-61639598526,0,0,0,20494378354,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-2149651785,0,119425099,8724643504,7659643145,0,0,0,[],[]⟩
 else ⟨1163311439144,-647108092769,0,11650149255,10966869736,0,0,0,0,[],[⟨1,2,122,16398849207⟩]⟩)
 else (if j < 641 then ⟨0,-1042774201239,-138236029979,0,0,0,20494378354,0,0,[],[]⟩
 else (if j < 644 then ⟨1303033646471,-270137276437,0,0,0,0,0,0,0,[],[⟨1,2,122,22165431110⟩]⟩
 else ⟨0,-949113720894,-122916743688,0,0,0,20494378354,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1231201154829,-244484313216,0,0,0,0,0,0,0,[],[⟨2,1,286,15280269576⟩]⟩
 else ⟨0,-855453240549,-107597457398,0,0,0,20494378354,0,0,[],[]⟩)
 else (if j < 652 then ⟨1107241370308,-183363234912,0,0,0,6478096317,0,0,0,[],[⟨2,1,286,12041221418⟩]⟩
 else (if j < 653 then ⟨0,-786897077324,-93464104565,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨1212510847168,-98253694200,0,0,0,2099852521,0,0,0,[],[⟨2,1,286,12836326302⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-730827884524,-88362701119,0,0,0,20494378354,0,0,[],[]⟩
 else ⟨1079874014096,-56487336877,0,0,0,3901643027,0,0,0,[],[⟨2,1,286,13071802734⟩]⟩)
 else (if j < 661 then ⟨0,-720000000000,-83261297673,0,0,0,20494378354,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-65211221602,0,0,7532511070,4923299020,0,0,0,[],[⟨2,1,286,11984519604⟩]⟩
 else ⟨1232385749587,-311723448881,0,0,0,0,0,0,0,[],[⟨1,1,162,31172344888⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨1247705035877,-249378759105,0,0,0,0,0,0,0,[],[⟨1,1,162,31172344888⟩]⟩
 else ⟨1258999890983,-197095147291,0,0,3018323389,0,0,0,0,[],[⟨1,1,162,29160129296⟩]⟩)
 else (if j < 717 then ⟨1268065476345,-144811535477,0,0,0,0,0,0,0,[],[⟨1,1,162,33184560481⟩]⟩
 else (if j < 721 then ⟨1061199279670,-171154244595,0,1430194283,42024107436,0,0,0,0,[],[]⟩
 else ⟨0,-126623893108,0,0,42566116449,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-355260611753,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨1192643311437,-368825656866,0,0,0,0,0,0,0,[],[⟨1,2,186,43117034664⟩]⟩
 else ⟨1177509590164,-390226737889,0,3806625945,0,0,0,0,0,[],[⟨1,2,186,43117034664⟩]⟩))
 else (if j < 777 then ⟨1138981558665,-367621624337,0,1509161694,0,0,0,0,0,[],[⟨1,2,186,52145413639⟩]⟩
 else (if j < 781 then ⟨900388855381,-310896338749,0,3138565741,0,0,0,0,0,[],[⟨1,2,186,49822523715⟩]⟩
 else ⟨0,-269004369153,0,3138565741,0,176213463,0,0,0,[],[⟨1,2,186,46654026710⟩]⟩))))))))

def p34_sec3 : Book := ⟨34,true,false,11551134831559,-11749177904358,736990274619,0,614478501632,-16596698350083,7659643145,1698882211,⟨101,21,14,1,0,0,0,0⟩,p34_sec3Rates⟩
def p34_sec3Root : AcrossRates := ⟨0,6186302653,181046025523,-41660869980,-61863026529,185589079586,5,24⟩

theorem p34_sec3_upper : weightedUpper p34_sec3 = -42215046665 := by decide +kernel

theorem p34_sec3_private : PrivOK p34_sec3 := by
  have a : groups.all (fun p => (p34_sec3.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_sec3Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_sec3Test0 : p34_sec3Keys0.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_sec3Test2 : p34_sec3Keys2.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_sec3Test4 : p34_sec3Keys4.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_sec3Test6 : p34_sec3Keys6.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_sec3Test8 : p34_sec3Keys8.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_sec3Test10 : p34_sec3Keys10.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_sec3Test12 : p34_sec3Keys12.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_sec3Test14 : p34_sec3Keys14.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_sec3Test16 : p34_sec3Keys16.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_sec3Test18 : p34_sec3Keys18.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_sec3Test20 : p34_sec3Keys20.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_sec3Test22 : p34_sec3Keys22.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_sec3Test24 : p34_sec3Keys24.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_sec3Test26 : p34_sec3Keys26.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_sec3Test28 : p34_sec3Keys28.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_sec3Test30 : p34_sec3Keys30.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_sec3Test32 : p34_sec3Keys32.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_sec3Test34 : p34_sec3Keys34.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_sec3Test36 : p34_sec3Keys36.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_sec3Test38 : p34_sec3Keys38.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_sec3Test40 : p34_sec3Keys40.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_sec3Test42 : p34_sec3Keys42.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_sec3Test44 : p34_sec3Keys44.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_sec3Test46 : p34_sec3Keys46.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_sec3Test48 : p34_sec3Keys48.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_sec3Test50 : p34_sec3Keys50.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_sec3Test52 : p34_sec3Keys52.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_sec3Test54 : p34_sec3Keys54.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_sec3Test56 : p34_sec3Keys56.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_sec3Test58 : p34_sec3Keys58.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_sec3Test60 : p34_sec3Keys60.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_sec3Test62 : p34_sec3Keys62.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_sec3Test64 : p34_sec3Keys64.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_sec3Test66 : p34_sec3Keys66.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_sec3Test68 : p34_sec3Keys68.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_sec3Test70 : p34_sec3Keys70.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_sec3Test72 : p34_sec3Keys72.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_sec3Test74 : p34_sec3Keys74.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_sec3Test76 : p34_sec3Keys76.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_sec3Test78 : p34_sec3Keys78.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_sec3Test80 : p34_sec3Keys80.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_sec3Test82 : p34_sec3Keys82.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_sec3Test84 : p34_sec3Keys84.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_sec3Test86 : p34_sec3Keys86.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_sec3Test88 : p34_sec3Keys88.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_sec3Test90 : p34_sec3Keys90.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_sec3Test92 : p34_sec3Keys92.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_sec3Test94 : p34_sec3Keys94.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_sec3Test96 : p34_sec3Keys96.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_sec3Test98 : p34_sec3Keys98.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_sec3Test100 : p34_sec3Keys100.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_sec3Test102 : p34_sec3Keys102.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_sec3Test104 : p34_sec3Keys104.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_sec3Test106 : p34_sec3Keys106.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_sec3Test108 : p34_sec3Keys108.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_sec3Test110 : p34_sec3Keys110.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_sec3Test112 : p34_sec3Keys112.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_sec3Test114 : p34_sec3Keys114.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_sec3Test116 : p34_sec3Keys116.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_sec3Test118 : p34_sec3Keys118.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_sec3Test120 : p34_sec3Keys120.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_sec3Test122 : p34_sec3Keys122.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_sec3Test124 : p34_sec3Keys124.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_sec3Test126 : p34_sec3Keys126.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_sec3Test128 : p34_sec3Keys128.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_sec3Test130 : p34_sec3Keys130.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_sec3Test132 : p34_sec3Keys132.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_sec3Test134 : p34_sec3Keys134.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_sec3Test136 : p34_sec3Keys136.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_sec3Test138 : p34_sec3Keys138.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_sec3Test140 : p34_sec3Keys140.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_sec3Test142 : p34_sec3Keys142.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_sec3Test144 : p34_sec3Keys144.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_sec3Test146 : p34_sec3Keys146.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_sec3Test148 : p34_sec3Keys148.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_sec3Test150 : p34_sec3Keys150.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_sec3Test152 : p34_sec3Keys152.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_sec3Test154 : p34_sec3Keys154.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_sec3Test156 : p34_sec3Keys156.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_sec3Test158 : p34_sec3Keys158.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel
private def p34_sec3Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_sec3Test160 : p34_sec3Keys160.all (secTest p34_sec3 p34_sec3Root false 0) = true := by decide +kernel

theorem p34_sec3_checked : SecChecked p34_sec3 p34_sec3Root false 0 := by
  apply sec_of_test
  rw [show groups = p34_sec3Keys0 ++ p34_sec3Keys2 ++ p34_sec3Keys4 ++ p34_sec3Keys6 ++ p34_sec3Keys8 ++ p34_sec3Keys10 ++ p34_sec3Keys12 ++ p34_sec3Keys14 ++ p34_sec3Keys16 ++ p34_sec3Keys18 ++ p34_sec3Keys20 ++ p34_sec3Keys22 ++ p34_sec3Keys24 ++ p34_sec3Keys26 ++ p34_sec3Keys28 ++ p34_sec3Keys30 ++ p34_sec3Keys32 ++ p34_sec3Keys34 ++ p34_sec3Keys36 ++ p34_sec3Keys38 ++ p34_sec3Keys40 ++ p34_sec3Keys42 ++ p34_sec3Keys44 ++ p34_sec3Keys46 ++ p34_sec3Keys48 ++ p34_sec3Keys50 ++ p34_sec3Keys52 ++ p34_sec3Keys54 ++ p34_sec3Keys56 ++ p34_sec3Keys58 ++ p34_sec3Keys60 ++ p34_sec3Keys62 ++ p34_sec3Keys64 ++ p34_sec3Keys66 ++ p34_sec3Keys68 ++ p34_sec3Keys70 ++ p34_sec3Keys72 ++ p34_sec3Keys74 ++ p34_sec3Keys76 ++ p34_sec3Keys78 ++ p34_sec3Keys80 ++ p34_sec3Keys82 ++ p34_sec3Keys84 ++ p34_sec3Keys86 ++ p34_sec3Keys88 ++ p34_sec3Keys90 ++ p34_sec3Keys92 ++ p34_sec3Keys94 ++ p34_sec3Keys96 ++ p34_sec3Keys98 ++ p34_sec3Keys100 ++ p34_sec3Keys102 ++ p34_sec3Keys104 ++ p34_sec3Keys106 ++ p34_sec3Keys108 ++ p34_sec3Keys110 ++ p34_sec3Keys112 ++ p34_sec3Keys114 ++ p34_sec3Keys116 ++ p34_sec3Keys118 ++ p34_sec3Keys120 ++ p34_sec3Keys122 ++ p34_sec3Keys124 ++ p34_sec3Keys126 ++ p34_sec3Keys128 ++ p34_sec3Keys130 ++ p34_sec3Keys132 ++ p34_sec3Keys134 ++ p34_sec3Keys136 ++ p34_sec3Keys138 ++ p34_sec3Keys140 ++ p34_sec3Keys142 ++ p34_sec3Keys144 ++ p34_sec3Keys146 ++ p34_sec3Keys148 ++ p34_sec3Keys150 ++ p34_sec3Keys152 ++ p34_sec3Keys154 ++ p34_sec3Keys156 ++ p34_sec3Keys158 ++ p34_sec3Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_sec3Test0, p34_sec3Test2, p34_sec3Test4, p34_sec3Test6, p34_sec3Test8, p34_sec3Test10, p34_sec3Test12, p34_sec3Test14, p34_sec3Test16, p34_sec3Test18, p34_sec3Test20, p34_sec3Test22, p34_sec3Test24, p34_sec3Test26, p34_sec3Test28, p34_sec3Test30, p34_sec3Test32, p34_sec3Test34, p34_sec3Test36, p34_sec3Test38, p34_sec3Test40, p34_sec3Test42, p34_sec3Test44, p34_sec3Test46, p34_sec3Test48, p34_sec3Test50, p34_sec3Test52, p34_sec3Test54, p34_sec3Test56, p34_sec3Test58, p34_sec3Test60, p34_sec3Test62, p34_sec3Test64, p34_sec3Test66, p34_sec3Test68, p34_sec3Test70, p34_sec3Test72, p34_sec3Test74, p34_sec3Test76, p34_sec3Test78, p34_sec3Test80, p34_sec3Test82, p34_sec3Test84, p34_sec3Test86, p34_sec3Test88, p34_sec3Test90, p34_sec3Test92, p34_sec3Test94, p34_sec3Test96, p34_sec3Test98, p34_sec3Test100, p34_sec3Test102, p34_sec3Test104, p34_sec3Test106, p34_sec3Test108, p34_sec3Test110, p34_sec3Test112, p34_sec3Test114, p34_sec3Test116, p34_sec3Test118, p34_sec3Test120, p34_sec3Test122, p34_sec3Test124, p34_sec3Test126, p34_sec3Test128, p34_sec3Test130, p34_sec3Test132, p34_sec3Test134, p34_sec3Test136, p34_sec3Test138, p34_sec3Test140, p34_sec3Test142, p34_sec3Test144, p34_sec3Test146, p34_sec3Test148, p34_sec3Test150, p34_sec3Test152, p34_sec3Test154, p34_sec3Test156, p34_sec3Test158, p34_sec3Test160]

end Erdos151.Order67.Master
