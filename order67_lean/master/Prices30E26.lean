import order67_lean.master.MiddleRows

/-! Integer prices for H = 30, with 26 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p30_e26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,597469333,0,1667325396,0,0,[(10,600288011)],[]⟩
 else ⟨0,0,0,0,2587784517,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-360523954,152373604,597469333,0,750320695,0,642654267,[(10,2606567030)],[]⟩
 else (if j < 57 then ⟨0,0,-1425179706,0,597469333,0,1709293110,0,0,[(10,514156033)],[]⟩
 else ⟨-214239049255,0,0,0,597469333,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-6464535391,0,-1580016661,120417883,597469333,0,750320695,0,0,[(9,2827338180)],[]⟩
 else ⟨0,-97962615764,0,0,597469333,0,910238273,0,0,[(9,625711767)],[]⟩)
 else (if j < 62 then ⟨0,-217108844771,0,0,597469333,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-32813325320,-579678866,152851361,597469333,0,750320695,0,643132024,[(9,2878518045)],[]⟩
 else ⟨-1500641389,0,-2850359412,0,597469333,0,1725277449,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-94820138256,0,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-2723452279,0,-3366584303,152851361,597469333,0,950344093,0,0,[(8,585605947)],[]⟩)
 else (if j < 117 then ⟨0,-84372224477,-1425179706,0,597469333,0,939689275,0,0,[(8,596260765)],[]⟩
 else (if j < 118 then ⟨0,-192989990211,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-1001751594,-39608914759,-1823200402,125218949,597469333,0,750320695,0,615499612,[(8,785629345)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-30334475683,0,0,597469333,0,1536656559,0,0,[(8,657491461)],[]⟩
 else ⟨0,-98169851955,0,0,597469333,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-31799659541,-489234025,117268561,622706783,0,750320695,0,632786674,[(8,785629345)],[]⟩
 else (if j < 169 then ⟨-3001282778,0,-4275539118,0,597469333,0,1690294943,0,0,[],[]⟩
 else ⟨-55013834589,0,0,0,597469333,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-3374271482,0,-4138533671,46623588,597469333,0,897603438,0,0,[(7,638346602)],[]⟩
 else ⟨-1500641389,-69247991022,-2850359412,0,597469333,0,977554849,0,0,[(7,558395191)],[]⟩)
 else (if j < 174 then ⟨-67029382634,-34812370381,0,0,597469333,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-2540801517,-45397661937,-3352648191,130020016,597469333,0,750320695,0,0,[(7,3489467369)],[]⟩
 else ⟨0,-33059465687,-1425179706,0,597469333,0,1421077554,0,0,[(7,628373130)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-86350383766,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-1040160127,-34619705878,-2066384143,130020016,597469333,0,780846191,0,620300679,[(7,3579290402)],[]⟩)
 else (if j < 181 then ⟨0,-29990539074,0,0,597469333,0,1364883121,0,0,[(7,698351069)],[]⟩
 else (if j < 182 then ⟨0,-58843466472,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨0,-31276803122,-643132024,107188671,643132024,0,750320695,0,643132024,[(7,785629345)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-4501924168,0,-5700718824,0,599397328,0,1558491984,0,0,[(7,303945436)],[]⟩
 else ⟨-35110682756,0,0,0,597469333,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-4873638853,0,-5638219547,46464336,597469333,0,1077593947,0,0,[(7,458356093)],[]⟩
 else (if j < 229 then ⟨-3001282778,-39275327444,-4275539118,0,597469333,0,1317123994,0,0,[(6,483337647)],[]⟩
 else ⟨-3001282778,-135748432754,0,0,597469333,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-4041442906,-52764830650,-4853289581,130020016,597469333,0,750320695,0,0,[(6,785629345)],[]⟩
 else ⟨-1500641389,-40813466890,-2850359412,0,597469333,0,946401352,0,0,[(6,589548687)],[]⟩)
 else (if j < 234 then ⟨-1500641389,-73030274188,0,0,597469333,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2540801517,-37718281701,-3567025533,130020016,597469333,0,862968982,0,620300679,[(6,672981057)],[]⟩
 else ⟨-9532911290,-32715529078,-1425179706,0,597469333,0,864760424,0,0,[(6,671189616)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-51123793740,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-900955800,-34066962779,-2176358239,112619475,597469333,0,750320695,0,579094064,[(6,785629345)],[]⟩)
 else (if j < 241 then ⟨0,-29646602466,0,0,597469333,0,1047127552,0,0,[(6,752830545)],[]⟩
 else (if j < 242 then ⟨0,-39420232821,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨0,-31009524047,-858464879,102387604,635181636,0,750320695,538155144,614325624,[(6,785629345)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-6360041896,0,-7860683285,44684542,705636152,0,1451259485,0,0,[(5,255591569)],[]⟩
 else ⟨-23168791656,0,0,0,597469333,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-4501924168,-42347227523,-5942986167,0,720531000,0,991215019,0,0,[(3,191791398),(5,352943623)],[]⟩
 else (if j < 288 then ⟨-4501924168,-102625729858,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-3001282778,-38917199649,-4501924168,0,750320695,0,750320695,0,0,[(2,274605634),(5,511023711)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-3001282778,-58209523221,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-1500641389,-36035181271,-3001282778,0,750320695,0,750320695,0,0,[(5,785629345)],[]⟩)
 else (if j < 294 then ⟨-1500641389,-42403693416,0,0,597469333,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-2489053804,-37633999947,-3742592090,123551552,610406261,0,750320695,0,626769143,[(10,785629345)],[]⟩
 else ⟨0,-32608126032,-1500641389,0,750320695,0,750320695,0,0,[(5,785629345)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-9460570702,-31385315143,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨-857509365,-34108767421,-2358150755,107188671,643132024,0,750320695,0,643132024,[(10,785629345)],[]⟩)
 else (if j < 301 then ⟨0,-29302665857,0,0,712589853,0,750320695,0,0,[(5,785629345)],[]⟩
 else (if j < 302 then ⟨0,-27958259904,0,0,597469333,0,0,0,0,[],[]⟩
 else ⟨0,-31125861168,-1186043433,118604343,620300679,0,750320695,0,631716351,[(10,785629345)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4139321536,0,-20226286121,1059742057,476207983,597469333,2136688952,0,0,[],[]⟩
 else ⟨-12895049406,0,0,107188671,0,597469333,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨6851862739,-34266583113,-17191904544,898821870,637128170,597469333,1684522960,0,0,[(4,444301767)],[]⟩
 else (if j < 344 then ⟨12165793039,-145660348491,0,122301321,0,597469333,0,0,0,[],[]⟩
 else ⟨8578889178,-30742353932,-15389416421,861091028,674859011,597469333,1384435031,0,0,[(4,642224844)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨13360731706,-71635834425,0,107188671,0,597469333,0,0,0,[],[]⟩
 else ⟨10607762350,-26928080671,-13285081566,785629345,750320695,597469333,1185225840,0,0,[(4,934475025)],[]⟩)
 else (if j < 352 then ⟨14555670373,-46255046525,0,107188671,0,597469333,0,0,0,[],[]⟩
 else (if j < 353 then ⟨12892061872,-22557249406,-11140100314,678239368,857710672,597469333,1132823131,0,0,[(4,1287022073)],[]⟩
 else ⟨15750609039,-32967183242,0,107188671,0,597469333,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨14794445669,-18723026820,-8688855587,618588857,769186115,597469333,887016303,0,0,[(4,1223870322)],[]⟩
 else ⟨16945547706,-24516489805,0,107188671,0,597469333,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-11479327072,-4237766504,263832571,918464906,597469333,852671775,0,0,[(4,1783878153)],[]⟩
 else (if j < 392 then ⟨0,-18484381292,0,107188671,0,597469333,0,0,0,[],[]⟩
 else ⟨13291367574,0,-23398201613,932527506,603422534,0,2101630719,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-6330806737,0,0,107188671,0,597469333,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5949810931,-35699017984,-18169418035,833430883,702519157,597469333,1858732737,0,0,[(3,224903842)],[]⟩
 else ⟨10488972189,-121590033942,0,266035725,0,597469333,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨7757402938,-31629558278,-16286364344,785629345,750320695,597469333,1457646182,0,0,[(3,563244860)],[]⟩
 else (if j < 404 then ⟨11860090317,-61492916982,0,203183445,0,597469333,0,0,0,[],[]⟩
 else ⟨9182582644,-28705055702,-14785722955,785629345,750320695,597469333,1220216704,0,0,[(3,837850494)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨13055028983,-39527619588,0,107188671,0,597469333,0,0,0,[],[]⟩
 else ⟨12140922558,-23534054154,-12135211410,593984319,941965721,597469333,1162730103,0,0,[(3,1441792278)],[]⟩)
 else (if j < 412 then ⟨14249967650,-28715487599,0,107188671,0,597469333,0,0,0,[],[]⟩
 else (if j < 413 then ⟨13969384643,-20746626106,-10332108237,543574022,992376018,597469333,921687924,0,0,[(2,677978774),(3,1149908540)],[]⟩
 else ⟨15444906317,-21750232939,0,107188671,0,597469333,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨16339148289,-16125938946,-7429208741,425501029,936993973,597469333,750320695,0,0,[(2,560034493),(3,1385968718)],[]⟩
 else ⟨16639844984,-16788403307,0,107188671,0,597469333,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-10163884103,-3613002777,185737105,957512639,597469333,922723502,0,0,[(3,1932846773)],[]⟩
 else (if j < 452 then ⟨0,-11486753779,0,0,107188671,597469333,0,0,0,[],[]⟩
 else ⟨17761820473,-28332115009,-17601825759,373720894,1162229146,0,2105441358,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨8990764506,-93431631384,0,275164223,0,597469333,0,0,0,[],[]⟩
 else ⟨17157037283,-24687740256,-15315555024,373720894,1162229146,126872681,1485437119,0,0,[(2,272839141)],[]⟩)
 else (if j < 460 then ⟨10173651657,-50842999445,0,305450792,0,597469333,0,0,0,[],[]⟩
 else (if j < 461 then ⟨15784503386,-23248911674,-13814913635,373720894,1162229146,301729781,896640464,0,0,[(2,1034461793)],[]⟩
 else ⟨16912784906,-30149585474,0,107188671,0,364478298,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨16143178091,-21160879867,-12314272246,373720894,1162229146,368386344,750320695,0,0,[(2,1498752516)],[]⟩
 else ⟨12749326261,-23713471261,0,107188671,0,597469333,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨15871511274,-19889801238,-11051230830,413320889,1122629151,454639254,750320695,0,0,[(2,1563960170)],[]⟩
 else (if j < 472 then ⟨13944264928,-18383719516,0,107188671,0,597469333,0,0,0,[],[]⟩
 else ⟨14023055577,-20245573374,-10265019568,536865155,992376018,597469333,906466961,0,0,[(2,1630629972)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨15139203595,-14432238797,0,107188671,0,597469333,0,0,0,[],[]⟩
 else ⟨15720363203,-17503522665,-8080455332,418405436,1117544604,597469333,824206044,0,0,[(2,1560908555)],[]⟩)
 else (if j < 480 then ⟨16334142262,-11268341522,0,107188671,0,597469333,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-12600735424,-4907819058,257163886,1102649756,597469333,1049264789,0,0,[(2,1477827087)],[]⟩
 else ⟨0,-7471202857,0,0,107188671,597469333,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-20095308683,-14441504116,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨7974164247,-57562796454,0,1597177922,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-16695070504,-12604574303,0,0,0,1535950040,0,0,[],[]⟩
 else (if j < 520 then ⟨21983566570,-18399357294,0,0,0,12075047,0,0,0,[],[]⟩
 else ⟨0,-13294832324,-10767644490,0,0,0,1535950040,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨19166927218,-14367916336,0,0,0,262490049,0,0,0,[],[]⟩
 else ⟨0,-10243475732,-9002251861,0,0,0,1535950040,0,0,[],[]⟩)
 else (if j < 528 then ⟨15078277131,-11697157388,0,0,0,487692100,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7473863384,-7807313195,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨13638562205,-10510476922,0,30830675,0,597469333,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-5163582838,-6612374528,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨12055278351,-7170301691,0,0,0,597469333,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-3968644171,-5417435861,0,0,0,1535950040,0,0,[],[]⟩
 else (if j < 540 then ⟨316769575,-4138433211,0,0,0,597469333,0,0,0,[],[]⟩
 else ⟨0,-2773705504,-4222497194,0,0,0,1535950040,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4388870788,0,0,0,597469333,0,0,0,[],[]⟩
 else ⟨10403901357,-50273585122,0,1293460783,1266128474,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-16014459610,-13132239445,0,0,0,1535950040,0,0,[],[]⟩
 else (if j < 580 then ⟨21983566570,-15435419510,0,0,1222599121,12075047,0,0,0,[],[]⟩
 else ⟨0,-12614221430,-11295309632,0,0,0,1535950040,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨21200331732,-10530414993,0,0,775644482,150100956,0,0,0,[],[]⟩
 else ⟨0,-9213983251,-9458379820,0,0,0,1535950040,0,0,[],[]⟩)
 else (if j < 588 then ⟨20848916542,-8644921980,0,0,794173548,231984918,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-6381510840,-8112060403,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨21018014764,-6732994441,0,20770415,738856257,277254530,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-3968644171,-6917121736,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨22403400621,-3311032633,0,6852693,527601810,269319230,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2773705504,-5722183069,0,0,0,1535950040,0,0,[],[]⟩
 else (if j < 600 then ⟨11417270193,-6092918437,0,0,694262802,597469333,0,0,0,[],[]⟩
 else ⟨0,-1578766837,-4527244402,0,0,0,1535950040,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-2006049163,0,0,0,597469333,0,0,0,[],[]⟩
 else ⟨23687707540,-16096448410,0,0,0,0,0,0,0,[],[⟨2,1,286,571846672⟩,⟨1,1,136,144020850⟩]⟩)
 else (if j < 641 then ⟨0,-11933610536,-12040819909,0,0,0,1535950040,0,0,[],[]⟩
 else (if j < 644 then ⟨25124858836,-12977672870,0,0,0,198221,0,0,0,[],[⟨2,1,286,648784533⟩]⟩
 else ⟨0,-8533372357,-10502447678,0,0,0,1535950040,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨25811995263,-9951884731,0,0,0,61777706,0,0,0,[],[⟨2,1,286,591103942⟩]⟩
 else ⟨0,-5289158296,-8964075447,0,0,0,1535950040,0,0,[],[]⟩)
 else (if j < 652 then ⟨24094664572,-7463913548,0,0,0,201479787,0,0,0,[],[⟨2,1,286,521252902⟩]⟩
 else (if j < 653 then ⟨0,-2773705504,-7425703216,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨22758953342,-4608292389,0,0,157594504,255085048,0,0,0,[],[⟨2,1,286,365446506⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1578766837,-6026930278,0,0,0,1535950040,0,0,[],[]⟩
 else ⟨18516691169,-3600890694,0,0,0,339493966,0,0,0,[],[⟨2,1,286,444243758⟩]⟩)
 else (if j < 661 then ⟨0,-383828170,-4831991611,0,0,0,1535950040,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-5204383835,0,0,838629902,546176272,0,0,0,[],[]⟩
 else ⟨25056673348,-12439855913,0,0,304901536,0,0,0,0,[],[⟨1,1,162,939084056⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨26074209039,-10068134548,0,0,395429449,9798557,0,0,0,[],[⟨1,1,162,850382567⟩]⟩
 else ⟨26609612322,-8763518368,0,0,833188564,20142633,0,0,0,[],[⟨1,1,162,520614876⟩]⟩)
 else (if j < 717 then ⟨24999996806,-4505436631,0,0,987886889,131619576,0,0,0,[],[]⟩
 else (if j < 721 then ⟨21190125282,-5420615554,0,0,1171069478,238884489,0,0,0,[],[]⟩
 else ⟨0,-6270892788,0,0,1307174655,320485342,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨21950428232,-18970362536,0,65314322,0,0,0,0,0,[],[⟨1,2,186,1740281880⟩]⟩
 else (if j < 769 then ⟨22380967882,-18877885074,0,151001183,0,0,0,0,0,[],[⟨1,2,186,1804383022⟩]⟩
 else ⟨23552593829,-14002797337,0,21771441,0,0,0,0,0,[],[⟨1,2,186,1803190492⟩]⟩))
 else (if j < 777 then ⟨22240798818,-11519014738,0,0,0,0,0,0,0,[],[⟨1,2,186,1834644798⟩]⟩
 else (if j < 781 then ⟨19661366015,-11369439043,0,0,0,34008589,0,0,0,[],[⟨1,2,186,1970827727⟩]⟩
 else ⟨0,-12478708189,0,0,0,13228723,0,0,0,[],[⟨1,2,186,2251716599⟩]⟩))))))))

def p30_e26 : Book := ⟨30,true,false,-21769021008,-310534142009,7249936244,21835496695,2781818182,617802354628,597469333,107188671,⟨237,18,14,1,0,0,1,0⟩,p30_e26Rates⟩
def p30_e26Root : RootRates := ⟨119979546,1919672732,32⟩

theorem p30_e26_upper : weightedUpper p30_e26 = -98168254733 := by decide +kernel

theorem p30_e26_private : PrivOK p30_e26 := by
  have a : groups.all (fun p => (p30_e26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p30_e26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p30_e26Test0 : p30_e26Keys0.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p30_e26Test2 : p30_e26Keys2.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p30_e26Test4 : p30_e26Keys4.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p30_e26Test6 : p30_e26Keys6.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p30_e26Test8 : p30_e26Keys8.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p30_e26Test10 : p30_e26Keys10.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p30_e26Test12 : p30_e26Keys12.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p30_e26Test14 : p30_e26Keys14.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p30_e26Test16 : p30_e26Keys16.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p30_e26Test18 : p30_e26Keys18.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p30_e26Test20 : p30_e26Keys20.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p30_e26Test22 : p30_e26Keys22.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p30_e26Test24 : p30_e26Keys24.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p30_e26Test26 : p30_e26Keys26.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p30_e26Test28 : p30_e26Keys28.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p30_e26Test30 : p30_e26Keys30.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p30_e26Test32 : p30_e26Keys32.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p30_e26Test34 : p30_e26Keys34.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p30_e26Test36 : p30_e26Keys36.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p30_e26Test38 : p30_e26Keys38.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p30_e26Test40 : p30_e26Keys40.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p30_e26Test42 : p30_e26Keys42.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p30_e26Test44 : p30_e26Keys44.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p30_e26Test46 : p30_e26Keys46.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p30_e26Test48 : p30_e26Keys48.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p30_e26Test50 : p30_e26Keys50.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p30_e26Test52 : p30_e26Keys52.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p30_e26Test54 : p30_e26Keys54.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p30_e26Test56 : p30_e26Keys56.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p30_e26Test58 : p30_e26Keys58.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p30_e26Test60 : p30_e26Keys60.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p30_e26Test62 : p30_e26Keys62.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p30_e26Test64 : p30_e26Keys64.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p30_e26Test66 : p30_e26Keys66.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p30_e26Test68 : p30_e26Keys68.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p30_e26Test70 : p30_e26Keys70.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p30_e26Test72 : p30_e26Keys72.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p30_e26Test74 : p30_e26Keys74.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p30_e26Test76 : p30_e26Keys76.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p30_e26Test78 : p30_e26Keys78.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p30_e26Test80 : p30_e26Keys80.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p30_e26Test82 : p30_e26Keys82.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p30_e26Test84 : p30_e26Keys84.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p30_e26Test86 : p30_e26Keys86.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p30_e26Test88 : p30_e26Keys88.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p30_e26Test90 : p30_e26Keys90.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p30_e26Test92 : p30_e26Keys92.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p30_e26Test94 : p30_e26Keys94.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p30_e26Test96 : p30_e26Keys96.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p30_e26Test98 : p30_e26Keys98.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p30_e26Test100 : p30_e26Keys100.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p30_e26Test102 : p30_e26Keys102.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p30_e26Test104 : p30_e26Keys104.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p30_e26Test106 : p30_e26Keys106.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p30_e26Test108 : p30_e26Keys108.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p30_e26Test110 : p30_e26Keys110.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p30_e26Test112 : p30_e26Keys112.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p30_e26Test114 : p30_e26Keys114.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p30_e26Test116 : p30_e26Keys116.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p30_e26Test118 : p30_e26Keys118.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p30_e26Test120 : p30_e26Keys120.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p30_e26Test122 : p30_e26Keys122.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p30_e26Test124 : p30_e26Keys124.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p30_e26Test126 : p30_e26Keys126.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p30_e26Test128 : p30_e26Keys128.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p30_e26Test130 : p30_e26Keys130.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p30_e26Test132 : p30_e26Keys132.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p30_e26Test134 : p30_e26Keys134.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p30_e26Test136 : p30_e26Keys136.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p30_e26Test138 : p30_e26Keys138.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p30_e26Test140 : p30_e26Keys140.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p30_e26Test142 : p30_e26Keys142.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p30_e26Test144 : p30_e26Keys144.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p30_e26Test146 : p30_e26Keys146.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p30_e26Test148 : p30_e26Keys148.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p30_e26Test150 : p30_e26Keys150.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p30_e26Test152 : p30_e26Keys152.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p30_e26Test154 : p30_e26Keys154.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p30_e26Test156 : p30_e26Keys156.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p30_e26Test158 : p30_e26Keys158.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel
private def p30_e26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p30_e26Test160 : p30_e26Keys160.all (middleTest p30_e26 p30_e26Root) = true := by decide +kernel

theorem p30_e26_checked : MiddleChecked p30_e26 p30_e26Root := by
  apply middle_of_test
  rw [show groups = p30_e26Keys0 ++ p30_e26Keys2 ++ p30_e26Keys4 ++ p30_e26Keys6 ++ p30_e26Keys8 ++ p30_e26Keys10 ++ p30_e26Keys12 ++ p30_e26Keys14 ++ p30_e26Keys16 ++ p30_e26Keys18 ++ p30_e26Keys20 ++ p30_e26Keys22 ++ p30_e26Keys24 ++ p30_e26Keys26 ++ p30_e26Keys28 ++ p30_e26Keys30 ++ p30_e26Keys32 ++ p30_e26Keys34 ++ p30_e26Keys36 ++ p30_e26Keys38 ++ p30_e26Keys40 ++ p30_e26Keys42 ++ p30_e26Keys44 ++ p30_e26Keys46 ++ p30_e26Keys48 ++ p30_e26Keys50 ++ p30_e26Keys52 ++ p30_e26Keys54 ++ p30_e26Keys56 ++ p30_e26Keys58 ++ p30_e26Keys60 ++ p30_e26Keys62 ++ p30_e26Keys64 ++ p30_e26Keys66 ++ p30_e26Keys68 ++ p30_e26Keys70 ++ p30_e26Keys72 ++ p30_e26Keys74 ++ p30_e26Keys76 ++ p30_e26Keys78 ++ p30_e26Keys80 ++ p30_e26Keys82 ++ p30_e26Keys84 ++ p30_e26Keys86 ++ p30_e26Keys88 ++ p30_e26Keys90 ++ p30_e26Keys92 ++ p30_e26Keys94 ++ p30_e26Keys96 ++ p30_e26Keys98 ++ p30_e26Keys100 ++ p30_e26Keys102 ++ p30_e26Keys104 ++ p30_e26Keys106 ++ p30_e26Keys108 ++ p30_e26Keys110 ++ p30_e26Keys112 ++ p30_e26Keys114 ++ p30_e26Keys116 ++ p30_e26Keys118 ++ p30_e26Keys120 ++ p30_e26Keys122 ++ p30_e26Keys124 ++ p30_e26Keys126 ++ p30_e26Keys128 ++ p30_e26Keys130 ++ p30_e26Keys132 ++ p30_e26Keys134 ++ p30_e26Keys136 ++ p30_e26Keys138 ++ p30_e26Keys140 ++ p30_e26Keys142 ++ p30_e26Keys144 ++ p30_e26Keys146 ++ p30_e26Keys148 ++ p30_e26Keys150 ++ p30_e26Keys152 ++ p30_e26Keys154 ++ p30_e26Keys156 ++ p30_e26Keys158 ++ p30_e26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p30_e26Test0, p30_e26Test2, p30_e26Test4, p30_e26Test6, p30_e26Test8, p30_e26Test10, p30_e26Test12, p30_e26Test14, p30_e26Test16, p30_e26Test18, p30_e26Test20, p30_e26Test22, p30_e26Test24, p30_e26Test26, p30_e26Test28, p30_e26Test30, p30_e26Test32, p30_e26Test34, p30_e26Test36, p30_e26Test38, p30_e26Test40, p30_e26Test42, p30_e26Test44, p30_e26Test46, p30_e26Test48, p30_e26Test50, p30_e26Test52, p30_e26Test54, p30_e26Test56, p30_e26Test58, p30_e26Test60, p30_e26Test62, p30_e26Test64, p30_e26Test66, p30_e26Test68, p30_e26Test70, p30_e26Test72, p30_e26Test74, p30_e26Test76, p30_e26Test78, p30_e26Test80, p30_e26Test82, p30_e26Test84, p30_e26Test86, p30_e26Test88, p30_e26Test90, p30_e26Test92, p30_e26Test94, p30_e26Test96, p30_e26Test98, p30_e26Test100, p30_e26Test102, p30_e26Test104, p30_e26Test106, p30_e26Test108, p30_e26Test110, p30_e26Test112, p30_e26Test114, p30_e26Test116, p30_e26Test118, p30_e26Test120, p30_e26Test122, p30_e26Test124, p30_e26Test126, p30_e26Test128, p30_e26Test130, p30_e26Test132, p30_e26Test134, p30_e26Test136, p30_e26Test138, p30_e26Test140, p30_e26Test142, p30_e26Test144, p30_e26Test146, p30_e26Test148, p30_e26Test150, p30_e26Test152, p30_e26Test154, p30_e26Test156, p30_e26Test158, p30_e26Test160]

end Erdos151.Order67.Master
