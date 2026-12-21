import order67_lean.master.SevenFront37

/-! Integer prices for H = 37 at 30 ≤ E ≤ 48. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e30T28Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,33285555668,0,255523703779,0,0,[],[]⟩
 else ⟨0,0,0,0,33285555668,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,33285555668,0,33285555668,608952592443,0,[(10,222238148111)],[]⟩
 else (if j < 57 then ⟨0,0,-66571111336,0,33285555668,0,255523703779,0,0,[],[]⟩
 else ⟨0,0,0,0,33285555668,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-66571111336,0,33285555668,0,33285555668,831190740553,0,[(9,222238148111)],[]⟩
 else ⟨0,-11730562228748,0,0,33285555668,0,255523703779,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-11597420006076,0,0,33285555668,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-11730562228748,0,0,33285555668,0,33285555668,386714444332,0,[(9,222238148111)],[]⟩
 else ⟨-66571111336,0,-133142222672,0,33285555668,0,193241209983,0,0,[(10,62282493795)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-66571111336,0,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨-66571111336,0,-133142222672,0,33285555668,0,205052392554,0,0,[(8,90559537028)],[]⟩)
 else (if j < 117 then ⟨0,-13071227414019,-66571111336,0,33285555668,0,103052098897,0,0,[(7,152471604882)],[]⟩
 else (if j < 118 then ⟨0,-13071227414019,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,101976844598,59422281002,0,[(8,153546859181)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-11663991117412,0,0,33285555668,0,255523703779,0,0,[],[]⟩
 else ⟨0,-11597420006076,0,0,33285555668,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-11663991117412,0,0,33285555668,0,33285555668,164476296221,0,[(8,222238148111)],[]⟩
 else (if j < 169 then ⟨-133142222672,0,-199713334008,0,33285555668,0,255523703779,0,0,[],[]⟩
 else ⟨-133142222672,0,0,0,33285555668,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-133142222672,0,-199713334008,0,33285555668,0,322056592790,0,0,[(8,35000000000)],[]⟩
 else ⟨-66571111336,-14545034821962,-133142222672,0,33285555668,0,177670586535,0,0,[(8,77853117244)],[]⟩)
 else (if j < 174 then ⟨-66571111336,-14545034821962,0,0,33285555668,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-66571111336,-14545034821962,-133142222672,0,33285555668,0,178447259418,0,0,[(7,103496613746)],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,77640164750,0,0,[(6,177883539029)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-13071227414019,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,80550467129,55860064102,0,[(7,174973236649)],[]⟩)
 else (if j < 181 then ⟨0,-11597420006076,0,0,33285555668,0,324172078348,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-11597420006076,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-11597420006076,0,0,33285555668,0,33285555668,0,0,[(7,230489841238)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-199713334008,0,-532412099833,0,33285555668,0,255523703779,0,0,[],[]⟩
 else ⟨-199713334008,0,0,0,33285555668,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-199713334008,0,-266284445345,0,33285555668,0,530646313399,164476296221,0,[],[]⟩
 else (if j < 229 then ⟨-133142222672,-15320842723704,-199713334008,0,33285555668,0,237688839605,0,0,[(10,17834864173)],[]⟩
 else ⟨-133142222672,-15320842723704,0,0,33285555668,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-133142222672,-15320842723704,-199713334008,0,33285555668,0,327889029388,0,0,[(8,35000000000)],[]⟩
 else ⟨-66571111336,-14545034821962,-133142222672,0,33285555668,0,130958716188,0,0,[(5,124564987591)],[]⟩)
 else (if j < 234 then ⟨-66571111336,-14545034821962,0,0,33285555668,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-66571111336,-14545034821962,-133142222672,0,33285555668,0,154540774572,0,0,[(7,92185033320),(9,8797895887)],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,77640164750,0,0,[(6,177883539029)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-13071227414019,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,61930522015,0,0,[(6,194825432074)],[]⟩)
 else (if j < 241 then ⟨0,-11597420006076,0,0,33285555668,0,222270558379,0,0,[(6,249807926934)],[]⟩
 else (if j < 242 then ⟨0,-11597420006076,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-11597420006076,0,0,33285555668,0,33285555668,0,0,[(6,266749819979)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-266284445345,0,-1043459507391,0,33285555668,0,255523703779,0,0,[],[]⟩
 else ⟨-266284445345,0,0,0,33285555668,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-199713334008,-16439663787927,-532412099833,0,33285555668,0,255523703779,0,0,[],[]⟩
 else (if j < 288 then ⟨-199713334008,-16439663787927,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨-133142222672,-15320842723704,-199713334008,0,33285555668,0,219853975432,0,0,[(5,35669728346)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-133142222672,-15320842723704,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨-66571111336,-14545034821962,-133142222672,0,33285555668,0,39309074875,0,0,[(2,25818948757),(3,190395680146)],[]⟩)
 else (if j < 294 then ⟨-66571111336,-14545034821962,0,0,33285555668,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-66571111336,-14545034821962,-133142222672,0,33285555668,0,107898518665,751775554921,0,[(10,147625185114)],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,33285555668,0,0,[(4,43889506378),(5,178348641732)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-13071227414019,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-13071227414019,-66571111336,0,33285555668,0,33285555668,1053428888664,0,[(10,222238148111)],[]⟩)
 else (if j < 301 then ⟨0,-11682791561542,0,0,33285555668,0,33285555668,0,0,[(5,222238148111)],[]⟩
 else (if j < 302 then ⟨0,-11682791561542,0,0,33285555668,0,0,0,0,[],[]⟩
 else ⟨0,-11682791561542,0,0,33285555668,0,33285555668,1009539382286,0,[(10,222238148111)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4683870118180,0,-4573411974285,203258235835,0,0,255523703779,0,0,[],[]⟩
 else ⟨11264564449395,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5089163881795,-13620627387196,-3300238599099,160917904300,42340331535,0,255523703779,0,0,[],[]⟩
 else (if j < 344 then ⟨11075020894335,-6019123473211,0,42685777733,498793392342,0,0,0,0,[],[]⟩
 else ⟨4359882052631,-13436860285358,-3182617068492,193828410527,42340331535,33285555668,255523703779,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨11009100404555,-4698530332584,0,59247227872,424386414924,0,0,0,0,[],[]⟩
 else ⟨5373126422636,-9925710585200,-2169372698487,75494253193,173564466191,33285555668,273430659379,0,0,[(4,262363737615)],[]⟩)
 else (if j < 352 then ⟨10954843367207,-3788027204626,0,74350746458,358718463759,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6043651559516,-7758495089340,-1511777530396,0,255523703779,33285555668,134959127625,0,0,[(4,370250319473)],[]⟩
 else ⟨10731995558706,-2127748110059,0,33285555668,328593408849,33285555668,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6110222670852,-6840808425025,-1445206419060,0,255523703779,33285555668,65685362603,0,0,[(4,374777707407)],[]⟩
 else ⟨10798566670042,-7496797037787,0,33285555668,0,33285555668,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6065997779353,-1378635307724,0,255523703779,33285555668,33285555668,0,0,[(4,379305095340)],[]⟩
 else (if j < 392 then ⟨0,-4929903456590,0,0,0,33285555668,0,0,0,[],[]⟩
 else ⟨6243364893525,0,-2560679888751,0,0,0,1045810376102,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨10941878671662,0,0,42685777733,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4683870118180,-15906840488844,-4573411974285,203258235835,0,0,1056173023350,0,0,[],[]⟩
 else ⟨11008449782999,-7483637118239,0,42685777733,541506082391,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5089163881795,-13841086339346,-3300238599099,160917904300,42340331535,0,645632942768,0,0,[],[]⟩
 else (if j < 404 then ⟨11075020894335,-5665243486152,0,42685777733,454558393959,0,0,0,0,[],[]⟩
 else ⟨4937850095672,-11847448166994,-2617578994240,121582405146,133941298632,33285555668,459817878961,0,0,[(7,58242296805)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10948524854560,-4406670620158,0,59247227872,384117978996,3785971875,0,0,0,[],[]⟩
 else ⟨5373126422636,-9951570522780,-2182302667276,75494253193,180029450586,33285555668,181609145354,0,0,[(3,299488814692)],[]⟩)
 else (if j < 412 then ⟨10665424447370,-10591712409221,0,33285555668,0,33285555668,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6043651559516,-7758495089340,-1511777530396,0,255523703779,33285555668,94121081865,0,0,[(3,386388489764)],[]⟩
 else ⟨11274734228343,-6230005036167,0,42685777733,0,0,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6110222670852,-6797896706038,-1445206419060,0,255523703779,33285555668,76997051013,0,0,[(3,392425007009)],[]⟩
 else ⟨10798566670042,-4464239754162,0,33285555668,0,33285555668,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6023086060366,-1378635307724,0,255523703779,33285555668,92844293944,0,0,[(3,398461524253)],[]⟩
 else (if j < 452 then ⟨0,-2663145819934,0,0,0,33285555668,0,0,0,[],[]⟩
 else ⟨4956021659123,-16160717676818,-4491694740354,160917904300,0,0,1691558029858,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4508967566268,-6906791932994,0,78670998308,61287320414,0,0,0,0,[],[]⟩
 else ⟨5022592770459,-15111131484157,-3811286006657,160917904300,42340331535,0,1003983729948,0,0,[],[]⟩)
 else (if j < 460 then ⟨5956219480588,-4268231731409,0,0,94445503578,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6128851177028,-10942483405796,-1946216834784,30956992396,218101726988,0,901977927685,0,0,[],[]⟩
 else ⟨5760814538761,-3360433492590,0,0,94318131074,33285555668,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5908600958579,-9505242509504,-1646828131333,238547283,255285156496,33285555668,472808966543,0,0,[(2,308715764232)],[]⟩
 else ⟨11141592005671,-9090158814835,0,42685777733,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5977080448180,-8592673965306,-1578348641732,0,255523703779,33285555668,189296485897,0,0,[(2,409610054479)],[]⟩
 else (if j < 472 then ⟨11208163117007,-6052418725190,0,42685777733,0,0,0,0,0,[],[]⟩
 else ⟨6043651559516,-7758495089340,-1511777530396,0,255523703779,33285555668,33285555668,0,0,[(2,418664830346)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10865137781378,-3834768642825,0,0,0,33285555668,0,0,0,[],[]⟩
 else ⟨6110222670852,-6790474075574,-1445206419060,0,255523703779,33285555668,128485674826,0,0,[(2,427719606213)],[]⟩)
 else (if j < 480 then ⟨10931708892714,-2403312487083,0,0,0,33285555668,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6212855556681,-1378635307724,0,255523703779,33285555668,95653778572,0,0,[(2,394434050545)],[]⟩
 else ⟨0,-1313077592443,0,0,0,33285555668,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-12519146925762,-2560679888751,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨10143025335629,-7062458927382,0,75971333401,0,33285555668,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11469560733101,-2049632481193,0,0,0,255523703779,0,0,[],[]⟩
 else (if j < 520 then ⟨6625383006774,-5133612712792,0,39335499154,0,33285555668,0,0,0,[],[]⟩
 else ⟨0,-10419974540440,-1711490864405,0,0,0,255523703779,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨10532282224698,-8310483892112,0,33285555668,0,33285555668,0,0,0,[],[]⟩
 else ⟨0,-9370388347779,-1644919753069,0,0,0,255523703779,0,0,[],[]⟩)
 else (if j < 528 then ⟨10731995558706,-5205857186120,0,0,0,33285555668,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8320802155119,-1578348641732,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨10798566670042,-3508913827807,0,0,0,33285555668,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7357038776136,-1511777530396,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨10865137781378,-1964458836708,0,0,0,33285555668,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6671047407557,-1445206419060,0,0,0,255523703779,0,0,[],[]⟩
 else (if j < 540 then ⟨10931708892714,-1015723426198,0,0,0,33285555668,0,0,0,[],[]⟩
 else ⟨0,-6160000000000,-1378635307724,0,0,0,255523703779,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-263024526616,0,0,0,33285555668,0,0,0,[],[]⟩
 else ⟨9120688977464,-5459605877912,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11690019685251,-2049632481193,0,0,0,255523703779,0,0,[],[]⟩
 else (if j < 580 then ⟨9870457818542,-4410019685251,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10640433492590,-1711490864405,0,0,0,255523703779,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10492299718985,-3360433492590,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9590847299930,-1644919753069,0,0,0,255523703779,0,0,[],[]⟩)
 else (if j < 588 then ⟨10237526956715,-2452635253772,0,0,0,33285555668,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8541261107269,-1578348641732,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨10742601980016,-1732855556681,0,0,0,33285555668,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7491674914608,-1511777530396,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨10865137781378,-1155237037787,0,0,255523703779,33285555668,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6884476296221,-1445206419060,0,0,0,255523703779,0,0,[],[]⟩
 else (if j < 600 then ⟨10931708892714,-577618518894,0,0,255523703779,33285555668,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-1378635307724,0,0,0,255523703779,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,204418963023,33285555668,0,0,0,[],[]⟩
 else ⟨10807108882170,-8745613820715,0,203034011209,0,0,0,0,0,[],[⟨1,2,122,180240827830⟩]⟩)
 else (if j < 641 then ⟨0,-10860892444741,-1711490864405,0,0,0,255523703779,0,0,[],[]⟩
 else (if j < 644 then ⟨12151034125280,-2877398707246,0,0,0,0,0,0,0,[],[⟨1,2,122,201476374525⟩]⟩
 else ⟨0,-9811306252080,-1644919753069,0,0,0,255523703779,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨12440830130394,-1939519754354,0,0,0,0,0,0,0,[],[⟨1,2,122,193951975435⟩]⟩
 else ⟨0,-8761720059419,-1578348641732,0,0,0,255523703779,0,0,[],[]⟩)
 else (if j < 652 then ⟨12055456804665,-1236699048584,0,0,0,24827693359,0,0,0,[],[⟨1,2,122,181288814739⟩]⟩
 else (if j < 653 then ⟨0,-7712133866758,-1511777530396,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨11540871060880,-1110481935333,0,0,0,21455859494,0,0,0,[],[⟨2,1,286,146379785337⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7097905184885,-1445206419060,0,0,0,255523703779,0,0,[],[]⟩
 else ⟨10781734012933,-783785950300,0,0,0,20893156163,0,0,0,[],[⟨2,1,286,173807692209⟩,⟨1,1,136,20392666360⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-1378635307724,0,0,0,255523703779,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-11680818502,0,0,0,21455859494,0,0,0,[],[⟨2,1,286,127567811685⟩]⟩
 else ⟨12712612571289,-3767271690006,0,0,0,0,0,0,0,[],[⟨1,2,156,345369252639⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12793705684470,-3103231606967,0,0,0,0,0,0,0,[],[⟨1,2,156,310095555331⟩,⟨1,1,162,77808395540⟩]⟩
 else ⟨12240085685145,-2327423705225,0,0,0,0,0,0,0,[],[⟨1,1,162,387903950871⟩]⟩)
 else (if j < 717 then ⟨12365027770705,-1785099700377,0,0,0,0,0,0,0,[],[⟨1,1,162,417089437983⟩]⟩
 else (if j < 721 then ⟨11558630099707,-1855856688150,0,6464984395,487057302573,0,0,0,0,[],[]⟩
 else ⟨0,-1178557701501,0,0,453899119409,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-4145006534102,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨11748701955375,-4609742954288,0,0,0,0,0,0,0,[],[⟨1,2,186,561406062318⟩]⟩
 else ⟨11674151156810,-4210677303846,0,13257857038,0,2191190850,0,0,0,[],[⟨1,2,186,559214871468⟩]⟩))
 else (if j < 777 then ⟨11189490906267,-3454962589522,0,42335749889,0,0,0,0,0,[],[⟨1,2,186,490937077142⟩]⟩
 else (if j < 781 then ⟨8749459306991,-4141085038998,0,132839886997,0,0,0,0,0,[],[⟨1,2,186,476463875536⟩]⟩
 else ⟨0,-3871628040065,0,110229476075,0,0,0,0,0,[],[⟨1,2,186,524793096330⟩]⟩))))))))

def p37_e30T28 : Book := ⟨37,true,false,90390445940628,-125811704471674,1783256302683,101651358268,8248321728182,421009105933933,33285555668,0,⟨105,15,8,1,0,0,0,3⟩,p37_e30T28Rates⟩
def p37_e30T28Root : AcrossRates := ⟨0,0,-80000000000,423337038269,-1827098767995,1827098767995,2,48⟩
def p37_e30T28Exterior : FrontRates := ⟨20000000000,1827098767995,0,0⟩

theorem p37_e30T28_upper : weightedUpper p37_e30T28 = -2727671559454 := by decide +kernel

theorem p37_e30T28_private : PrivOK p37_e30T28 := by
  have a : groups.all (fun p => (p37_e30T28.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e30T28Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e30T28Test0 : p37_e30T28Keys0.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e30T28Test2 : p37_e30T28Keys2.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e30T28Test4 : p37_e30T28Keys4.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e30T28Test6 : p37_e30T28Keys6.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e30T28Test8 : p37_e30T28Keys8.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e30T28Test10 : p37_e30T28Keys10.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e30T28Test12 : p37_e30T28Keys12.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e30T28Test14 : p37_e30T28Keys14.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e30T28Test16 : p37_e30T28Keys16.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e30T28Test18 : p37_e30T28Keys18.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e30T28Test20 : p37_e30T28Keys20.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e30T28Test22 : p37_e30T28Keys22.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e30T28Test24 : p37_e30T28Keys24.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e30T28Test26 : p37_e30T28Keys26.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e30T28Test28 : p37_e30T28Keys28.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e30T28Test30 : p37_e30T28Keys30.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e30T28Test32 : p37_e30T28Keys32.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e30T28Test34 : p37_e30T28Keys34.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e30T28Test36 : p37_e30T28Keys36.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e30T28Test38 : p37_e30T28Keys38.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e30T28Test40 : p37_e30T28Keys40.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e30T28Test42 : p37_e30T28Keys42.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e30T28Test44 : p37_e30T28Keys44.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e30T28Test46 : p37_e30T28Keys46.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e30T28Test48 : p37_e30T28Keys48.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e30T28Test50 : p37_e30T28Keys50.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e30T28Test52 : p37_e30T28Keys52.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e30T28Test54 : p37_e30T28Keys54.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e30T28Test56 : p37_e30T28Keys56.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e30T28Test58 : p37_e30T28Keys58.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e30T28Test60 : p37_e30T28Keys60.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e30T28Test62 : p37_e30T28Keys62.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e30T28Test64 : p37_e30T28Keys64.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e30T28Test66 : p37_e30T28Keys66.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e30T28Test68 : p37_e30T28Keys68.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e30T28Test70 : p37_e30T28Keys70.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e30T28Test72 : p37_e30T28Keys72.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e30T28Test74 : p37_e30T28Keys74.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e30T28Test76 : p37_e30T28Keys76.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e30T28Test78 : p37_e30T28Keys78.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e30T28Test80 : p37_e30T28Keys80.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e30T28Test82 : p37_e30T28Keys82.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e30T28Test84 : p37_e30T28Keys84.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e30T28Test86 : p37_e30T28Keys86.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e30T28Test88 : p37_e30T28Keys88.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e30T28Test90 : p37_e30T28Keys90.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e30T28Test92 : p37_e30T28Keys92.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e30T28Test94 : p37_e30T28Keys94.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e30T28Test96 : p37_e30T28Keys96.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e30T28Test98 : p37_e30T28Keys98.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e30T28Test100 : p37_e30T28Keys100.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e30T28Test102 : p37_e30T28Keys102.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e30T28Test104 : p37_e30T28Keys104.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e30T28Test106 : p37_e30T28Keys106.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e30T28Test108 : p37_e30T28Keys108.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e30T28Test110 : p37_e30T28Keys110.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e30T28Test112 : p37_e30T28Keys112.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e30T28Test114 : p37_e30T28Keys114.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e30T28Test116 : p37_e30T28Keys116.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e30T28Test118 : p37_e30T28Keys118.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e30T28Test120 : p37_e30T28Keys120.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e30T28Test122 : p37_e30T28Keys122.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e30T28Test124 : p37_e30T28Keys124.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e30T28Test126 : p37_e30T28Keys126.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e30T28Test128 : p37_e30T28Keys128.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e30T28Test130 : p37_e30T28Keys130.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e30T28Test132 : p37_e30T28Keys132.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e30T28Test134 : p37_e30T28Keys134.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e30T28Test136 : p37_e30T28Keys136.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e30T28Test138 : p37_e30T28Keys138.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e30T28Test140 : p37_e30T28Keys140.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e30T28Test142 : p37_e30T28Keys142.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e30T28Test144 : p37_e30T28Keys144.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e30T28Test146 : p37_e30T28Keys146.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e30T28Test148 : p37_e30T28Keys148.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e30T28Test150 : p37_e30T28Keys150.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e30T28Test152 : p37_e30T28Keys152.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e30T28Test154 : p37_e30T28Keys154.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e30T28Test156 : p37_e30T28Keys156.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e30T28Test158 : p37_e30T28Keys158.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel
private def p37_e30T28Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e30T28Test160 : p37_e30T28Keys160.all (sevenFront37Test p37_e30T28 p37_e30T28Root p37_e30T28Exterior) = true := by decide +kernel

theorem p37_e30T28_checked : SevenFront37Checked p37_e30T28 p37_e30T28Root p37_e30T28Exterior := by
  apply sevenFront37_of_test
  rw [show groups = p37_e30T28Keys0 ++ p37_e30T28Keys2 ++ p37_e30T28Keys4 ++ p37_e30T28Keys6 ++ p37_e30T28Keys8 ++ p37_e30T28Keys10 ++ p37_e30T28Keys12 ++ p37_e30T28Keys14 ++ p37_e30T28Keys16 ++ p37_e30T28Keys18 ++ p37_e30T28Keys20 ++ p37_e30T28Keys22 ++ p37_e30T28Keys24 ++ p37_e30T28Keys26 ++ p37_e30T28Keys28 ++ p37_e30T28Keys30 ++ p37_e30T28Keys32 ++ p37_e30T28Keys34 ++ p37_e30T28Keys36 ++ p37_e30T28Keys38 ++ p37_e30T28Keys40 ++ p37_e30T28Keys42 ++ p37_e30T28Keys44 ++ p37_e30T28Keys46 ++ p37_e30T28Keys48 ++ p37_e30T28Keys50 ++ p37_e30T28Keys52 ++ p37_e30T28Keys54 ++ p37_e30T28Keys56 ++ p37_e30T28Keys58 ++ p37_e30T28Keys60 ++ p37_e30T28Keys62 ++ p37_e30T28Keys64 ++ p37_e30T28Keys66 ++ p37_e30T28Keys68 ++ p37_e30T28Keys70 ++ p37_e30T28Keys72 ++ p37_e30T28Keys74 ++ p37_e30T28Keys76 ++ p37_e30T28Keys78 ++ p37_e30T28Keys80 ++ p37_e30T28Keys82 ++ p37_e30T28Keys84 ++ p37_e30T28Keys86 ++ p37_e30T28Keys88 ++ p37_e30T28Keys90 ++ p37_e30T28Keys92 ++ p37_e30T28Keys94 ++ p37_e30T28Keys96 ++ p37_e30T28Keys98 ++ p37_e30T28Keys100 ++ p37_e30T28Keys102 ++ p37_e30T28Keys104 ++ p37_e30T28Keys106 ++ p37_e30T28Keys108 ++ p37_e30T28Keys110 ++ p37_e30T28Keys112 ++ p37_e30T28Keys114 ++ p37_e30T28Keys116 ++ p37_e30T28Keys118 ++ p37_e30T28Keys120 ++ p37_e30T28Keys122 ++ p37_e30T28Keys124 ++ p37_e30T28Keys126 ++ p37_e30T28Keys128 ++ p37_e30T28Keys130 ++ p37_e30T28Keys132 ++ p37_e30T28Keys134 ++ p37_e30T28Keys136 ++ p37_e30T28Keys138 ++ p37_e30T28Keys140 ++ p37_e30T28Keys142 ++ p37_e30T28Keys144 ++ p37_e30T28Keys146 ++ p37_e30T28Keys148 ++ p37_e30T28Keys150 ++ p37_e30T28Keys152 ++ p37_e30T28Keys154 ++ p37_e30T28Keys156 ++ p37_e30T28Keys158 ++ p37_e30T28Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e30T28Test0, p37_e30T28Test2, p37_e30T28Test4, p37_e30T28Test6, p37_e30T28Test8, p37_e30T28Test10, p37_e30T28Test12, p37_e30T28Test14, p37_e30T28Test16, p37_e30T28Test18, p37_e30T28Test20, p37_e30T28Test22, p37_e30T28Test24, p37_e30T28Test26, p37_e30T28Test28, p37_e30T28Test30, p37_e30T28Test32, p37_e30T28Test34, p37_e30T28Test36, p37_e30T28Test38, p37_e30T28Test40, p37_e30T28Test42, p37_e30T28Test44, p37_e30T28Test46, p37_e30T28Test48, p37_e30T28Test50, p37_e30T28Test52, p37_e30T28Test54, p37_e30T28Test56, p37_e30T28Test58, p37_e30T28Test60, p37_e30T28Test62, p37_e30T28Test64, p37_e30T28Test66, p37_e30T28Test68, p37_e30T28Test70, p37_e30T28Test72, p37_e30T28Test74, p37_e30T28Test76, p37_e30T28Test78, p37_e30T28Test80, p37_e30T28Test82, p37_e30T28Test84, p37_e30T28Test86, p37_e30T28Test88, p37_e30T28Test90, p37_e30T28Test92, p37_e30T28Test94, p37_e30T28Test96, p37_e30T28Test98, p37_e30T28Test100, p37_e30T28Test102, p37_e30T28Test104, p37_e30T28Test106, p37_e30T28Test108, p37_e30T28Test110, p37_e30T28Test112, p37_e30T28Test114, p37_e30T28Test116, p37_e30T28Test118, p37_e30T28Test120, p37_e30T28Test122, p37_e30T28Test124, p37_e30T28Test126, p37_e30T28Test128, p37_e30T28Test130, p37_e30T28Test132, p37_e30T28Test134, p37_e30T28Test136, p37_e30T28Test138, p37_e30T28Test140, p37_e30T28Test142, p37_e30T28Test144, p37_e30T28Test146, p37_e30T28Test148, p37_e30T28Test150, p37_e30T28Test152, p37_e30T28Test154, p37_e30T28Test156, p37_e30T28Test158, p37_e30T28Test160]

end Erdos151.Order67.Master
