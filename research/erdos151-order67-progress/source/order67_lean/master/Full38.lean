import order67_lean.master.Restricted

/-! Full excess ceiling at 38 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full38Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,2457916,111895,0,6146794,0,0,[],[]⟩
 else ⟨0,0,0,0,1577354,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,4350181,111895,0,4462076,11353587,3824636,[],[]⟩
 else (if j < 57 then ⟨-7729487,0,-5139622,2457916,111895,0,6716273,0,0,[],[]⟩
 else ⟨-222749702,0,0,525544,111895,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-22008500,0,-8924151,4350181,111895,0,5239215,11353587,3824636,[],[]⟩
 else ⟨0,-133331554,-14378931,4035099,111895,0,7326165,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-223197282,0,525544,111895,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-104214511,-8700361,4350181,111895,0,4462076,9459546,3824636,[],[]⟩
 else ⟨-9004366,0,-10279245,2457916,111895,0,4462076,0,0,[(1,3470205),(5,184188)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-111374851,0,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨-23270259,0,-17848303,4343621,118455,0,6472229,11235508,3824636,[],[]⟩)
 else (if j < 117 then ⟨-15532258,-214262667,-15734024,3404344,111895,0,6241429,0,0,[],[]⟩
 else (if j < 118 then ⟨-1051089,-222146194,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨-18453991,-98733123,-17624512,3769561,118455,0,4462076,2465872,3250577,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-115110852,-16797657,3618915,111895,0,6612889,0,0,[],[]⟩
 else ⟨0,-111822431,0,525544,111895,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-104209427,-17400722,4331116,111895,0,4462076,7943343,3805571,[],[]⟩
 else (if j < 169 then ⟨-10279245,0,-15418867,2457916,111895,0,8595136,0,0,[(10,60662)],[]⟩
 else ⟨-74249901,0,0,525544,111895,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-12620396,0,-26772454,2848108,111895,0,4462076,0,0,[(11,661627)],[]⟩
 else ⟨-12606523,-249032783,-18245736,2874348,125015,0,5373897,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2325967,-218545348,0,525544,111895,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-24308228,-250874725,-26548664,4337061,125015,0,4462076,9249629,0,[],[]⟩
 else ⟨-9831664,-131971773,-14971286,2457916,111895,0,4462076,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2102177,-110771343,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨-83962074,-113067989,-26324873,4350181,111895,0,4462076,8172123,3824636,[],[]⟩)
 else (if j < 181 then ⟨0,-95480397,-19216384,3202731,111895,0,6033464,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-74697481,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨0,-105119460,-26101083,4350181,111895,0,4462076,6884699,3824636,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-24991962,0,-42777633,4046872,118455,0,11120367,0,0,[],[]⟩
 else ⟨-55687425,0,0,525544,111895,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-24991962,0,-35696605,4046872,118455,0,10640571,7081028,0,[],[]⟩
 else (if j < 229 then ⟨-24755052,-251284783,-41266420,4046872,118455,0,6522381,0,0,[],[]⟩
 else ⟨-7465590,-200800514,0,525544,111895,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-27129041,-129365040,-35472815,4346901,115175,0,9391894,9407067,0,[],[]⟩
 else ⟨-47222493,-121468992,-43421147,4350181,111895,0,7074296,0,0,[],[]⟩)
 else (if j < 234 then ⟨-7241799,-104580632,0,525544,111895,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-26892131,-121468992,-35249025,4350181,111895,0,4462076,143296137,0,[],[]⟩
 else ⟨-23800869,-104372085,-37283265,3966811,118455,0,6751459,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-7018009,-72358145,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨-98858622,-113520463,-35025234,4350181,111895,0,4462076,6884699,3824636,[],[]⟩)
 else (if j < 241 then ⟨0,-79976176,-23447857,2772997,111895,0,4703636,0,0,[(3,658445)],[]⟩
 else (if j < 242 then ⟨0,-56135006,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨0,-105571935,-34801444,4350181,111895,0,4936653,5597275,3824636,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-33322617,0,-51701785,4046872,118455,0,12243414,0,0,[],[]⟩
 else ⟨-44549940,0,0,525544,111895,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-33138186,-251602340,-50269290,4053432,118455,0,6232000,0,0,[],[]⟩
 else (if j < 288 then ⟨-13464315,-169340024,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨-35222785,-129765036,-52240340,4343621,118455,0,7927211,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-13240524,-91961645,0,532104,111895,0,0,0,0,[],[]⟩
 else ⟨-30819715,-107368419,-43426362,3738337,128295,0,6171600,0,0,[],[]⟩)
 else (if j < 294 then ⟨-13016734,-66019658,0,538664,111895,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-32756205,-115114378,-43949386,4066552,111895,0,7463530,3481155,0,[],[]⟩
 else ⟨-26885353,-84935211,-34625204,3125375,111895,0,5383660,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-12792944,-52936770,0,545224,111895,0,0,0,0,[],[]⟩
 else ⟨-34801444,-113972938,-43725595,4350181,111895,0,6687129,5597275,0,[],[]⟩)
 else (if j < 301 then ⟨0,-75899943,-32148218,3044894,111895,0,4462076,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-44997521,0,525544,111895,0,0,0,0,[],[]⟩
 else ⟨0,-92471432,-43501805,3785473,111895,0,4462076,0,3259929,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨2926522,0,-65501645,4462076,0,111895,18388439,0,0,[],[]⟩
 else ⟨-11155969,0,0,637439,0,111895,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3150312,-116672645,-63400467,4462076,0,107732,14071460,0,0,[],[]⟩
 else (if j < 344 then ⟨33747402,-236120406,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨3374103,-106774448,-61282636,4462076,0,107732,10576641,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨33971193,-101857873,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨3597893,-96876250,-59164805,4462076,0,107732,7888022,0,0,[],[]⟩)
 else (if j < 352 then ⟨34194983,-56954501,0,637439,0,111895,0,0,0,[],[]⟩
 else (if j < 353 then ⟨8033080,-75396711,-49819312,3935651,0,107732,6315055,0,0,[],[]⟩
 else ⟨34418773,-34390920,0,637439,0,111895,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨12516797,-55321155,-40624789,3403160,376293,111895,6164802,0,0,[(7,32629)],[]⟩
 else ⟨34642563,-20763256,0,637439,0,111895,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-54720304,-41007616,3706469,755607,111895,4462076,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-11603549,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨1651643,0,-74705820,4462076,0,41889,27570069,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-10277144,0,0,637439,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4396576,-116557433,-65935796,4006921,0,111895,19516933,0,0,[],[]⟩
 else ⟨31352427,-270348920,0,637439,0,111895,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4620367,-106659236,-63817965,4006921,0,111895,14086676,0,0,[],[]⟩
 else (if j < 404 then ⟨31576217,-120281513,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨4844157,-96761039,-61700134,4006921,0,111895,9865721,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨31800007,-70109850,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨10156075,-75052831,-49812090,3370905,1091171,111895,10713439,0,0,[(7,126380)],[]⟩)
 else (if j < 412 then ⟨32023798,-44912123,0,637439,0,111895,0,0,0,[],[]⟩
 else (if j < 413 then ⟨12088873,-59347559,-49548940,3157279,537519,111895,6446437,0,0,[(3,1274629)],[]⟩
 else ⟨32247588,-29703971,0,637439,0,111895,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨9714791,-59132368,-49482855,3482013,895407,111895,6107975,0,0,[(5,560752)],[]⟩
 else ⟨32471378,-19490607,0,637439,0,111895,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-51652618,-49101360,3403160,1058915,111895,4462076,0,0,[(2,1859930)],[]⟩
 else (if j < 452 then ⟨0,-12131406,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨-2839452,-135504257,-79590646,4346017,116058,0,30506756,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨26829171,-275042748,0,637439,0,0,0,0,0,[],[]⟩
 else ⟨-3544129,-128391462,-79561866,4462076,0,0,19925659,0,0,[],[]⟩)
 else (if j < 460 then ⟨27052961,-124778159,0,637439,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨958072,-100287067,-65752647,3703484,155882,111895,12547962,0,0,[],[]⟩
 else ⟨25486429,-75137544,0,637439,0,111895,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨3842497,-85844685,-58736241,3370905,1091171,111895,11834071,0,0,[(8,110583)],[]⟩
 else ⟨25710219,-50317236,0,637439,0,111895,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨4066288,-75643051,-58499331,3370905,1091171,111895,8632988,0,0,[(5,566019)],[]⟩
 else (if j < 472 then ⟨25934010,-35335535,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨5196860,-63544432,-58249301,3257557,1035208,111895,6298339,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨26157800,-25273138,0,637439,0,111895,0,0,0,[],[]⟩
 else ⟨7779594,-52176406,-58025511,2962689,1400941,111895,5140133,0,0,[],[]⟩)
 else (if j < 480 then ⟨26381590,-18021771,0,637439,0,111895,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-47996596,-57801721,3057828,1404248,111895,4998141,0,0,[(2,2438700)],[]⟩
 else ⟨0,-12527298,0,637439,0,111895,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-38303375,-68068613,0,0,0,4462076,0,0,[],[]⟩
 else ⟨-66629406,-309515065,0,11558538,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-31541890,-67844823,0,0,0,4462076,0,0,[],[]⟩
 else (if j < 520 then ⟨24272366,-67032034,0,0,0,111895,0,0,0,[],[]⟩
 else ⟨0,-25481486,-67621033,0,0,0,4462076,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨24496156,-44597567,0,0,0,111895,0,0,0,[],[]⟩
 else ⟨0,-19421083,-67397243,0,0,0,4462076,0,0,[],[]⟩)
 else (if j < 528 then ⟨26510269,-30241726,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-13360680,-67173452,0,0,0,4462076,0,0,[],[]⟩
 else ⟨24943737,-21939309,0,0,0,111895,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8948364,-66949662,0,0,0,4462076,0,0,[],[]⟩
 else ⟨5042958,-9619735,0,0,0,111895,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7213360,-66725872,0,0,0,4462076,0,0,[],[]⟩
 else (if j < 540 then ⟨5378036,-7884730,0,0,0,111895,0,0,0,[],[]⟩
 else ⟨0,-5478356,-66502082,0,0,0,4462076,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4583195,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-148950757,-539120063,0,21087483,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-33933757,-76545184,0,0,0,4462076,0,0,[],[]⟩
 else (if j < 580 then ⟨-10644746,-109604238,0,3603415,0,111895,0,0,0,[],[]⟩
 else ⟨0,-27873353,-76321394,0,0,0,4462076,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨18406368,-29588266,0,0,0,111895,0,0,0,[],[]⟩
 else ⟨0,-21812950,-76097604,0,0,0,4462076,0,0,[],[]⟩)
 else (if j < 588 then ⟨18630159,-21812950,0,0,0,111895,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-17872515,-75873813,0,0,0,4462076,0,0,[],[]⟩
 else ⟨15838819,-22536588,0,376891,1863572,111895,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-16137511,-75650023,0,0,0,4462076,0,0,[],[]⟩
 else ⟨16153529,-21359306,0,589317,2687902,0,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-14402507,-75426233,0,0,0,4462076,0,0,[],[]⟩
 else (if j < 600 then ⟨13950851,-22657387,0,892625,2991485,0,0,0,0,[],[]⟩
 else ⟨0,-12667503,-75202443,0,0,0,4462076,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-23955467,0,1195934,3030202,0,0,0,0,[],[]⟩
 else ⟨7722006,-50961995,0,770138,2543510,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-30265221,-85021755,0,0,0,4462076,0,0,[],[]⟩
 else (if j < 644 then ⟨14106902,-30936248,0,0,2913143,0,0,0,0,[],[]⟩
 else ⟨0,-26796666,-84797965,0,0,0,4462076,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨12739503,-28338074,0,198899,2815451,0,0,0,0,[],[]⟩
 else ⟨0,-25061662,-84574174,0,0,0,4462076,0,0,[],[]⟩)
 else (if j < 652 then ⟨9839950,-30507248,0,589317,2777679,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-23326658,-84350384,0,0,0,4462076,0,0,[],[]⟩
 else ⟨7301080,-32309617,0,934649,2781120,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-21591654,-84126594,0,0,0,4462076,0,0,[],[]⟩
 else ⟨12858105,-23824021,0,267995,3712824,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-19856650,-83902804,0,0,0,4462076,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-27277064,0,786799,3333510,0,0,0,0,[],[]⟩
 else ⟨7615378,-35999198,0,50217,3489442,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨2891110,-42544679,0,668724,3479093,0,0,0,0,[],[]⟩
 else ⟨-1267945,-47639316,0,1216580,3479093,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨1408350,-30292015,0,0,4395446,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-8384531,-31257754,0,0,4944935,4163,0,0,0,[],[]⟩
 else ⟨0,-30984005,0,0,4949099,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-1084983,-45172339,0,226237,3974264,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-7193586,-55762354,0,972739,4036514,0,0,0,0,[],[]⟩
 else ⟨-12188396,-63902024,0,1663552,3987384,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-13607316,-44807368,0,295110,5100817,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-34639864,-45138651,0,691059,4633172,0,0,0,0,[],[]⟩
 else ⟨0,-44459705,0,455155,4949099,0,0,0,0,[],[]⟩))))))))

def full38Book : Book := ⟨38,false,false,-45167554,-239757761,0,0,0,0,111895,637439,⟨89,16,14,0,0,2,0,0⟩,full38Rates⟩

private def full38Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full38Test0 : full38Keys0.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full38Test2 : full38Keys2.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full38Test4 : full38Keys4.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full38Test6 : full38Keys6.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full38Test8 : full38Keys8.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full38Test10 : full38Keys10.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full38Test12 : full38Keys12.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full38Test14 : full38Keys14.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full38Test16 : full38Keys16.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full38Test18 : full38Keys18.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full38Test20 : full38Keys20.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full38Test22 : full38Keys22.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full38Test24 : full38Keys24.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full38Test26 : full38Keys26.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full38Test28 : full38Keys28.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full38Test30 : full38Keys30.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full38Test32 : full38Keys32.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full38Test34 : full38Keys34.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full38Test36 : full38Keys36.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full38Test38 : full38Keys38.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full38Test40 : full38Keys40.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full38Test42 : full38Keys42.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full38Test44 : full38Keys44.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full38Test46 : full38Keys46.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full38Test48 : full38Keys48.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full38Test50 : full38Keys50.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full38Test52 : full38Keys52.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full38Test54 : full38Keys54.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full38Test56 : full38Keys56.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full38Test58 : full38Keys58.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full38Test60 : full38Keys60.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full38Test62 : full38Keys62.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full38Test64 : full38Keys64.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full38Test66 : full38Keys66.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full38Test68 : full38Keys68.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full38Test70 : full38Keys70.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full38Test72 : full38Keys72.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full38Test74 : full38Keys74.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full38Test76 : full38Keys76.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full38Test78 : full38Keys78.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full38Test80 : full38Keys80.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full38Test82 : full38Keys82.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full38Test84 : full38Keys84.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full38Test86 : full38Keys86.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full38Test88 : full38Keys88.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full38Test90 : full38Keys90.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full38Test92 : full38Keys92.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full38Test94 : full38Keys94.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full38Test96 : full38Keys96.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full38Test98 : full38Keys98.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full38Test100 : full38Keys100.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full38Test102 : full38Keys102.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full38Test104 : full38Keys104.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full38Test106 : full38Keys106.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full38Test108 : full38Keys108.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full38Test110 : full38Keys110.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full38Test112 : full38Keys112.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full38Test114 : full38Keys114.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full38Test116 : full38Keys116.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full38Test118 : full38Keys118.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full38Test120 : full38Keys120.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full38Test122 : full38Keys122.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full38Test124 : full38Keys124.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full38Test126 : full38Keys126.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full38Test128 : full38Keys128.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full38Test130 : full38Keys130.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full38Test132 : full38Keys132.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full38Test134 : full38Keys134.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full38Test136 : full38Keys136.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full38Test138 : full38Keys138.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full38Test140 : full38Keys140.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full38Test142 : full38Keys142.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full38Test144 : full38Keys144.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full38Test146 : full38Keys146.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full38Test148 : full38Keys148.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full38Test150 : full38Keys150.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full38Test152 : full38Keys152.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full38Test154 : full38Keys154.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full38Test156 : full38Keys156.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full38Test158 : full38Keys158.all (reducedTest full38Book) = true := by decide +kernel
private def full38Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full38Test160 : full38Keys160.all (reducedTest full38Book) = true := by decide +kernel

theorem full38Checked : Restricted full38Book := by
  apply restrictedOfTest
  rw [show groups = full38Keys0 ++ full38Keys2 ++ full38Keys4 ++ full38Keys6 ++ full38Keys8 ++ full38Keys10 ++ full38Keys12 ++ full38Keys14 ++ full38Keys16 ++ full38Keys18 ++ full38Keys20 ++ full38Keys22 ++ full38Keys24 ++ full38Keys26 ++ full38Keys28 ++ full38Keys30 ++ full38Keys32 ++ full38Keys34 ++ full38Keys36 ++ full38Keys38 ++ full38Keys40 ++ full38Keys42 ++ full38Keys44 ++ full38Keys46 ++ full38Keys48 ++ full38Keys50 ++ full38Keys52 ++ full38Keys54 ++ full38Keys56 ++ full38Keys58 ++ full38Keys60 ++ full38Keys62 ++ full38Keys64 ++ full38Keys66 ++ full38Keys68 ++ full38Keys70 ++ full38Keys72 ++ full38Keys74 ++ full38Keys76 ++ full38Keys78 ++ full38Keys80 ++ full38Keys82 ++ full38Keys84 ++ full38Keys86 ++ full38Keys88 ++ full38Keys90 ++ full38Keys92 ++ full38Keys94 ++ full38Keys96 ++ full38Keys98 ++ full38Keys100 ++ full38Keys102 ++ full38Keys104 ++ full38Keys106 ++ full38Keys108 ++ full38Keys110 ++ full38Keys112 ++ full38Keys114 ++ full38Keys116 ++ full38Keys118 ++ full38Keys120 ++ full38Keys122 ++ full38Keys124 ++ full38Keys126 ++ full38Keys128 ++ full38Keys130 ++ full38Keys132 ++ full38Keys134 ++ full38Keys136 ++ full38Keys138 ++ full38Keys140 ++ full38Keys142 ++ full38Keys144 ++ full38Keys146 ++ full38Keys148 ++ full38Keys150 ++ full38Keys152 ++ full38Keys154 ++ full38Keys156 ++ full38Keys158 ++ full38Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full38Test0, full38Test2, full38Test4, full38Test6, full38Test8, full38Test10, full38Test12, full38Test14, full38Test16, full38Test18, full38Test20, full38Test22, full38Test24, full38Test26, full38Test28, full38Test30, full38Test32, full38Test34, full38Test36, full38Test38, full38Test40, full38Test42, full38Test44, full38Test46, full38Test48, full38Test50, full38Test52, full38Test54, full38Test56, full38Test58, full38Test60, full38Test62, full38Test64, full38Test66, full38Test68, full38Test70, full38Test72, full38Test74, full38Test76, full38Test78, full38Test80, full38Test82, full38Test84, full38Test86, full38Test88, full38Test90, full38Test92, full38Test94, full38Test96, full38Test98, full38Test100, full38Test102, full38Test104, full38Test106, full38Test108, full38Test110, full38Test112, full38Test114, full38Test116, full38Test118, full38Test120, full38Test122, full38Test124, full38Test126, full38Test128, full38Test130, full38Test132, full38Test134, full38Test136, full38Test138, full38Test140, full38Test142, full38Test144, full38Test146, full38Test148, full38Test150, full38Test152, full38Test154, full38Test156, full38Test158, full38Test160]

end Erdos151.Order67.Master
