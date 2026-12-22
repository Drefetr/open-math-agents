import order67_lean.master.Frontier35

/-! Integer prices for the exposed vertices at 35 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p35_front2Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-5224595338383,0,34651081024,0,34651081024,0,0,[(10,173463062387)],[]⟩
 else ⟨0,0,0,0,34651081024,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,34651081024,0,36900270381,497897293599,0,[(10,171213873031)],[]⟩
 else (if j < 57 then ⟨0,0,-69302162049,0,34651081024,0,673359446468,0,0,[(11,78846846540)],[]⟩
 else ⟨0,0,0,0,34651081024,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-69302162049,0,34651081024,0,34651081024,693852249550,0,[(9,173463062387)],[]⟩
 else ⟨0,-10258976666308,0,0,34651081024,0,610287676281,0,0,[(10,121424143671)],[]⟩)
 else (if j < 62 then ⟨0,-10206681165408,0,0,34651081024,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10258976666308,0,0,34651081024,0,34651081024,346926124775,0,[(9,173463062387)],[]⟩
 else ⟨-69302162049,0,-138604324098,0,34651081024,0,121382612218,0,0,[(6,86731531194)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-69302162049,0,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨-69302162049,0,-138604324098,0,34651081024,0,159815999342,0,0,[(8,65048648395)],[]⟩)
 else (if j < 117 then ⟨0,-11270444970614,-69302162049,0,34651081024,0,121382612218,0,0,[(10,86731531194)],[]⟩
 else (if j < 118 then ⟨0,-11270444970614,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,81653558107,144369370502,0,[(8,126460585305)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10221137652851,0,0,34651081024,0,571313138578,0,0,[],[]⟩
 else ⟨0,-10206681165408,0,0,34651081024,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10221137652851,0,0,34651081024,0,34651081024,173463062387,0,[(8,173463062387)],[]⟩
 else (if j < 169 then ⟨-138604324098,0,-207906486146,0,34651081024,0,183333705928,0,0,[(7,24780437484)],[]⟩
 else ⟨-138604324098,0,0,0,34651081024,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-138604324098,0,-207906486146,0,34651081024,0,240473625861,0,0,[(8,21682882798)],[]⟩
 else ⟨-69302162049,-12334208775820,-138604324098,0,34651081024,0,34651081024,0,0,[(3,173463062387)],[]⟩)
 else (if j < 174 then ⟨-69302162049,-12334208775820,0,0,34651081024,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-69302162049,-12334208775820,-138604324098,0,34651081024,0,138717389477,0,0,[(7,34784844319),(8,34611909616)],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,208114143412,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-11270444970614,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,65817936695,128758135079,0,[(7,142296206717)],[]⟩)
 else (if j < 181 then ⟨0,-10206681165408,0,0,34651081024,0,499301432373,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-10206681165408,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-10206681165408,0,0,34651081024,0,34651081024,0,0,[(7,173463062387)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-207906486146,0,-450671710583,0,34651081024,0,208114143412,0,0,[],[]⟩
 else ⟨-207906486146,0,0,0,34651081024,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-207906486146,0,-277208648195,0,34651081024,0,383113365672,173463062387,0,[],[]⟩
 else (if j < 229 then ⟨-138604324098,-12950629539637,-207906486146,0,34651081024,0,173421530934,0,0,[(5,34692612477)],[]⟩
 else ⟨-138604324098,-12950629539637,0,0,34651081024,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-138604324098,-12950629539637,-207906486146,0,34651081024,0,241317235617,0,0,[(9,19273673599)],[]⟩
 else ⟨-69302162049,-12334208775820,-138604324098,0,34651081024,0,208114143412,0,0,[],[]⟩)
 else (if j < 234 then ⟨-69302162049,-12334208775820,0,0,34651081024,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-69302162049,-12334208775820,-138604324098,0,34651081024,0,120300187173,6494550269,0,[(6,87813956239)],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,208114143412,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-11270444970614,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,53587999574,59841551093,0,[(6,154526143838)],[]⟩)
 else (if j < 241 then ⟨0,-10206681165408,0,0,34651081024,0,208114143412,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-10206681165408,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-10206681165408,0,0,34651081024,0,34651081024,0,0,[(6,189509634262)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-277208648195,0,-866899997406,0,34651081024,0,208114143412,0,0,[],[]⟩
 else ⟨-277208648195,0,0,0,34651081024,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-207906486146,-13810484356506,-450671710583,0,34651081024,0,208114143412,0,0,[],[]⟩
 else (if j < 288 then ⟨-207906486146,-13810484356506,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨-138604324098,-12963804561209,-207906486146,0,34651081024,0,208114143412,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-138604324098,-12963804561209,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨-69302162049,-12334208775820,-138604324098,0,34651081024,0,78016846621,0,0,[(4,130097296791)],[]⟩)
 else (if j < 294 then ⟨-69302162049,-12334208775820,0,0,34651081024,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-69302162049,-12334208775820,-138604324098,0,34651081024,0,86136318850,699389058459,0,[(10,121977824562)],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,34651081024,0,0,[(5,173463062387)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-11270444970614,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-11270444970614,-69302162049,0,34651081024,0,34651081024,867315311937,0,[(10,173463062387)],[]⟩)
 else (if j < 301 then ⟨0,-10206681165408,0,0,34651081024,0,34651081024,0,0,[(4,264968543608)],[]⟩
 else (if j < 302 then ⟨0,-10206681165408,0,0,34651081024,0,0,0,0,[],[]⟩
 else ⟨0,-10206681165408,0,0,34651081024,0,45319695896,568070300723,0,[(10,162794447516)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4409173425730,0,-3160023636274,141374616179,0,0,208114143412,0,0,[],[]⟩
 else ⟨9751155163610,0,0,13626898944,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4172935090988,-11113839426691,-2370430822873,110265016229,31109599950,34651081024,126810994257,0,0,[(4,81303149155)],[]⟩
 else (if j < 344 then ⟨514983768163,-2571386262590,0,0,45637815419,34651081024,0,0,0,[],[]⟩
 else ⟨4396414542626,-9716446163654,-2108407048838,90992855031,117121288381,34651081024,208114143412,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-1346884160232,-2177765121840,0,13626898944,0,34651081024,0,0,0,[],[]⟩
 else ⟨4884925020361,-7899460024357,-1515094492181,38591815570,130930512272,34651081024,208114143412,0,0,[],[]⟩)
 else (if j < 352 then ⟨9236450896726,-13723153058774,0,34651081024,0,34651081024,0,0,0,[],[]⟩
 else (if j < 353 then ⟨4954227182409,-7238387359448,-1445792330132,38591815570,123144103355,34651081024,34651081024,0,0,[(3,173463062387)],[]⟩
 else ⟨9305753058774,-8772554231948,0,34651081024,0,34651081024,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5332263869018,-5805478383138,-1144939274664,0,115357694437,34651081024,207008135981,0,0,[(4,378564746909)],[]⟩
 else ⟨9375055220823,-5774474071033,0,34651081024,0,34651081024,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5285115134341,-1075637112615,0,119684950871,34651081024,47357317979,0,0,[(3,160756825432)],[]⟩
 else (if j < 392 then ⟨0,-3689580696833,0,13626898944,0,34651081024,0,0,0,[],[]⟩
 else ⟨4339871263681,0,-3576251923098,141374616179,0,0,1462083669708,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨9681853001561,0,0,13626898944,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4658050225329,-12130719221204,-2600050837175,110265016229,97849127182,0,208114143412,0,0,[],[]⟩
 else ⟨2312650099214,-3571404406363,0,13626898944,0,34651081024,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4727352387378,-11195857826933,-2370430822873,110265016229,97849127182,0,823116249674,0,0,[(2,93304136260)],[]⟩
 else (if j < 404 then ⟨2256374968500,-2877991488837,0,13626898944,0,34651081024,0,0,0,[],[]⟩
 else ⟨4741022921654,-8764639426810,-1677646575052,47916807652,130930512272,34651081024,208114143412,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨9167148734677,-12268107681781,0,34651081024,0,34651081024,0,0,0,[],[]⟩
 else ⟨5071847815251,-7456312272528,-1374902396014,15226466209,177661210994,34651081024,398166861713,0,0,[],[]⟩)
 else (if j < 412 then ⟨9236450896726,-7915921280227,0,34651081024,0,34651081024,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5262961706970,-6674547368448,-1214241436712,0,208114143412,34651081024,217126216316,0,0,[(11,67661202134)],[]⟩
 else ⟨9810333428696,-4733537223051,0,13626898944,0,13626898944,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5332263869018,-6107202016987,-1144939274664,0,208114143412,34651081024,86469906654,0,0,[(3,68464586606),(10,53179650151)],[]⟩
 else ⟨9735070716313,-3015483298571,0,13626898944,0,20855142666,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5569529742456,-1075637112615,0,208114143412,34651081024,34651081024,0,0,[(2,365053649591)],[]⟩
 else (if j < 452 then ⟨0,-1727917809953,0,0,13626898944,34651081024,0,0,0,[],[]⟩
 else ⟨4588748063281,-13147599015717,-3016279123999,110265016229,31109599950,0,1155497729885,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5247487227718,-4261238626212,0,0,31109599950,0,0,0,0,[],[]⟩
 else ⟨4728740305390,-12049449501229,-2476343197069,101428756222,106685387190,0,873885203445,0,0,[],[]⟩)
 else (if j < 460 then ⟨4683616037911,-3653422806605,0,13626898944,0,34651081024,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5474245193936,-9152661154575,-1586769696192,16903415410,191210728002,0,509201850296,0,0,[],[]⟩
 else ⟨9097846572628,-10446860863421,0,34651081024,0,34651081024,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5053667302811,-8091532232517,-1405863320855,8836260008,190441623397,34651081024,265333871237,0,0,[(2,153148023209)],[]⟩
 else ⟨9167148734677,-6944637247482,0,34651081024,0,34651081024,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5193659544921,-7243141745606,-1283543598761,0,208114143412,34651081024,159556980573,0,0,[(2,198673549352)],[]⟩
 else (if j < 472 then ⟨9741031266647,-4353050207338,0,13626898944,0,13626898944,0,0,0,[],[]⟩
 else ⟨5262961706970,-6674547368448,-1214241436712,0,208114143412,34651081024,34651081024,0,0,[(2,261871595510)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9665768554264,-2852598531274,0,13626898944,0,20855142666,0,0,0,[],[]⟩
 else ⟨5332263869018,-6037899854938,-1144939274664,0,208114143412,34651081024,57240819943,0,0,[(2,258330114436)],[]⟩)
 else (if j < 480 then ⟨9427350721723,-1835074532565,0,13626898944,0,34651081024,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5500227580407,-1075637112615,0,208114143412,34651081024,114119437971,0,0,[(2,223679033411)],[]⟩
 else ⟨0,-747447230014,0,0,13626898944,34651081024,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10583257026454,-1597007296587,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨6635196060933,-4343257026454,0,0,0,15554799975,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9648395632183,-1491450084907,0,0,0,208114143412,0,0,[],[]⟩
 else (if j < 520 then ⟨7323420877945,-3408395632183,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8713534237912,-1422147922859,0,0,0,208114143412,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9097846572628,-6058702133712,0,34651081024,0,34651081024,0,0,0,[],[]⟩
 else ⟨0,-7778672843641,-1352845760810,0,0,0,208114143412,0,0,[],[]⟩)
 else (if j < 528 then ⟨9854209804830,-3542212829004,0,0,0,7228243722,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7008789351905,-1283543598761,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨9666304180727,-2299706158594,0,0,0,18919506728,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6315376434380,-1214241436712,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨9358048559675,-1399841210165,0,0,0,34651081024,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5621963516855,-1144939274664,0,0,0,208114143412,0,0,[],[]⟩
 else (if j < 540 then ⟨7901935906202,-430416447763,0,0,0,34651081024,0,0,0,[],[]⟩
 else ⟨0,-5280000000000,-1075637112615,0,0,0,208114143412,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,34651081024,0,0,0,[],[]⟩
 else ⟨8783823521601,-4425275426695,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9730414032424,-1491450084907,0,0,0,208114143412,0,0,[],[]⟩
 else (if j < 580 then ⟨8632799303097,-7172527188627,0,153421381508,0,0,0,0,0,[],[]⟩
 else ⟨0,-8795552638153,-1422147922859,0,0,0,208114143412,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9757122827912,-3072601706056,0,21543711163,0,0,0,0,0,[],[]⟩
 else ⟨0,-7860691243882,-1352845760810,0,0,0,208114143412,0,0,[],[]⟩)
 else (if j < 588 then ⟨9219444235577,-1905227142953,0,0,53633600983,34651081024,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7004655657390,-1283543598761,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨9288746397626,-1362508578616,0,0,96420864358,34651081024,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6311242739865,-1214241436712,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨9358048559675,-860832895526,0,0,155168734653,34651081024,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5753209354611,-1144939274664,0,0,0,208114143412,0,0,[],[]⟩
 else (if j < 600 then ⟨9382250476167,-481193264172,0,0,205945551062,34651081024,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-1075637112615,0,0,0,208114143412,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,180557142857,34651081024,0,0,0,[],[]⟩
 else ⟨10155393649564,-6595302217611,0,135417300438,0,0,0,0,0,[],[⟨1,2,122,229760282983⟩]⟩)
 else (if j < 641 then ⟨0,-8877571038395,-1422147922859,0,0,0,208114143412,0,0,[],[]⟩
 else (if j < 644 then ⟨11162546641160,-2630919764192,0,0,0,0,0,0,0,[],[⟨1,2,122,251812375047⟩]⟩
 else ⟨0,-7942709644124,-1352845760810,0,0,0,208114143412,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨10321953427372,-1834758970609,0,0,0,0,0,0,0,[],[⟨2,1,286,107726249370⟩]⟩
 else ⟨0,-7007848249853,-1283543598761,0,0,0,208114143412,0,0,[],[]⟩)
 else (if j < 652 then ⟨9953004390260,-1260317878502,0,0,0,18919506728,0,0,0,[],[⟨2,1,286,95566736511⟩]⟩
 else (if j < 653 then ⟨0,-6409437641435,-1214241436712,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨9639070627164,-816322060092,0,0,0,34651081024,0,0,0,[],[⟨2,1,286,93674022496⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-5923907192563,-1144939274664,0,0,0,208114143412,0,0,[],[]⟩
 else ⟨9330443227463,-559435538186,0,0,0,34651081024,0,0,0,[],[⟨2,1,286,115239537005⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-1075637112615,0,0,0,208114143412,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-265647114397,0,0,0,34651081024,0,0,0,[],[⟨2,1,286,118354100572⟩]⟩
 else ⟨10824158599991,-3082103819084,0,0,0,0,0,0,0,[],[⟨1,2,156,185148086384⟩,⟨1,1,162,123062295525⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11042214333334,-2168175912679,0,0,0,0,0,0,0,[],[⟨1,2,156,250697837951⟩,⟨1,1,162,20324151134⟩]⟩
 else ⟨10610120819481,-1626131934509,0,0,0,0,0,0,0,[],[⟨1,1,162,271021989085⟩]⟩)
 else (if j < 717 then ⟨10705973380518,-1193702283614,0,0,0,0,0,0,0,[],[⟨1,1,162,284297188579⟩]⟩
 else (if j < 721 then ⟨10206681165408,-1546701519471,0,0,395750998917,0,0,0,0,[],[]⟩
 else ⟨0,-929745572397,0,3406724736,341232886769,5473571994,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3167424663955,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10284838077618,-3272081270435,0,0,0,0,0,0,0,[],[⟨1,2,186,388850203425⟩]⟩
 else ⟨10232460764930,-3245103678299,0,6587510786,0,0,0,0,0,[],[⟨1,2,186,423339897649⟩]⟩))
 else (if j < 777 then ⟨9621875783406,-3460559750438,0,13390752339,0,0,0,0,0,[],[⟨1,2,186,501522549042⟩]⟩
 else (if j < 781 then ⟨9209048960594,-3853492516534,0,56564000096,0,0,0,0,0,[],[⟨1,2,186,518615424393⟩]⟩
 else ⟨0,-2856919935379,0,41009200121,0,0,0,0,0,[],[⟨1,2,186,467430697136⟩]⟩))))))))

def p35_front2 : Book := ⟨35,true,false,83238738371120,-94823360676674,-3129904071441,0,4108510821770,112992116149580,34651081024,13626898944,⟨98,15,14,1,0,0,0,0⟩,p35_front2Rates⟩
def p35_front2Root : AcrossRates := ⟨0,0,0,1280000000000,-3533848723151,3533848723151,4,24⟩
def p35_front2Ext : FrontRates := ⟨120000000000,0,3533848723151,15774281168996⟩

theorem p35_front2_upper : weightedUpper p35_front2 = -3623617455579 := by decide +kernel

theorem p35_front2_private : PrivOK p35_front2 := by
  have a : groups.all (fun p => (p35_front2.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_front2Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_front2Test0 : p35_front2Keys0.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_front2Test2 : p35_front2Keys2.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_front2Test4 : p35_front2Keys4.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_front2Test6 : p35_front2Keys6.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_front2Test8 : p35_front2Keys8.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_front2Test10 : p35_front2Keys10.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_front2Test12 : p35_front2Keys12.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_front2Test14 : p35_front2Keys14.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_front2Test16 : p35_front2Keys16.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_front2Test18 : p35_front2Keys18.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_front2Test20 : p35_front2Keys20.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_front2Test22 : p35_front2Keys22.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_front2Test24 : p35_front2Keys24.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_front2Test26 : p35_front2Keys26.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_front2Test28 : p35_front2Keys28.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_front2Test30 : p35_front2Keys30.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_front2Test32 : p35_front2Keys32.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_front2Test34 : p35_front2Keys34.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_front2Test36 : p35_front2Keys36.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_front2Test38 : p35_front2Keys38.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_front2Test40 : p35_front2Keys40.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_front2Test42 : p35_front2Keys42.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_front2Test44 : p35_front2Keys44.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_front2Test46 : p35_front2Keys46.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_front2Test48 : p35_front2Keys48.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_front2Test50 : p35_front2Keys50.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_front2Test52 : p35_front2Keys52.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_front2Test54 : p35_front2Keys54.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_front2Test56 : p35_front2Keys56.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_front2Test58 : p35_front2Keys58.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_front2Test60 : p35_front2Keys60.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_front2Test62 : p35_front2Keys62.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_front2Test64 : p35_front2Keys64.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_front2Test66 : p35_front2Keys66.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_front2Test68 : p35_front2Keys68.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_front2Test70 : p35_front2Keys70.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_front2Test72 : p35_front2Keys72.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_front2Test74 : p35_front2Keys74.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_front2Test76 : p35_front2Keys76.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_front2Test78 : p35_front2Keys78.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_front2Test80 : p35_front2Keys80.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_front2Test82 : p35_front2Keys82.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_front2Test84 : p35_front2Keys84.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_front2Test86 : p35_front2Keys86.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_front2Test88 : p35_front2Keys88.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_front2Test90 : p35_front2Keys90.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_front2Test92 : p35_front2Keys92.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_front2Test94 : p35_front2Keys94.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_front2Test96 : p35_front2Keys96.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_front2Test98 : p35_front2Keys98.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_front2Test100 : p35_front2Keys100.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_front2Test102 : p35_front2Keys102.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_front2Test104 : p35_front2Keys104.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_front2Test106 : p35_front2Keys106.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_front2Test108 : p35_front2Keys108.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_front2Test110 : p35_front2Keys110.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_front2Test112 : p35_front2Keys112.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_front2Test114 : p35_front2Keys114.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_front2Test116 : p35_front2Keys116.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_front2Test118 : p35_front2Keys118.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_front2Test120 : p35_front2Keys120.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_front2Test122 : p35_front2Keys122.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_front2Test124 : p35_front2Keys124.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_front2Test126 : p35_front2Keys126.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_front2Test128 : p35_front2Keys128.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_front2Test130 : p35_front2Keys130.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_front2Test132 : p35_front2Keys132.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_front2Test134 : p35_front2Keys134.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_front2Test136 : p35_front2Keys136.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_front2Test138 : p35_front2Keys138.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_front2Test140 : p35_front2Keys140.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_front2Test142 : p35_front2Keys142.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_front2Test144 : p35_front2Keys144.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_front2Test146 : p35_front2Keys146.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_front2Test148 : p35_front2Keys148.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_front2Test150 : p35_front2Keys150.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_front2Test152 : p35_front2Keys152.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_front2Test154 : p35_front2Keys154.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_front2Test156 : p35_front2Keys156.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_front2Test158 : p35_front2Keys158.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel
private def p35_front2Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_front2Test160 : p35_front2Keys160.all (frontier35Test p35_front2 p35_front2Root p35_front2Ext) = true := by decide +kernel

theorem p35_front2_checked : Frontier35Checked p35_front2 p35_front2Root p35_front2Ext := by
  apply frontier35_of_test
  rw [show groups = p35_front2Keys0 ++ p35_front2Keys2 ++ p35_front2Keys4 ++ p35_front2Keys6 ++ p35_front2Keys8 ++ p35_front2Keys10 ++ p35_front2Keys12 ++ p35_front2Keys14 ++ p35_front2Keys16 ++ p35_front2Keys18 ++ p35_front2Keys20 ++ p35_front2Keys22 ++ p35_front2Keys24 ++ p35_front2Keys26 ++ p35_front2Keys28 ++ p35_front2Keys30 ++ p35_front2Keys32 ++ p35_front2Keys34 ++ p35_front2Keys36 ++ p35_front2Keys38 ++ p35_front2Keys40 ++ p35_front2Keys42 ++ p35_front2Keys44 ++ p35_front2Keys46 ++ p35_front2Keys48 ++ p35_front2Keys50 ++ p35_front2Keys52 ++ p35_front2Keys54 ++ p35_front2Keys56 ++ p35_front2Keys58 ++ p35_front2Keys60 ++ p35_front2Keys62 ++ p35_front2Keys64 ++ p35_front2Keys66 ++ p35_front2Keys68 ++ p35_front2Keys70 ++ p35_front2Keys72 ++ p35_front2Keys74 ++ p35_front2Keys76 ++ p35_front2Keys78 ++ p35_front2Keys80 ++ p35_front2Keys82 ++ p35_front2Keys84 ++ p35_front2Keys86 ++ p35_front2Keys88 ++ p35_front2Keys90 ++ p35_front2Keys92 ++ p35_front2Keys94 ++ p35_front2Keys96 ++ p35_front2Keys98 ++ p35_front2Keys100 ++ p35_front2Keys102 ++ p35_front2Keys104 ++ p35_front2Keys106 ++ p35_front2Keys108 ++ p35_front2Keys110 ++ p35_front2Keys112 ++ p35_front2Keys114 ++ p35_front2Keys116 ++ p35_front2Keys118 ++ p35_front2Keys120 ++ p35_front2Keys122 ++ p35_front2Keys124 ++ p35_front2Keys126 ++ p35_front2Keys128 ++ p35_front2Keys130 ++ p35_front2Keys132 ++ p35_front2Keys134 ++ p35_front2Keys136 ++ p35_front2Keys138 ++ p35_front2Keys140 ++ p35_front2Keys142 ++ p35_front2Keys144 ++ p35_front2Keys146 ++ p35_front2Keys148 ++ p35_front2Keys150 ++ p35_front2Keys152 ++ p35_front2Keys154 ++ p35_front2Keys156 ++ p35_front2Keys158 ++ p35_front2Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_front2Test0, p35_front2Test2, p35_front2Test4, p35_front2Test6, p35_front2Test8, p35_front2Test10, p35_front2Test12, p35_front2Test14, p35_front2Test16, p35_front2Test18, p35_front2Test20, p35_front2Test22, p35_front2Test24, p35_front2Test26, p35_front2Test28, p35_front2Test30, p35_front2Test32, p35_front2Test34, p35_front2Test36, p35_front2Test38, p35_front2Test40, p35_front2Test42, p35_front2Test44, p35_front2Test46, p35_front2Test48, p35_front2Test50, p35_front2Test52, p35_front2Test54, p35_front2Test56, p35_front2Test58, p35_front2Test60, p35_front2Test62, p35_front2Test64, p35_front2Test66, p35_front2Test68, p35_front2Test70, p35_front2Test72, p35_front2Test74, p35_front2Test76, p35_front2Test78, p35_front2Test80, p35_front2Test82, p35_front2Test84, p35_front2Test86, p35_front2Test88, p35_front2Test90, p35_front2Test92, p35_front2Test94, p35_front2Test96, p35_front2Test98, p35_front2Test100, p35_front2Test102, p35_front2Test104, p35_front2Test106, p35_front2Test108, p35_front2Test110, p35_front2Test112, p35_front2Test114, p35_front2Test116, p35_front2Test118, p35_front2Test120, p35_front2Test122, p35_front2Test124, p35_front2Test126, p35_front2Test128, p35_front2Test130, p35_front2Test132, p35_front2Test134, p35_front2Test136, p35_front2Test138, p35_front2Test140, p35_front2Test142, p35_front2Test144, p35_front2Test146, p35_front2Test148, p35_front2Test150, p35_front2Test152, p35_front2Test154, p35_front2Test156, p35_front2Test158, p35_front2Test160]

end Erdos151.Order67.Master
