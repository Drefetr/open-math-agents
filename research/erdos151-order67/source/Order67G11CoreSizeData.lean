import Order67G11CoreSizeCheck

namespace Erdos151.Order67.G11Core.Orient
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def seven : Tree 7 :=
  (.fork 0 3
  (.fork 1 3
  (.fork 2 3
  (.four 0 1 2 3)
  (.fork 0 4
  (.fork 1 4
  (.fork 2 4
  (.four 0 1 2 4)
  (.fork 3 4
  (.four 0 1 3 4)
  (.fork 0 5
  (.fork 1 5
  (.fork 2 5
  (.four 0 1 2 5)
  (.fork 3 5
  (.four 0 1 3 5)
  (.fork 4 5
  (.four 0 1 4 5)
  (.leaf 1572913))))
  (.leaf 28041))
  (.fork 1 6
  (.fork 0 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 1 3 6)
  (.fork 4 6
  (.four 0 1 4 6)
  (.leaf 1610385))))
  (.leaf 844689))
  (.leaf 187241)))))
  (.fork 0 5
  (.fork 1 5
  (.fork 2 5
  (.four 0 1 2 5)
  (.fork 3 5
  (.four 0 1 3 5)
  (.leaf 200073)))
  (.fork 0 6
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 1 3 6)
  (.leaf 131081)))
  (.fork 4 5
  (.fork 4 6
  (.fork 5 6
  (.four 0 4 5 6)
  (.leaf 1179657))
  (.leaf 1441801))
  (.leaf 1245193)))
  (.fork 4 5
  (.leaf 453444)
  (.leaf 1576369))))
  (.fork 0 6
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 1 3 6)
  (.leaf 1706857)))
  (.fork 4 6
  (.leaf 1629572)
  (.leaf 166761)))
  (.fork 2 4
  (.fork 3 4
  (.fork 1 5
  (.leaf 1215345)
  (.leaf 1707441))
  (.fork 1 5
  (.leaf 354816)
  (.leaf 711680)))
  (.fork 3 4
  (.fork 1 5
  (.leaf 385344)
  (.leaf 971136))
  (.leaf 1363337))))))
  (.fork 1 5
  (.fork 0 5
  (.fork 2 5
  (.four 0 1 2 5)
  (.fork 3 5
  (.four 0 1 3 5)
  (.fork 1 6
  (.fork 0 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 1 3 6)
  (.fork 5 6
  (.four 0 1 5 6)
  (.leaf 1741457))))
  (.leaf 988049))
  (.leaf 149793))))
  (.fork 1 6
  (.fork 0 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 1 3 6)
  (.leaf 1413969)))
  (.fork 5 6
  (.fork 2 5
  (.fork 2 6
  (.four 1 2 5 6)
  (.fork 3 5
  (.fork 3 6
  (.four 1 3 5 6)
  (.leaf 398161))
  (.leaf 987985)))
  (.fork 3 5
  (.fork 3 6
  (.four 1 3 5 6)
  (.leaf 1414033))
  (.leaf 988049)))
  (.leaf 859025)))
  (.fork 2 5
  (.fork 3 5
  (.fork 4 5
  (.leaf 191329)
  (.leaf 1744297))
  (.fork 1 4
  (.leaf 674905)
  (.leaf 674889)))
  (.fork 3 5
  (.fork 1 4
  (.leaf 934801)
  (.leaf 934793))
  (.leaf 190753)))))
  (.fork 0 6
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 1 3 6)
  (.leaf 1595681)))
  (.fork 2 6
  (.fork 3 6
  (.fork 5 6
  (.leaf 1711493)
  (.leaf 18721))
  (.fork 0 5
  (.leaf 1484803)
  (.leaf 1484800)))
  (.fork 3 6
  (.fork 0 5
  (.leaf 1487106)
  (.leaf 1487104))
  (.leaf 1595681))))
  (.fork 1 4
  (.fork 2 4
  (.fork 3 4
  (.fork 4 6
  (.leaf 1596833)
  (.leaf 445281))
  (.fork 1 6
  (.leaf 1665625)
  (.leaf 1665609)))
  (.fork 3 4
  (.fork 1 6
  (.leaf 1696593)
  (.leaf 1696585))
  (.leaf 1330609)))
  (.fork 0 5
  (.fork 2 5
  (.fork 3 5
  (.leaf 1596849)
  (.leaf 674816))
  (.fork 3 5
  (.leaf 934272)
  (.leaf 452369)))
  (.fork 1 6
  (.fork 2 6
  (.fork 3 6
  (.leaf 1788209)
  (.leaf 1791761))
  (.fork 3 6
  (.leaf 1792153)
  (.leaf 1759497)))
  (.fork 4 5
  (.leaf 1788169)
  (.leaf 1653513)))))))))
  (.fork 2 3
  (.fork 0 4
  (.fork 2 4
  (.fork 1 4
  (.four 0 1 2 4)
  (.fork 3 4
  (.four 0 2 3 4)
  (.fork 0 5
  (.fork 2 5
  (.fork 1 5
  (.four 0 1 2 5)
  (.fork 3 5
  (.four 0 2 3 5)
  (.fork 4 5
  (.four 0 2 4 5)
  (.leaf 524337))))
  (.leaf 720901))
  (.fork 2 6
  (.fork 0 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 2 3 6)
  (.fork 4 6
  (.four 0 2 4 6)
  (.leaf 1647657))))
  (.leaf 1483921))
  (.leaf 187242)))))
  (.fork 0 5
  (.fork 2 5
  (.fork 1 5
  (.four 0 1 2 5)
  (.fork 3 5
  (.four 0 2 3 5)
  (.leaf 548868)))
  (.fork 0 6
  (.fork 2 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 2 3 6)
  (.leaf 131113)))
  (.fork 4 5
  (.fork 4 6
  (.fork 5 6
  (.four 0 4 5 6)
  (.leaf 1179657))
  (.leaf 98345))
  (.leaf 786481)))
  (.fork 4 5
  (.leaf 715308)
  (.leaf 966705))))
  (.fork 0 6
  (.fork 2 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 2 3 6)
  (.leaf 1132585)))
  (.fork 4 6
  (.leaf 1662004)
  (.leaf 1687593)))
  (.fork 1 4
  (.fork 3 4
  (.fork 1 5
  (.leaf 971121)
  (.leaf 909745))
  (.fork 1 5
  (.leaf 351232)
  (.leaf 715264)))
  (.fork 3 4
  (.fork 2 5
  (.leaf 647208)
  (.leaf 970800))
  (.leaf 740010))))))
  (.fork 2 5
  (.fork 0 5
  (.fork 1 5
  (.four 0 1 2 5)
  (.fork 3 5
  (.four 0 2 3 5)
  (.fork 2 6
  (.fork 0 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 2 3 6)
  (.fork 5 6
  (.four 0 2 5 6)
  (.leaf 1745953))))
  (.leaf 1131665))
  (.leaf 149794))))
  (.fork 2 6
  (.fork 0 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 2 3 6)
  (.leaf 672913)))
  (.fork 5 6
  (.fork 1 5
  (.fork 1 6
  (.four 1 2 5 6)
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.leaf 611361))
  (.leaf 992297)))
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.leaf 611361))
  (.leaf 992305)))
  (.leaf 1197201)))
  (.fork 1 5
  (.fork 3 5
  (.fork 4 5
  (.leaf 215394)
  (.leaf 967793))
  (.fork 2 4
  (.leaf 412882)
  (.leaf 412818)))
  (.fork 3 5
  (.fork 2 4
  (.leaf 935025)
  (.leaf 943817))
  (.leaf 1716513)))))
  (.fork 0 6
  (.fork 2 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.four 0 2 3 6)
  (.leaf 1595682)))
  (.fork 1 6
  (.fork 3 6
  (.fork 5 6
  (.leaf 1715253)
  (.leaf 1749025))
  (.fork 0 5
  (.leaf 1480707)
  (.leaf 1447625)))
  (.fork 3 6
  (.fork 0 5
  (.leaf 1486881)
  (.leaf 1486880))
  (.leaf 1595682))))
  (.fork 2 4
  (.fork 1 4
  (.fork 3 4
  (.fork 4 6
  (.leaf 1329570)
  (.leaf 1676393))
  (.fork 2 6
  (.leaf 1632978)
  (.leaf 1632914)))
  (.fork 3 4
  (.fork 2 6
  (.leaf 1696873)
  (.leaf 1435337))
  (.leaf 975281)))
  (.fork 0 5
  (.fork 1 5
  (.fork 3 5
  (.leaf 1596850)
  (.leaf 419529))
  (.fork 3 5
  (.leaf 933936)
  (.leaf 714289)))
  (.fork 2 6
  (.fork 1 6
  (.fork 3 6
  (.leaf 1788322)
  (.leaf 1480850))
  (.fork 3 6
  (.leaf 1169097)
  (.leaf 1717793)))
  (.fork 4 5
  (.leaf 1788066)
  (.leaf 1250825))))))))
  (.fork 0 4
  (.fork 1 4
  (.fork 2 4
  (.four 0 1 2 4)
  (.fork 0 5
  (.fork 1 5
  (.fork 4 5
  (.four 0 1 4 5)
  (.fork 2 5
  (.four 0 1 2 5)
  (.leaf 1794097)))
  (.fork 0 6
  (.fork 1 6
  (.fork 4 6
  (.four 0 1 4 6)
  (.fork 2 6
  (.four 0 1 2 6)
  (.leaf 98313)))
  (.fork 5 6
  (.leaf 1247747)
  (.leaf 884745)))
  (.fork 3 4
  (.leaf 1215362)
  (.leaf 1600433))))
  (.fork 0 6
  (.fork 1 6
  (.fork 4 6
  (.four 0 1 4 6)
  (.fork 2 6
  (.four 0 1 2 6)
  (.leaf 1495145)))
  (.fork 3 4
  (.leaf 1707330)
  (.leaf 187753)))
  (.fork 3 4
  (.fork 1 5
  (.leaf 396608)
  (.leaf 1215360))
  (.leaf 1369993)))))
  (.fork 0 5
  (.fork 0 6
  (.fork 2 5
  (.fork 1 5
  (.four 0 1 2 5)
  (.fork 2 6
  (.fork 5 6
  (.four 0 2 5 6)
  (.fork 1 6
  (.four 0 1 2 6)
  (.leaf 1179657)))
  (.fork 4 5
  (.fork 2 4
  (.four 0 2 4 5)
  (.leaf 219139))
  (.leaf 786441))))
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 5 6
  (.fork 1 5
  (.four 0 1 5 6)
  (.leaf 1247747))
  (.leaf 884745)))
  (.fork 4 6
  (.leaf 1337347)
  (.leaf 98313))))
  (.fork 2 5
  (.fork 1 5
  (.four 0 1 2 5)
  (.fork 4 5
  (.fork 2 4
  (.four 0 2 4 5)
  (.leaf 1324593))
  (.leaf 1653521)))
  (.fork 3 4
  (.leaf 1215409)
  (.leaf 1628945))))
  (.fork 0 6
  (.fork 2 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 4 6
  (.fork 2 4
  (.four 0 2 4 6)
  (.leaf 210473))
  (.leaf 703761)))
  (.fork 3 4
  (.leaf 1707369)
  (.leaf 453905)))
  (.fork 2 4
  (.fork 3 4
  (.fork 2 5
  (.leaf 658472)
  (.leaf 1215024))
  (.leaf 743082))
  (.fork 3 4
  (.fork 1 5
  (.fork 2 5
  (.leaf 1435283)
  (.leaf 388107))
  (.leaf 1696080))
  (.leaf 738985))))))
  (.fork 0 5
  (.fork 1 5
  (.fork 2 5
  (.four 0 1 2 5)
  (.fork 0 6
  (.fork 1 6
  (.fork 5 6
  (.four 0 1 5 6)
  (.fork 2 6
  (.four 0 1 2 6)
  (.leaf 1196129)))
  (.fork 3 5
  (.leaf 1596674)
  (.leaf 150817)))
  (.fork 3 5
  (.fork 1 4
  (.leaf 285952)
  (.leaf 1329536))
  (.leaf 1251209))))
  (.fork 0 6
  (.fork 2 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 5 6
  (.fork 2 5
  (.four 0 2 5 6)
  (.leaf 124449))
  (.leaf 642385)))
  (.fork 3 5
  (.leaf 1596705)
  (.leaf 478545)))
  (.fork 2 5
  (.fork 3 5
  (.fork 2 4
  (.leaf 547872)
  (.leaf 1329200))
  (.leaf 681634))
  (.fork 3 5
  (.fork 1 4
  (.fork 2 4
  (.leaf 1259155)
  (.leaf 474123))
  (.leaf 1782032))
  (.leaf 714401)))))
  (.fork 0 6
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 3 6
  (.fork 1 4
  (.leaf 60160)
  (.leaf 215360))
  (.leaf 1447753)))
  (.fork 2 6
  (.fork 3 6
  (.fork 2 4
  (.leaf 92704)
  (.leaf 215080))
  (.leaf 1136290))
  (.fork 3 6
  (.fork 1 4
  (.fork 2 4
  (.leaf 1455763)
  (.leaf 1358347))
  (.leaf 1487120))
  (.leaf 1660577))))
  (.fork 1 4
  (.fork 2 4
  (.fork 4 5
  (.fork 1 5
  (.fork 2 5
  (.four 1 2 4 5)
  (.leaf 1152617))
  (.leaf 1161041))
  (.fork 1 6
  (.leaf 1251217)
  (.leaf 968593)))
  (.fork 1 5
  (.fork 4 5
  (.leaf 1788000)
  (.leaf 1795697))
  (.fork 1 6
  (.fork 4 6
  (.leaf 997297)
  (.leaf 1689425))
  (.fork 5 6
  (.leaf 907081)
  (.leaf 1750665)))))
  (.fork 2 5
  (.fork 1 5
  (.fork 5 6
  (.leaf 972713)
  (.leaf 1750801))
  (.fork 2 6
  (.fork 5 6
  (.leaf 649041)
  (.leaf 1750801))
  (.fork 4 5
  (.leaf 1160969)
  (.leaf 1685129))))
  (.fork 1 6
  (.fork 2 6
  (.fork 4 6
  (.leaf 1783569)
  (.leaf 841361))
  (.fork 5 6
  (.leaf 906921)
  (.leaf 1750665)))
  (.fork 4 6
  (.leaf 931593)
  (.leaf 1685129))))))))))
  (.fork 1 4
  (.fork 2 4
  (.fork 0 4
  (.four 0 1 2 4)
  (.fork 1 5
  (.fork 2 5
  (.fork 4 5
  (.four 1 2 4 5)
  (.fork 0 5
  (.four 0 1 2 5)
  (.fork 1 6
  (.fork 2 6
  (.fork 4 6
  (.four 1 2 4 6)
  (.fork 5 6
  (.four 1 2 5 6)
  (.fork 0 6
  (.four 0 1 2 6)
  (.leaf 606993))))
  (.leaf 373393))
  (.leaf 636561))))
  (.fork 1 6
  (.fork 2 6
  (.fork 4 6
  (.four 1 2 4 6)
  (.fork 0 6
  (.four 0 1 2 6)
  (.leaf 832145)))
  (.fork 5 6
  (.fork 4 5
  (.fork 4 6
  (.four 1 4 5 6)
  (.leaf 1331985))
  (.leaf 1336081))
  (.leaf 307985)))
  (.fork 4 5
  (.fork 0 5
  (.fork 3 4
  (.leaf 150809)
  (.leaf 1786785))
  (.fork 3 4
  (.leaf 1697185)
  (.leaf 1786785)))
  (.fork 0 5
  (.fork 1 3
  (.leaf 734825)
  (.leaf 734793))
  (.fork 1 3
  (.leaf 1677713)
  (.leaf 1677705))))))
  (.fork 2 6
  (.fork 1 6
  (.fork 4 6
  (.four 1 2 4 6)
  (.fork 0 6
  (.four 0 1 2 6)
  (.leaf 865937)))
  (.fork 4 6
  (.fork 0 6
  (.fork 2 3
  (.fork 3 4
  (.fork 3 6
  (.four 2 3 4 6)
  (.fork 1 3
  (.four 1 2 3 4)
  (.leaf 92193)))
  (.leaf 547665))
  (.leaf 1493250))
  (.fork 2 3
  (.fork 3 4
  (.fork 3 6
  (.four 2 3 4 6)
  (.fork 1 3
  (.four 1 2 3 4)
  (.leaf 1127457)))
  (.leaf 1121305))
  (.leaf 1485137)))
  (.fork 0 6
  (.leaf 1389714)
  (.leaf 1496417))))
  (.fork 3 4
  (.fork 1 3
  (.fork 2 3
  (.four 1 2 3 4)
  (.fork 1 6
  (.leaf 1711109)
  (.leaf 1711117)))
  (.fork 2 3
  (.fork 2 5
  (.leaf 1223174)
  (.leaf 1223302))
  (.fork 4 5
  (.leaf 1120774)
  (.leaf 183329))))
  (.fork 1 6
  (.fork 0 6
  (.leaf 477009)
  (.leaf 1479497))
  (.fork 2 5
  (.leaf 1595977)
  (.leaf 1427013)))))))
  (.fork 0 4
  (.fork 1 5
  (.fork 0 5
  (.fork 2 5
  (.four 0 1 2 5)
  (.fork 4 5
  (.four 0 1 4 5)
  (.fork 1 6
  (.fork 0 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 4 6
  (.four 0 1 4 6)
  (.fork 5 6
  (.four 0 1 5 6)
  (.leaf 1753745))))
  (.leaf 1250193))
  (.leaf 112345))))
  (.fork 1 6
  (.fork 0 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 4 6
  (.four 0 1 4 6)
  (.leaf 1446737)))
  (.fork 5 6
  (.fork 2 5
  (.fork 2 6
  (.four 1 2 5 6)
  (.fork 4 5
  (.fork 4 6
  (.four 1 4 5 6)
  (.leaf 365393))
  (.leaf 1250129)))
  (.fork 4 5
  (.fork 4 6
  (.four 1 4 5 6)
  (.leaf 1446801))
  (.leaf 1250193)))
  (.leaf 1135505)))
  (.fork 2 5
  (.fork 4 5
  (.fork 3 5
  (.leaf 187737)
  (.leaf 1762217))
  (.fork 1 3
  (.leaf 648801)
  (.leaf 648777)))
  (.fork 4 5
  (.fork 1 3
  (.leaf 1152913)
  (.leaf 1152905))
  (.leaf 179417)))))
  (.fork 0 6
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 4 6
  (.four 0 1 4 6)
  (.leaf 1587929)))
  (.fork 2 6
  (.fork 4 6
  (.fork 5 6
  (.leaf 1696645)
  (.leaf 14041))
  (.fork 0 5
  (.leaf 1487876)
  (.leaf 1487872)))
  (.fork 4 6
  (.fork 0 5
  (.leaf 1476802)
  (.leaf 1476800))
  (.leaf 1587929))))
  (.fork 1 3
  (.fork 2 3
  (.fork 3 4
  (.fork 3 6
  (.leaf 1600409)
  (.leaf 448345))
  (.fork 1 6
  (.leaf 1662049)
  (.leaf 1662025)))
  (.fork 3 4
  (.fork 1 6
  (.leaf 1711441)
  (.leaf 1711433))
  (.leaf 1329073)))
  (.fork 0 5
  (.fork 2 5
  (.fork 4 5
  (.leaf 1600433)
  (.leaf 648704))
  (.fork 4 5
  (.leaf 1148800)
  (.leaf 445649)))
  (.fork 1 6
  (.fork 2 6
  (.fork 4 6
  (.leaf 1783537)
  (.leaf 1788625))
  (.fork 4 6
  (.leaf 1784481)
  (.leaf 1689801)))
  (.fork 3 5
  (.leaf 1783497)
  (.leaf 1661129)))))))
  (.fork 1 5
  (.fork 2 5
  (.fork 0 5
  (.four 0 1 2 5)
  (.fork 1 6
  (.fork 2 6
  (.fork 5 6
  (.four 1 2 5 6)
  (.fork 0 6
  (.four 0 1 2 6)
  (.leaf 889489)))
  (.fork 1 3
  (.fork 3 5
  (.fork 2 3
  (.four 1 2 3 5)
  (.leaf 1370201))
  (.leaf 1086097))
  (.fork 4 5
  (.leaf 1632977)
  (.leaf 1251153))))
  (.fork 4 5
  (.fork 3 5
  (.leaf 1783209)
  (.leaf 1762217))
  (.fork 1 3
  (.leaf 1620881)
  (.leaf 1620873)))))
  (.fork 1 6
  (.fork 0 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 5 6
  (.fork 0 5
  (.four 0 1 5 6)
  (.fork 4 5
  (.fork 4 6
  (.four 1 4 5 6)
  (.leaf 1446545))
  (.leaf 1249937)))
  (.leaf 1184401)))
  (.fork 1 3
  (.fork 3 6
  (.leaf 1358945)
  (.leaf 397969))
  (.fork 4 5
  (.leaf 1775825)
  (.leaf 1251217))))
  (.fork 4 5
  (.fork 0 5
  (.fork 1 3
  (.leaf 1357713)
  (.leaf 1357705))
  (.fork 1 3
  (.leaf 1632994)
  (.leaf 1775818)))
  (.fork 0 5
  (.leaf 183513)
  (.leaf 1684505)))))
  (.fork 1 6
  (.fork 2 6
  (.fork 0 6
  (.four 0 1 2 6)
  (.fork 4 6
  (.fork 3 6
  (.leaf 1488241)
  (.leaf 1758065))
  (.fork 1 3
  (.leaf 441681)
  (.leaf 441673))))
  (.fork 4 6
  (.fork 0 6
  (.fork 1 3
  (.leaf 472913)
  (.leaf 472905))
  (.fork 1 3
  (.leaf 449762)
  (.leaf 1480906)))
  (.fork 0 6
  (.leaf 1592025)
  (.leaf 963609))))
  (.fork 1 3
  (.fork 2 3
  (.fork 3 4
  (.fork 2 5
  (.leaf 647693)
  (.leaf 971278))
  (.leaf 739989))
  (.fork 3 4
  (.fork 0 5
  (.fork 2 5
  (.leaf 1435290)
  (.leaf 1696269))
  (.leaf 1696586))
  (.leaf 1596297)))
  (.fork 2 5
  (.fork 0 5
  (.fork 5 6
  (.leaf 1231749)
  (.leaf 1750025))
  (.fork 2 6
  (.fork 5 6
  (.leaf 1699209)
  (.leaf 1750025))
  (.fork 3 5
  (.leaf 1784521)
  (.leaf 1759369))))
  (.fork 0 6
  (.fork 2 6
  (.fork 3 6
  (.leaf 1788297)
  (.leaf 1594889))
  (.fork 5 6
  (.leaf 1231493)
  (.leaf 1755273)))
  (.fork 3 6
  (.leaf 1489609)
  (.leaf 1759369)))))))))
  (.fork 2 5
  (.fork 0 5
  (.fork 1 5
  (.four 0 1 2 5)
  (.fork 2 6
  (.fork 0 6
  (.fork 5 6
  (.four 0 2 5 6)
  (.fork 1 6
  (.four 0 1 2 6)
  (.leaf 1197186)))
  (.fork 5 6
  (.fork 1 6
  (.fork 2 3
  (.fork 3 6
  (.fork 3 5
  (.four 2 3 5 6)
  (.fork 1 3
  (.four 1 2 3 6)
  (.leaf 1322033)))
  (.leaf 1116433))
  (.leaf 1723778))
  (.fork 2 3
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.leaf 545817))
  (.leaf 1322009))
  (.leaf 972674)))
  (.fork 1 6
  (.leaf 926866)
  (.leaf 1197314))))
  (.fork 4 5
  (.fork 0 4
  (.fork 2 4
  (.four 0 2 4 5)
  (.fork 0 6
  (.leaf 1600025)
  (.leaf 1600024)))
  (.fork 2 4
  (.fork 2 3
  (.leaf 1390193)
  (.leaf 1490249))
  (.fork 3 5
  (.leaf 1324081)
  (.leaf 189977))))
  (.fork 0 6
  (.fork 1 6
  (.leaf 788185)
  (.leaf 1402641))
  (.fork 2 3
  (.leaf 967705)
  (.leaf 968729))))))
  (.fork 1 5
  (.fork 2 6
  (.fork 1 6
  (.fork 5 6
  (.four 1 2 5 6)
  (.fork 0 6
  (.four 0 1 2 6)
  (.leaf 894609)))
  (.fork 5 6
  (.fork 0 6
  (.fork 2 3
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.fork 1 3
  (.four 1 2 3 5)
  (.leaf 207401)))
  (.leaf 657681))
  (.leaf 1231682))
  (.fork 2 3
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.fork 1 3
  (.four 1 2 3 5)
  (.leaf 1418281)))
  (.leaf 1354777))
  (.leaf 1133329)))
  (.fork 0 6
  (.leaf 1156242)
  (.leaf 1197353))))
  (.fork 3 5
  (.fork 1 3
  (.fork 2 3
  (.four 1 2 3 5)
  (.fork 1 6
  (.leaf 1629188)
  (.leaf 1629196)))
  (.fork 2 3
  (.fork 2 4
  (.leaf 1394694)
  (.leaf 1394822))
  (.fork 4 5
  (.leaf 1353734)
  (.leaf 183337))))
  (.fork 1 6
  (.fork 0 6
  (.leaf 452369)
  (.leaf 1098505))
  (.fork 2 4
  (.leaf 1706057)
  (.leaf 1226308)))))
  (.fork 2 6
  (.fork 0 6
  (.fork 1 6
  (.four 0 1 2 6)
  (.fork 5 6
  (.fork 2 3
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.leaf 207385))
  (.leaf 207897))
  (.leaf 1697602))
  (.leaf 1197314)))
  (.fork 5 6
  (.fork 1 6
  (.fork 2 3
  (.fork 3 6
  (.fork 3 5
  (.four 2 3 5 6)
  (.fork 1 3
  (.four 1 2 3 6)
  (.leaf 992305)))
  (.leaf 469529))
  (.leaf 675089))
  (.fork 2 3
  (.fork 3 5
  (.fork 3 6
  (.four 2 3 5 6)
  (.leaf 1418265))
  (.leaf 992281))
  (.leaf 1133321)))
  (.fork 1 6
  (.leaf 1197361)
  (.leaf 1197329))))
  (.fork 2 3
  (.fork 3 5
  (.fork 1 3
  (.fork 2 4
  (.leaf 934918)
  (.leaf 935046))
  (.fork 2 4
  (.leaf 1662148)
  (.leaf 1782916)))
  (.fork 1 3
  (.leaf 1706265)
  (.leaf 1706249)))
  (.fork 2 4
  (.fork 4 5
  (.fork 0 4
  (.leaf 1166601)
  (.leaf 1779865))
  (.leaf 183321))
  (.fork 0 6
  (.fork 1 6
  (.fork 3 6
  (.leaf 1796249)
  (.leaf 1706121))
  (.fork 4 6
  (.leaf 931460)
  (.leaf 1689737)))
  (.fork 3 6
  (.leaf 1165465)
  (.leaf 1722505))))))))
  (.fork 0 6
  (.fork 1 6
  (.fork 2 6
  (.four 0 1 2 6)
  (.fork 5 6
  (.fork 0 5
  (.fork 1 5
  (.four 0 1 5 6)
  (.fork 0 4
  (.leaf 150722)
  (.leaf 150720)))
  (.fork 1 5
  (.fork 1 3
  (.leaf 386833)
  (.leaf 386825))
  (.fork 3 6
  (.leaf 123665)
  (.leaf 1705681))))
  (.fork 0 4
  (.fork 2 4
  (.leaf 1738777)
  (.leaf 1738905))
  (.fork 1 3
  (.leaf 1749777)
  (.leaf 1755337)))))
  (.fork 2 6
  (.fork 4 6
  (.fork 0 4
  (.fork 2 4
  (.four 0 2 4 6)
  (.fork 0 5
  (.leaf 187417)
  (.leaf 187416)))
  (.fork 2 4
  (.fork 2 3
  (.leaf 734825)
  (.leaf 1784713))
  (.fork 3 6
  (.leaf 209961)
  (.leaf 1594905))))
  (.fork 0 5
  (.fork 1 5
  (.leaf 100057)
  (.leaf 743185))
  (.fork 2 3
  (.leaf 1688601)
  (.leaf 1689625))))
  (.fork 0 4
  (.fork 4 6
  (.fork 2 4
  (.fork 0 5
  (.leaf 1476633)
  (.leaf 1476632))
  (.fork 0 5
  (.leaf 1476761)
  (.leaf 919144)))
  (.fork 2 4
  (.leaf 1587930)
  (.leaf 1591961)))
  (.fork 0 5
  (.fork 5 6
  (.fork 1 5
  (.leaf 1067712)
  (.leaf 808720))
  (.leaf 1749777))
  (.fork 1 3
  (.fork 2 3
  (.fork 3 4
  (.leaf 1698001)
  (.leaf 1692305))
  (.fork 3 5
  (.leaf 1784473)
  (.leaf 1759369)))
  (.fork 3 4
  (.leaf 1697993)
  (.leaf 1759881)))))))
  (.fork 1 3
  (.fork 2 3
  (.fork 3 6
  (.fork 1 6
  (.fork 2 6
  (.four 1 2 3 6)
  (.fork 1 5
  (.leaf 1487364)
  (.leaf 1487372)))
  (.fork 2 6
  (.fork 2 4
  (.leaf 1164293)
  (.leaf 1164421))
  (.fork 3 4
  (.leaf 1155589)
  (.leaf 1328665))))
  (.fork 1 5
  (.fork 0 5
  (.leaf 1627921)
  (.leaf 410377))
  (.fork 2 4
  (.leaf 1214537)
  (.leaf 1717828))))
  (.fork 1 5
  (.fork 3 5
  (.fork 0 5
  (.fork 1 6
  (.leaf 1629457)
  (.leaf 1629449))
  (.fork 1 6
  (.leaf 1362330)
  (.leaf 934794)))
  (.fork 0 5
  (.leaf 1214385)
  (.leaf 740401)))
  (.fork 1 6
  (.fork 3 6
  (.fork 2 6
  (.leaf 453132)
  (.leaf 1163789))
  (.leaf 1214537))
  (.fork 0 4
  (.fork 2 4
  (.fork 4 5
  (.leaf 1160708)
  (.leaf 707593))
  (.fork 4 5
  (.leaf 1160836)
  (.leaf 968841)))
  (.fork 4 6
  (.leaf 1493257)
  (.leaf 968841))))))
  (.fork 2 4
  (.fork 0 4
  (.fork 2 6
  (.fork 4 6
  (.leaf 1452425)
  (.leaf 952561))
  (.fork 0 5
  (.fork 4 5
  (.leaf 1787908)
  (.leaf 967729))
  (.fork 3 4
  (.leaf 1264393)
  (.leaf 1426985))))
  (.fork 2 6
  (.fork 4 6
  (.leaf 1498385)
  (.leaf 1624785))
  (.fork 3 4
  (.leaf 971953)
  (.leaf 1759913))))
  (.fork 0 5
  (.fork 1 5
  (.fork 1 6
  (.fork 5 6
  (.leaf 972393)
  (.leaf 1738961))
  (.fork 4 5
  (.leaf 1771721)
  (.leaf 1689801)))
  (.fork 4 5
  (.leaf 1771728)
  (.leaf 1756369)))
  (.fork 1 6
  (.fork 2 6
  (.fork 3 6
  (.leaf 1788113)
  (.leaf 1100433))
  (.fork 5 6
  (.leaf 1231529)
  (.leaf 1755273)))
  (.fork 3 6
  (.leaf 1165513)
  (.leaf 1722505))))))))))

theorem seven_checked : check (initial 7) 0 seven = true := by decide +kernel

#print axioms seven_checked
end Erdos151.Order67.G11Core.Orient
