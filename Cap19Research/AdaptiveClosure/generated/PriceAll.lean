import PriceSelect
import PriceS20
import PriceS21
import PriceS22
import PriceS23
import PriceS24
import PriceS25
import PriceS26
import PriceS27
import PriceS28
import PriceS29
import PriceS30
import PriceS31
import PriceS32
import PriceS33
import PriceS34
import PriceS35
import PriceS36
import PriceS37
import PriceS38
import PriceS39
import PriceS40
import PriceS41
import PriceS42
import PriceS43
import PriceS44
import PriceS45
import PriceS46
import PriceS47
import PriceS48
import PriceS49
import PriceS50
import PriceS51
import PriceS52
import PriceS53
import PriceS54
import PriceS55
import PriceS56
import PriceS57
import PriceS58
import PriceS59
import PriceS60
import PriceS61
import PriceS62
import PriceS63
import PriceS64
import PriceS65
import PriceS66
import PriceS67
import PriceS68
import PriceS69
import PriceS70
import PriceS71
import PriceS72
import PriceS73
import PriceS74
import PriceS75
import PriceS76
import PriceS77
import PriceS78
import PriceS79
import PriceS80
import PriceS81
import PriceS82
import PriceS83
import PriceS84
import PriceS85
import PriceS86
import PriceS87
import PriceS88
import PriceS89
import PriceS90
import PriceS91
import PriceS92
import PriceS93
import PriceS94
import PriceS95
import PriceS96
import PriceS97
import PriceS98
import PriceS99
import PriceS100
import PriceS101
import PriceS102
import PriceS103
import PriceS104
import PriceS105
import PriceS106
import PriceS107
import PriceS108
import PriceS109
import PriceS110
import PriceS111
import PriceS112
import PriceS113
import PriceS114
import PriceS115
import PriceS116
import PriceS117
import PriceS118
import PriceS119
import PriceS120
import PriceS121
import PriceS122
import PriceS123
import PriceS124
import PriceS125
import PriceS126
import PriceS127
import PriceS128
import PriceS129
import PriceS130
import PriceS131
import PriceS132
import PriceS133
import PriceS134
import PriceS135
import PriceS136
import PriceS137
import PriceS138
import PriceS139
import PriceS140
import PriceS141
import PriceS142
import PriceS143
import PriceS144
import PriceS145
import PriceS146
import PriceS147

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem originalDirections : bids147 = [sheet1.bid,sheet2.bid,sheet3.bid,sheet4.bid,sheet5.bid,sheet6.bid,sheet7.bid,sheet8.bid,sheet9.bid,sheet10.bid,sheet11.bid,sheet12.bid,sheet13.bid,sheet14.bid,sheet15.bid,sheet16.bid,sheet17.bid,sheet18.bid,sheet19.bid,sheet20.bid,sheet21.bid,sheet22.bid,sheet23.bid,sheet24.bid,sheet25.bid,sheet26.bid,sheet27.bid,sheet28.bid,sheet29.bid,sheet30.bid,sheet31.bid,sheet32.bid,sheet33.bid,sheet34.bid,sheet35.bid,sheet36.bid,sheet37.bid,sheet38.bid,sheet39.bid,sheet40.bid,sheet41.bid,sheet42.bid,sheet43.bid,sheet44.bid,sheet45.bid,sheet46.bid,sheet47.bid,sheet48.bid,sheet49.bid,sheet50.bid,sheet51.bid,sheet52.bid,sheet53.bid,sheet54.bid,sheet55.bid,sheet56.bid,sheet57.bid,sheet58.bid,sheet59.bid,sheet60.bid,sheet61.bid] := by rfl
theorem originalFloors : (List.range 146).map flo18 = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,24,27,30,33,36,39,42,45,50,54,58,63,67,71,76,81,87,93,98,104,110,116,123,128,135,141,148,155,163,171,178,187,195,203,212,222,230,238,247,257,266,275,284,294,305,315,325,337,350,362,375,388,400,414,427,439,452,465,479,494,509,525,540,555,570,584,600,618,635,652,669,686,703,719,736,755,774,793,812,833,854,876,897,916,937,958,980,1000,1023,1045,1069,1093,1116,1139,1163,1187,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000] := by decide +kernel
/-- An interior marked degree attains the certified last bound. -/
theorem interior28 : has sheet28.liveMask 0 = true ∧ (sheet28.live 0).last = 1429354 ∧
    sheet28.bid.selected (-19) ⟨16,0,0,15,true⟩ false 0 0 = 1429354 := by decide +kernel
#print axioms originalDirections
#print axioms originalFloors
#print axioms interior28
theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 147 → (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k) s := by
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 20) (u := 147) support20 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 21) (u := 147) support21 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 22) (u := 147) support22 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 23) (u := 147) support23 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 24) (u := 147) support24 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 25) (u := 147) support25 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 26) (u := 147) support26 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 27) (u := 147) support27 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 28) (u := 147) support28 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 29) (u := 147) support29 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 30) (u := 147) support30 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 31) (u := 147) support31 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 32) (u := 147) support32 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 33) (u := 147) support33 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 34) (u := 147) support34 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 35) (u := 147) support35 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 36) (u := 147) support36 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 37) (u := 147) support37 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 38) (u := 147) support38 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 39) (u := 147) support39 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 40) (u := 147) support40 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 41) (u := 147) support41 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 42) (u := 147) support42 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 43) (u := 147) support43 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 44) (u := 147) support44 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 45) (u := 147) support45 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 46) (u := 147) support46 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 47) (u := 147) support47 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 48) (u := 147) support48 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 49) (u := 147) support49 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 50) (u := 147) support50 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 51) (u := 147) support51 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 52) (u := 147) support52 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 53) (u := 147) support53 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 54) (u := 147) support54 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 55) (u := 147) support55 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 56) (u := 147) support56 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 57) (u := 147) support57 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 58) (u := 147) support58 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 59) (u := 147) support59 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 60) (u := 147) support60 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 61) (u := 147) support61 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 62) (u := 147) support62 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 63) (u := 147) support63 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 64) (u := 147) support64 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 65) (u := 147) support65 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 66) (u := 147) support66 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 67) (u := 147) support67 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 68) (u := 147) support68 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 69) (u := 147) support69 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 70) (u := 147) support70 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 71) (u := 147) support71 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 72) (u := 147) support72 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 73) (u := 147) support73 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 74) (u := 147) support74 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 75) (u := 147) support75 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 76) (u := 147) support76 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 77) (u := 147) support77 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 78) (u := 147) support78 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 79) (u := 147) support79 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 80) (u := 147) support80 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 81) (u := 147) support81 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 82) (u := 147) support82 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 83) (u := 147) support83 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 84) (u := 147) support84 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 85) (u := 147) support85 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 86) (u := 147) support86 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 87) (u := 147) support87 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 88) (u := 147) support88 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 89) (u := 147) support89 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 90) (u := 147) support90 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 91) (u := 147) support91 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 92) (u := 147) support92 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 93) (u := 147) support93 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 94) (u := 147) support94 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 95) (u := 147) support95 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 96) (u := 147) support96 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 97) (u := 147) support97 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 98) (u := 147) support98 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 99) (u := 147) support99 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 100) (u := 147) support100 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 101) (u := 147) support101 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 102) (u := 147) support102 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 103) (u := 147) support103 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 104) (u := 147) support104 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 105) (u := 147) support105 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 106) (u := 147) support106 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 107) (u := 147) support107 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 108) (u := 147) support108 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 109) (u := 147) support109 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 110) (u := 147) support110 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 111) (u := 147) support111 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 112) (u := 147) support112 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 113) (u := 147) support113 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 114) (u := 147) support114 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 115) (u := 147) support115 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 116) (u := 147) support116 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 117) (u := 147) support117 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 118) (u := 147) support118 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 119) (u := 147) support119 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 120) (u := 147) support120 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 121) (u := 147) support121 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 122) (u := 147) support122 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 123) (u := 147) support123 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 124) (u := 147) support124 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 125) (u := 147) support125 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 126) (u := 147) support126 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 127) (u := 147) support127 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 128) (u := 147) support128 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 129) (u := 147) support129 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 130) (u := 147) support130 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 131) (u := 147) support131 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 132) (u := 147) support132 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 133) (u := 147) support133 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 134) (u := 147) support134 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 135) (u := 147) support135 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 136) (u := 147) support136 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 137) (u := 147) support137 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 138) (u := 147) support138 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 139) (u := 147) support139 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 140) (u := 147) support140 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 141) (u := 147) support141 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 142) (u := 147) support142 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 143) (u := 147) support143 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 144) (u := 147) support144 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 145) (u := 147) support145 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 146) (u := 147) support146 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 147) (u := 147) support147 ?_
  intro i h₁ h₂
  omega
theorem kernelChecked147 : Grid147.check bids147 = true := by
  apply Grid147.check_of_certified
  intro s k lo hi
  exact allRowsValid s (by omega) hi k (by omega) (by omega) valid
theorem kernelCovered147 : Covered := Grid147.sound kernelChecked147
#print axioms kernelChecked147
#print axioms kernelCovered147

end Erdos151.PriceCheck.Replay
