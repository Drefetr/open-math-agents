import Band176_0
import Band176_1
import Band176_2
import Band176_3
import Band176_4
import Band176_5
import Band176_6
import Band176_7
import Band176_8
import Band176_9
import Band176_10
import Band176_11
import Band176_12
import Band176_13
import Band176_14
import Band176_15
import Band176_16
import Band176_17
import Band176_18
import Band176_19
import Certified176

namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 176 → Certified choose → ∀ k, 20+k ≤ s → Row s k := by
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 20) (u := 176) support20 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 21) (u := 176) support21 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 22) (u := 176) support22 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 23) (u := 176) support23 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 24) (u := 176) support24 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 25) (u := 176) support25 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 26) (u := 176) support26 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 27) (u := 176) support27 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 28) (u := 176) support28 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 29) (u := 176) support29 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 30) (u := 176) support30 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 31) (u := 176) support31 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 32) (u := 176) support32 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 33) (u := 176) support33 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 34) (u := 176) support34 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 35) (u := 176) support35 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 36) (u := 176) support36 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 37) (u := 176) support37 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 38) (u := 176) support38 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 39) (u := 176) support39 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 40) (u := 176) support40 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 41) (u := 176) support41 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 42) (u := 176) support42 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 43) (u := 176) support43 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 44) (u := 176) support44 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 45) (u := 176) support45 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 46) (u := 176) support46 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 47) (u := 176) support47 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 48) (u := 176) support48 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 49) (u := 176) support49 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 50) (u := 176) support50 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 51) (u := 176) support51 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 52) (u := 176) support52 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 53) (u := 176) support53 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 54) (u := 176) support54 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 55) (u := 176) support55 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 56) (u := 176) support56 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 57) (u := 176) support57 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 58) (u := 176) support58 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 59) (u := 176) support59 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 60) (u := 176) support60 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 61) (u := 176) support61 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 62) (u := 176) support62 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 63) (u := 176) support63 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 64) (u := 176) support64 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 65) (u := 176) support65 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 66) (u := 176) support66 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 67) (u := 176) support67 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 68) (u := 176) support68 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 69) (u := 176) support69 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 70) (u := 176) support70 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 71) (u := 176) support71 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 72) (u := 176) support72 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 73) (u := 176) support73 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 74) (u := 176) support74 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 75) (u := 176) support75 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 76) (u := 176) support76 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 77) (u := 176) support77 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 78) (u := 176) support78 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 79) (u := 176) support79 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 80) (u := 176) support80 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 81) (u := 176) support81 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 82) (u := 176) support82 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 83) (u := 176) support83 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 84) (u := 176) support84 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 85) (u := 176) support85 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 86) (u := 176) support86 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 87) (u := 176) support87 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 88) (u := 176) support88 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 89) (u := 176) support89 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 90) (u := 176) support90 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 91) (u := 176) support91 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 92) (u := 176) support92 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 93) (u := 176) support93 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 94) (u := 176) support94 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 95) (u := 176) support95 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 96) (u := 176) support96 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 97) (u := 176) support97 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 98) (u := 176) support98 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 99) (u := 176) support99 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 100) (u := 176) support100 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 101) (u := 176) support101 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 102) (u := 176) support102 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 103) (u := 176) support103 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 104) (u := 176) support104 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 105) (u := 176) support105 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 106) (u := 176) support106 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 107) (u := 176) support107 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 108) (u := 176) support108 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 109) (u := 176) support109 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 110) (u := 176) support110 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 111) (u := 176) support111 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 112) (u := 176) support112 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 113) (u := 176) support113 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 114) (u := 176) support114 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 115) (u := 176) support115 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 116) (u := 176) support116 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 117) (u := 176) support117 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 118) (u := 176) support118 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 119) (u := 176) support119 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 120) (u := 176) support120 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 121) (u := 176) support121 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 122) (u := 176) support122 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 123) (u := 176) support123 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 124) (u := 176) support124 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 125) (u := 176) support125 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 126) (u := 176) support126 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 127) (u := 176) support127 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 128) (u := 176) support128 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 129) (u := 176) support129 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 130) (u := 176) support130 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 131) (u := 176) support131 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 132) (u := 176) support132 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 133) (u := 176) support133 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 134) (u := 176) support134 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 135) (u := 176) support135 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 136) (u := 176) support136 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 137) (u := 176) support137 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 138) (u := 176) support138 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 139) (u := 176) support139 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 140) (u := 176) support140 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 141) (u := 176) support141 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 142) (u := 176) support142 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 143) (u := 176) support143 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 144) (u := 176) support144 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 145) (u := 176) support145 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 146) (u := 176) support146 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 147) (u := 176) support147 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 148) (u := 176) support148 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 149) (u := 176) support149 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 150) (u := 176) support150 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 151) (u := 176) support151 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 152) (u := 176) support152 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 153) (u := 176) support153 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 154) (u := 176) support154 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 155) (u := 176) support155 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 156) (u := 176) support156 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 157) (u := 176) support157 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 158) (u := 176) support158 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 159) (u := 176) support159 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 160) (u := 176) support160 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 161) (u := 176) support161 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 162) (u := 176) support162 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 163) (u := 176) support163 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 164) (u := 176) support164 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 165) (u := 176) support165 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 166) (u := 176) support166 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 167) (u := 176) support167 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 168) (u := 176) support168 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 169) (u := 176) support169 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 170) (u := 176) support170 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 171) (u := 176) support171 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 172) (u := 176) support172 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 173) (u := 176) support173 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 174) (u := 176) support174 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 175) (u := 176) support175 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 176) (u := 176) support176 ?_
  intro s lo hi
  omega

theorem covered176 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered176

end Erdos151.Cap21.Reach
