import Band175_0
import Band175_1
import Band175_2
import Band175_3
import Band175_4
import Band175_5
import Band175_6
import Band175_7
import Band175_8
import Band175_9
import Band175_10
import Band175_11
import Band175_12
import Band175_13
import Band175_14
import Band175_15
import Band175_16
import Band175_17
import Band175_18
import Band175_19
import Certified175

namespace Erdos151.Cap21.Priority
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 175 → Certified choose → ∀ k, 20+k ≤ s → Row s k := by
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 20) (u := 175) support20 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 21) (u := 175) support21 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 22) (u := 175) support22 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 23) (u := 175) support23 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 24) (u := 175) support24 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 25) (u := 175) support25 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 26) (u := 175) support26 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 27) (u := 175) support27 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 28) (u := 175) support28 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 29) (u := 175) support29 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 30) (u := 175) support30 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 31) (u := 175) support31 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 32) (u := 175) support32 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 33) (u := 175) support33 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 34) (u := 175) support34 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 35) (u := 175) support35 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 36) (u := 175) support36 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 37) (u := 175) support37 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 38) (u := 175) support38 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 39) (u := 175) support39 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 40) (u := 175) support40 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 41) (u := 175) support41 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 42) (u := 175) support42 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 43) (u := 175) support43 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 44) (u := 175) support44 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 45) (u := 175) support45 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 46) (u := 175) support46 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 47) (u := 175) support47 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 48) (u := 175) support48 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 49) (u := 175) support49 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 50) (u := 175) support50 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 51) (u := 175) support51 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 52) (u := 175) support52 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 53) (u := 175) support53 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 54) (u := 175) support54 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 55) (u := 175) support55 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 56) (u := 175) support56 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 57) (u := 175) support57 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 58) (u := 175) support58 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 59) (u := 175) support59 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 60) (u := 175) support60 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 61) (u := 175) support61 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 62) (u := 175) support62 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 63) (u := 175) support63 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 64) (u := 175) support64 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 65) (u := 175) support65 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 66) (u := 175) support66 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 67) (u := 175) support67 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 68) (u := 175) support68 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 69) (u := 175) support69 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 70) (u := 175) support70 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 71) (u := 175) support71 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 72) (u := 175) support72 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 73) (u := 175) support73 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 74) (u := 175) support74 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 75) (u := 175) support75 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 76) (u := 175) support76 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 77) (u := 175) support77 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 78) (u := 175) support78 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 79) (u := 175) support79 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 80) (u := 175) support80 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 81) (u := 175) support81 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 82) (u := 175) support82 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 83) (u := 175) support83 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 84) (u := 175) support84 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 85) (u := 175) support85 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 86) (u := 175) support86 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 87) (u := 175) support87 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 88) (u := 175) support88 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 89) (u := 175) support89 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 90) (u := 175) support90 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 91) (u := 175) support91 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 92) (u := 175) support92 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 93) (u := 175) support93 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 94) (u := 175) support94 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 95) (u := 175) support95 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 96) (u := 175) support96 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 97) (u := 175) support97 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 98) (u := 175) support98 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 99) (u := 175) support99 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 100) (u := 175) support100 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 101) (u := 175) support101 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 102) (u := 175) support102 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 103) (u := 175) support103 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 104) (u := 175) support104 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 105) (u := 175) support105 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 106) (u := 175) support106 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 107) (u := 175) support107 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 108) (u := 175) support108 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 109) (u := 175) support109 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 110) (u := 175) support110 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 111) (u := 175) support111 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 112) (u := 175) support112 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 113) (u := 175) support113 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 114) (u := 175) support114 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 115) (u := 175) support115 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 116) (u := 175) support116 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 117) (u := 175) support117 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 118) (u := 175) support118 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 119) (u := 175) support119 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 120) (u := 175) support120 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 121) (u := 175) support121 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 122) (u := 175) support122 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 123) (u := 175) support123 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 124) (u := 175) support124 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 125) (u := 175) support125 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 126) (u := 175) support126 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 127) (u := 175) support127 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 128) (u := 175) support128 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 129) (u := 175) support129 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 130) (u := 175) support130 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 131) (u := 175) support131 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 132) (u := 175) support132 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 133) (u := 175) support133 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 134) (u := 175) support134 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 135) (u := 175) support135 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 136) (u := 175) support136 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 137) (u := 175) support137 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 138) (u := 175) support138 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 139) (u := 175) support139 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 140) (u := 175) support140 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 141) (u := 175) support141 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 142) (u := 175) support142 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 143) (u := 175) support143 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 144) (u := 175) support144 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 145) (u := 175) support145 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 146) (u := 175) support146 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 147) (u := 175) support147 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 148) (u := 175) support148 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 149) (u := 175) support149 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 150) (u := 175) support150 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 151) (u := 175) support151 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 152) (u := 175) support152 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 153) (u := 175) support153 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 154) (u := 175) support154 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 155) (u := 175) support155 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 156) (u := 175) support156 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 157) (u := 175) support157 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 158) (u := 175) support158 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 159) (u := 175) support159 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 160) (u := 175) support160 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 161) (u := 175) support161 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 162) (u := 175) support162 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 163) (u := 175) support163 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 164) (u := 175) support164 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 165) (u := 175) support165 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 166) (u := 175) support166 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 167) (u := 175) support167 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 168) (u := 175) support168 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 169) (u := 175) support169 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 170) (u := 175) support170 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 171) (u := 175) support171 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 172) (u := 175) support172 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 173) (u := 175) support173 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 174) (u := 175) support174 ?_
  refine closedNext (P := (fun s => Certified choose → ∀ k, 20+k ≤ s → Row s k)) (l := 175) (u := 175) support175 ?_
  intro s lo hi
  omega

theorem covered175 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi certified k lo
#print axioms covered175

end Erdos151.Cap21.Priority
