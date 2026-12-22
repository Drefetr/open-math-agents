import order67_lean.master.PrivPairCheck
import order67_lean.master.PrivPairData

/-! Graph constraints justifying clauses 0 to 2047. -/
namespace Erdos151.Order67.Master.Priv.Pair.Data.Input0
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def why0 (i : Nat) : Reason :=
 (bif Nat.ble i 23 then (bif Nat.ble i 11 then (bif Nat.ble i 5 then (bif Nat.ble i 2 then (bif Nat.ble i 0 then .tri 0 1 2
 else (bif Nat.ble i 1 then .tri 0 1 2
 else .tri 0 1 3))
 else (bif Nat.ble i 3 then .tri 0 1 5
 else (bif Nat.ble i 4 then .tri 0 1 7
 else .tri 0 1 8)))
 else (bif Nat.ble i 8 then (bif Nat.ble i 6 then .tri 0 1 9
 else (bif Nat.ble i 7 then .tri 0 1 10
 else .tri 0 1 14))
 else (bif Nat.ble i 9 then .tri 0 1 18
 else (bif Nat.ble i 10 then .tri 0 1 19
 else .tri 0 1 20))))
 else (bif Nat.ble i 17 then (bif Nat.ble i 14 then (bif Nat.ble i 12 then .tri 0 1 21
 else (bif Nat.ble i 13 then .tri 0 1 22
 else .tri 0 1 25))
 else (bif Nat.ble i 15 then .tri 0 1 26
 else (bif Nat.ble i 16 then .tri 0 2 3
 else .tri 0 2 7)))
 else (bif Nat.ble i 20 then (bif Nat.ble i 18 then .tri 0 2 8
 else (bif Nat.ble i 19 then .tri 0 3 4
 else .tri 0 3 5))
 else (bif Nat.ble i 21 then .tri 0 3 7
 else (bif Nat.ble i 22 then .tri 0 3 9
 else .tri 0 3 10)))))
 else (bif Nat.ble i 35 then (bif Nat.ble i 29 then (bif Nat.ble i 26 then (bif Nat.ble i 24 then .tri 0 3 14
 else (bif Nat.ble i 25 then .tri 0 3 18
 else .tri 0 3 19))
 else (bif Nat.ble i 27 then .tri 0 3 20
 else (bif Nat.ble i 28 then .tri 0 3 21
 else .tri 0 3 22)))
 else (bif Nat.ble i 32 then (bif Nat.ble i 30 then .tri 0 3 23
 else (bif Nat.ble i 31 then .tri 0 3 24
 else .tri 0 3 25))
 else (bif Nat.ble i 33 then .tri 0 3 26
 else (bif Nat.ble i 34 then .tri 0 4 5
 else .tri 0 4 6))))
 else (bif Nat.ble i 41 then (bif Nat.ble i 38 then (bif Nat.ble i 36 then .tri 0 4 10
 else (bif Nat.ble i 37 then .tri 0 5 6
 else .tri 0 5 7))
 else (bif Nat.ble i 39 then .tri 0 5 8
 else (bif Nat.ble i 40 then .tri 0 5 9
 else .tri 0 5 10)))
 else (bif Nat.ble i 44 then (bif Nat.ble i 42 then .tri 0 5 14
 else (bif Nat.ble i 43 then .tri 0 5 18
 else .tri 0 5 20))
 else (bif Nat.ble i 45 then .tri 0 5 21
 else (bif Nat.ble i 46 then .tri 0 5 22
 else .tri 0 5 24))))))

private def why48 (i : Nat) : Reason :=
 (bif Nat.ble i 71 then (bif Nat.ble i 59 then (bif Nat.ble i 53 then (bif Nat.ble i 50 then (bif Nat.ble i 48 then .tri 0 5 25
 else (bif Nat.ble i 49 then .tri 0 5 26
 else .tri 0 6 7))
 else (bif Nat.ble i 51 then .tri 0 6 8
 else (bif Nat.ble i 52 then .tri 0 6 10
 else .tri 0 6 14)))
 else (bif Nat.ble i 56 then (bif Nat.ble i 54 then .tri 0 6 18
 else (bif Nat.ble i 55 then .tri 0 6 20
 else .tri 0 6 21))
 else (bif Nat.ble i 57 then .tri 0 6 22
 else (bif Nat.ble i 58 then .tri 0 6 24
 else .tri 0 6 25))))
 else (bif Nat.ble i 65 then (bif Nat.ble i 62 then (bif Nat.ble i 60 then .tri 0 6 26
 else (bif Nat.ble i 61 then .tri 0 7 8
 else .tri 0 7 9))
 else (bif Nat.ble i 63 then .tri 0 7 10
 else (bif Nat.ble i 64 then .tri 0 7 14
 else .tri 0 7 18)))
 else (bif Nat.ble i 68 then (bif Nat.ble i 66 then .tri 0 7 20
 else (bif Nat.ble i 67 then .tri 0 7 21
 else .tri 0 7 22))
 else (bif Nat.ble i 69 then .tri 0 7 23
 else (bif Nat.ble i 70 then .tri 0 7 24
 else .tri 0 7 25)))))
 else (bif Nat.ble i 83 then (bif Nat.ble i 77 then (bif Nat.ble i 74 then (bif Nat.ble i 72 then .tri 0 7 26
 else (bif Nat.ble i 73 then .tri 0 8 9
 else .tri 0 8 10))
 else (bif Nat.ble i 75 then .tri 0 8 14
 else (bif Nat.ble i 76 then .tri 0 8 18
 else .tri 0 8 20)))
 else (bif Nat.ble i 80 then (bif Nat.ble i 78 then .tri 0 8 21
 else (bif Nat.ble i 79 then .tri 0 8 22
 else .tri 0 8 24))
 else (bif Nat.ble i 81 then .tri 0 8 25
 else (bif Nat.ble i 82 then .tri 0 8 26
 else .tri 0 9 10))))
 else (bif Nat.ble i 89 then (bif Nat.ble i 86 then (bif Nat.ble i 84 then .tri 0 9 14
 else (bif Nat.ble i 85 then .tri 0 9 18
 else .tri 0 9 19))
 else (bif Nat.ble i 87 then .tri 0 9 20
 else (bif Nat.ble i 88 then .tri 0 9 21
 else .tri 0 9 22)))
 else (bif Nat.ble i 92 then (bif Nat.ble i 90 then .tri 0 9 24
 else (bif Nat.ble i 91 then .tri 0 9 25
 else .tri 0 9 26))
 else (bif Nat.ble i 93 then .tri 0 10 14
 else (bif Nat.ble i 94 then .tri 0 10 18
 else .tri 0 10 19))))))

private def why96 (i : Nat) : Reason :=
 (bif Nat.ble i 119 then (bif Nat.ble i 107 then (bif Nat.ble i 101 then (bif Nat.ble i 98 then (bif Nat.ble i 96 then .tri 0 10 20
 else (bif Nat.ble i 97 then .tri 0 10 21
 else .tri 0 10 22))
 else (bif Nat.ble i 99 then .tri 0 10 23
 else (bif Nat.ble i 100 then .tri 0 10 24
 else .tri 0 10 25)))
 else (bif Nat.ble i 104 then (bif Nat.ble i 102 then .tri 0 10 26
 else (bif Nat.ble i 103 then .tri 0 14 18
 else .tri 0 14 21))
 else (bif Nat.ble i 105 then .tri 0 14 22
 else (bif Nat.ble i 106 then .tri 0 14 25
 else .tri 0 14 26))))
 else (bif Nat.ble i 113 then (bif Nat.ble i 110 then (bif Nat.ble i 108 then .tri 0 18 20
 else (bif Nat.ble i 109 then .tri 0 18 21
 else .tri 0 18 22))
 else (bif Nat.ble i 111 then .tri 0 18 25
 else (bif Nat.ble i 112 then .tri 0 18 26
 else .tri 0 20 25)))
 else (bif Nat.ble i 116 then (bif Nat.ble i 114 then .tri 0 20 26
 else (bif Nat.ble i 115 then .tri 0 21 24
 else .tri 0 21 25))
 else (bif Nat.ble i 117 then .tri 0 21 26
 else (bif Nat.ble i 118 then .tri 0 22 24
 else .tri 0 22 25)))))
 else (bif Nat.ble i 131 then (bif Nat.ble i 125 then (bif Nat.ble i 122 then (bif Nat.ble i 120 then .tri 0 22 26
 else (bif Nat.ble i 121 then .tri 1 2 3
 else .tri 1 2 4))
 else (bif Nat.ble i 123 then .tri 1 2 5
 else (bif Nat.ble i 124 then .tri 1 2 6
 else .tri 1 2 7)))
 else (bif Nat.ble i 128 then (bif Nat.ble i 126 then .tri 1 2 8
 else (bif Nat.ble i 127 then .tri 1 2 9
 else .tri 1 2 10))
 else (bif Nat.ble i 129 then .tri 1 2 11
 else (bif Nat.ble i 130 then .tri 1 2 12
 else .tri 1 2 13))))
 else (bif Nat.ble i 137 then (bif Nat.ble i 134 then (bif Nat.ble i 132 then .tri 1 2 14
 else (bif Nat.ble i 133 then .tri 1 2 16
 else .tri 1 2 17))
 else (bif Nat.ble i 135 then .tri 1 2 18
 else (bif Nat.ble i 136 then .tri 1 2 19
 else .tri 1 2 20)))
 else (bif Nat.ble i 140 then (bif Nat.ble i 138 then .tri 1 2 21
 else (bif Nat.ble i 139 then .tri 1 2 22
 else .tri 1 2 26))
 else (bif Nat.ble i 141 then .tri 1 3 4
 else (bif Nat.ble i 142 then .tri 1 3 6
 else .tri 1 3 10))))))

private def why144 (i : Nat) : Reason :=
 (bif Nat.ble i 167 then (bif Nat.ble i 155 then (bif Nat.ble i 149 then (bif Nat.ble i 146 then (bif Nat.ble i 144 then .tri 1 3 13
 else (bif Nat.ble i 145 then .tri 1 4 5
 else .tri 1 4 6))
 else (bif Nat.ble i 147 then .tri 1 4 7
 else (bif Nat.ble i 148 then .tri 1 4 8
 else .tri 1 4 9)))
 else (bif Nat.ble i 152 then (bif Nat.ble i 150 then .tri 1 4 10
 else (bif Nat.ble i 151 then .tri 1 4 11
 else .tri 1 4 12))
 else (bif Nat.ble i 153 then .tri 1 4 13
 else (bif Nat.ble i 154 then .tri 1 4 14
 else .tri 1 4 15))))
 else (bif Nat.ble i 161 then (bif Nat.ble i 158 then (bif Nat.ble i 156 then .tri 1 4 16
 else (bif Nat.ble i 157 then .tri 1 4 17
 else .tri 1 4 18))
 else (bif Nat.ble i 159 then .tri 1 4 19
 else (bif Nat.ble i 160 then .tri 1 4 20
 else .tri 1 4 21)))
 else (bif Nat.ble i 164 then (bif Nat.ble i 162 then .tri 1 4 22
 else (bif Nat.ble i 163 then .tri 1 4 23
 else .tri 1 4 24))
 else (bif Nat.ble i 165 then .tri 1 4 25
 else (bif Nat.ble i 166 then .tri 1 4 26
 else .tri 1 5 6)))))
 else (bif Nat.ble i 179 then (bif Nat.ble i 173 then (bif Nat.ble i 170 then (bif Nat.ble i 168 then .tri 1 5 7
 else (bif Nat.ble i 169 then .tri 1 5 8
 else .tri 1 5 9))
 else (bif Nat.ble i 171 then .tri 1 5 10
 else (bif Nat.ble i 172 then .tri 1 5 11
 else .tri 1 5 12)))
 else (bif Nat.ble i 176 then (bif Nat.ble i 174 then .tri 1 5 13
 else (bif Nat.ble i 175 then .tri 1 5 14
 else .tri 1 5 15))
 else (bif Nat.ble i 177 then .tri 1 5 16
 else (bif Nat.ble i 178 then .tri 1 5 17
 else .tri 1 5 18))))
 else (bif Nat.ble i 185 then (bif Nat.ble i 182 then (bif Nat.ble i 180 then .tri 1 5 19
 else (bif Nat.ble i 181 then .tri 1 5 20
 else .tri 1 5 21))
 else (bif Nat.ble i 183 then .tri 1 5 22
 else (bif Nat.ble i 184 then .tri 1 5 24
 else .tri 1 5 26)))
 else (bif Nat.ble i 188 then (bif Nat.ble i 186 then .tri 1 6 7
 else (bif Nat.ble i 187 then .tri 1 6 8
 else .tri 1 6 9))
 else (bif Nat.ble i 189 then .tri 1 6 10
 else (bif Nat.ble i 190 then .tri 1 6 11
 else .tri 1 6 12))))))

private def why192 (i : Nat) : Reason :=
 (bif Nat.ble i 215 then (bif Nat.ble i 203 then (bif Nat.ble i 197 then (bif Nat.ble i 194 then (bif Nat.ble i 192 then .tri 1 6 13
 else (bif Nat.ble i 193 then .tri 1 6 14
 else .tri 1 6 15))
 else (bif Nat.ble i 195 then .tri 1 6 16
 else (bif Nat.ble i 196 then .tri 1 6 17
 else .tri 1 6 18)))
 else (bif Nat.ble i 200 then (bif Nat.ble i 198 then .tri 1 6 19
 else (bif Nat.ble i 199 then .tri 1 6 20
 else .tri 1 6 21))
 else (bif Nat.ble i 201 then .tri 1 6 22
 else (bif Nat.ble i 202 then .tri 1 6 23
 else .tri 1 6 24))))
 else (bif Nat.ble i 209 then (bif Nat.ble i 206 then (bif Nat.ble i 204 then .tri 1 6 25
 else (bif Nat.ble i 205 then .tri 1 6 26
 else .tri 1 7 8))
 else (bif Nat.ble i 207 then .tri 1 7 9
 else (bif Nat.ble i 208 then .tri 1 7 10
 else .tri 1 7 11)))
 else (bif Nat.ble i 212 then (bif Nat.ble i 210 then .tri 1 7 12
 else (bif Nat.ble i 211 then .tri 1 7 13
 else .tri 1 7 14))
 else (bif Nat.ble i 213 then .tri 1 7 15
 else (bif Nat.ble i 214 then .tri 1 7 16
 else .tri 1 7 17)))))
 else (bif Nat.ble i 227 then (bif Nat.ble i 221 then (bif Nat.ble i 218 then (bif Nat.ble i 216 then .tri 1 7 18
 else (bif Nat.ble i 217 then .tri 1 7 19
 else .tri 1 7 20))
 else (bif Nat.ble i 219 then .tri 1 7 21
 else (bif Nat.ble i 220 then .tri 1 7 22
 else .tri 1 7 24)))
 else (bif Nat.ble i 224 then (bif Nat.ble i 222 then .tri 1 7 26
 else (bif Nat.ble i 223 then .tri 1 8 9
 else .tri 1 8 10))
 else (bif Nat.ble i 225 then .tri 1 8 11
 else (bif Nat.ble i 226 then .tri 1 8 12
 else .tri 1 8 13))))
 else (bif Nat.ble i 233 then (bif Nat.ble i 230 then (bif Nat.ble i 228 then .tri 1 8 14
 else (bif Nat.ble i 229 then .tri 1 8 15
 else .tri 1 8 16))
 else (bif Nat.ble i 231 then .tri 1 8 17
 else (bif Nat.ble i 232 then .tri 1 8 18
 else .tri 1 8 19)))
 else (bif Nat.ble i 236 then (bif Nat.ble i 234 then .tri 1 8 20
 else (bif Nat.ble i 235 then .tri 1 8 21
 else .tri 1 8 22))
 else (bif Nat.ble i 237 then .tri 1 8 23
 else (bif Nat.ble i 238 then .tri 1 8 24
 else .tri 1 8 25))))))

private def why240 (i : Nat) : Reason :=
 (bif Nat.ble i 263 then (bif Nat.ble i 251 then (bif Nat.ble i 245 then (bif Nat.ble i 242 then (bif Nat.ble i 240 then .tri 1 8 26
 else (bif Nat.ble i 241 then .tri 1 9 10
 else .tri 1 9 11))
 else (bif Nat.ble i 243 then .tri 1 9 12
 else (bif Nat.ble i 244 then .tri 1 9 13
 else .tri 1 9 14)))
 else (bif Nat.ble i 248 then (bif Nat.ble i 246 then .tri 1 9 15
 else (bif Nat.ble i 247 then .tri 1 9 16
 else .tri 1 9 17))
 else (bif Nat.ble i 249 then .tri 1 9 18
 else (bif Nat.ble i 250 then .tri 1 9 19
 else .tri 1 9 20))))
 else (bif Nat.ble i 257 then (bif Nat.ble i 254 then (bif Nat.ble i 252 then .tri 1 9 21
 else (bif Nat.ble i 253 then .tri 1 9 22
 else .tri 1 9 23))
 else (bif Nat.ble i 255 then .tri 1 9 24
 else (bif Nat.ble i 256 then .tri 1 9 26
 else .tri 1 10 11)))
 else (bif Nat.ble i 260 then (bif Nat.ble i 258 then .tri 1 10 12
 else (bif Nat.ble i 259 then .tri 1 10 13
 else .tri 1 10 14))
 else (bif Nat.ble i 261 then .tri 1 10 15
 else (bif Nat.ble i 262 then .tri 1 10 16
 else .tri 1 10 17)))))
 else (bif Nat.ble i 275 then (bif Nat.ble i 269 then (bif Nat.ble i 266 then (bif Nat.ble i 264 then .tri 1 10 18
 else (bif Nat.ble i 265 then .tri 1 10 19
 else .tri 1 10 20))
 else (bif Nat.ble i 267 then .tri 1 10 21
 else (bif Nat.ble i 268 then .tri 1 10 22
 else .tri 1 10 23)))
 else (bif Nat.ble i 272 then (bif Nat.ble i 270 then .tri 1 10 24
 else (bif Nat.ble i 271 then .tri 1 10 25
 else .tri 1 10 26))
 else (bif Nat.ble i 273 then .tri 1 11 16
 else (bif Nat.ble i 274 then .tri 1 11 17
 else .tri 1 11 18))))
 else (bif Nat.ble i 281 then (bif Nat.ble i 278 then (bif Nat.ble i 276 then .tri 1 12 15
 else (bif Nat.ble i 277 then .tri 1 12 16
 else .tri 1 12 17))
 else (bif Nat.ble i 279 then .tri 1 12 18
 else (bif Nat.ble i 280 then .tri 1 12 20
 else .tri 1 12 22)))
 else (bif Nat.ble i 284 then (bif Nat.ble i 282 then .tri 1 12 24
 else (bif Nat.ble i 283 then .tri 1 13 15
 else .tri 1 13 16))
 else (bif Nat.ble i 285 then .tri 1 13 17
 else (bif Nat.ble i 286 then .tri 1 13 18
 else .tri 1 13 19))))))

private def why288 (i : Nat) : Reason :=
 (bif Nat.ble i 311 then (bif Nat.ble i 299 then (bif Nat.ble i 293 then (bif Nat.ble i 290 then (bif Nat.ble i 288 then .tri 1 13 20
 else (bif Nat.ble i 289 then .tri 1 13 21
 else .tri 1 13 22))
 else (bif Nat.ble i 291 then .tri 1 13 24
 else (bif Nat.ble i 292 then .tri 1 13 26
 else .tri 1 14 16)))
 else (bif Nat.ble i 296 then (bif Nat.ble i 294 then .tri 1 14 17
 else (bif Nat.ble i 295 then .tri 1 14 18
 else .tri 1 14 19))
 else (bif Nat.ble i 297 then .tri 1 14 20
 else (bif Nat.ble i 298 then .tri 1 14 21
 else .tri 1 14 22))))
 else (bif Nat.ble i 305 then (bif Nat.ble i 302 then (bif Nat.ble i 300 then .tri 1 14 24
 else (bif Nat.ble i 301 then .tri 1 14 26
 else .tri 1 16 20))
 else (bif Nat.ble i 303 then .tri 1 16 21
 else (bif Nat.ble i 304 then .tri 1 16 22
 else .tri 1 16 23)))
 else (bif Nat.ble i 308 then (bif Nat.ble i 306 then .tri 1 16 24
 else (bif Nat.ble i 307 then .tri 1 16 25
 else .tri 1 16 26))
 else (bif Nat.ble i 309 then .tri 1 17 19
 else (bif Nat.ble i 310 then .tri 1 17 20
 else .tri 1 17 21)))))
 else (bif Nat.ble i 323 then (bif Nat.ble i 317 then (bif Nat.ble i 314 then (bif Nat.ble i 312 then .tri 1 17 22
 else (bif Nat.ble i 313 then .tri 1 17 24
 else .tri 1 17 25))
 else (bif Nat.ble i 315 then .tri 1 17 26
 else (bif Nat.ble i 316 then .tri 1 18 19
 else .tri 1 18 20)))
 else (bif Nat.ble i 320 then (bif Nat.ble i 318 then .tri 1 18 21
 else (bif Nat.ble i 319 then .tri 1 18 22
 else .tri 1 18 23))
 else (bif Nat.ble i 321 then .tri 1 18 24
 else (bif Nat.ble i 322 then .tri 1 18 26
 else .tri 1 20 26))))
 else (bif Nat.ble i 329 then (bif Nat.ble i 326 then (bif Nat.ble i 324 then .tri 1 21 26
 else (bif Nat.ble i 325 then .tri 1 22 24
 else .tri 2 3 4))
 else (bif Nat.ble i 327 then .tri 2 3 5
 else (bif Nat.ble i 328 then .tri 2 3 6
 else .tri 2 3 7)))
 else (bif Nat.ble i 332 then (bif Nat.ble i 330 then .tri 2 3 8
 else (bif Nat.ble i 331 then .tri 2 3 9
 else .tri 2 3 10))
 else (bif Nat.ble i 333 then .tri 2 3 11
 else (bif Nat.ble i 334 then .tri 2 3 12
 else .tri 2 3 13))))))

private def why336 (i : Nat) : Reason :=
 (bif Nat.ble i 359 then (bif Nat.ble i 347 then (bif Nat.ble i 341 then (bif Nat.ble i 338 then (bif Nat.ble i 336 then .tri 2 3 14
 else (bif Nat.ble i 337 then .tri 2 3 15
 else .tri 2 3 16))
 else (bif Nat.ble i 339 then .tri 2 3 17
 else (bif Nat.ble i 340 then .tri 2 3 18
 else .tri 2 3 19)))
 else (bif Nat.ble i 344 then (bif Nat.ble i 342 then .tri 2 3 20
 else (bif Nat.ble i 343 then .tri 2 3 21
 else .tri 2 3 22))
 else (bif Nat.ble i 345 then .tri 2 3 24
 else (bif Nat.ble i 346 then .tri 2 3 25
 else .tri 2 3 26))))
 else (bif Nat.ble i 353 then (bif Nat.ble i 350 then (bif Nat.ble i 348 then .tri 2 4 5
 else (bif Nat.ble i 349 then .tri 2 4 6
 else .tri 2 4 7))
 else (bif Nat.ble i 351 then .tri 2 4 8
 else (bif Nat.ble i 352 then .tri 2 4 9
 else .tri 2 4 10)))
 else (bif Nat.ble i 356 then (bif Nat.ble i 354 then .tri 2 4 11
 else (bif Nat.ble i 355 then .tri 2 4 12
 else .tri 2 4 13))
 else (bif Nat.ble i 357 then .tri 2 4 14
 else (bif Nat.ble i 358 then .tri 2 4 15
 else .tri 2 4 16)))))
 else (bif Nat.ble i 371 then (bif Nat.ble i 365 then (bif Nat.ble i 362 then (bif Nat.ble i 360 then .tri 2 4 17
 else (bif Nat.ble i 361 then .tri 2 4 18
 else .tri 2 4 19))
 else (bif Nat.ble i 363 then .tri 2 4 20
 else (bif Nat.ble i 364 then .tri 2 4 21
 else .tri 2 4 22)))
 else (bif Nat.ble i 368 then (bif Nat.ble i 366 then .tri 2 4 23
 else (bif Nat.ble i 367 then .tri 2 4 24
 else .tri 2 4 25))
 else (bif Nat.ble i 369 then .tri 2 4 26
 else (bif Nat.ble i 370 then .tri 2 5 6
 else .tri 2 5 7))))
 else (bif Nat.ble i 377 then (bif Nat.ble i 374 then (bif Nat.ble i 372 then .tri 2 5 8
 else (bif Nat.ble i 373 then .tri 2 5 9
 else .tri 2 5 10))
 else (bif Nat.ble i 375 then .tri 2 5 11
 else (bif Nat.ble i 376 then .tri 2 5 12
 else .tri 2 5 13)))
 else (bif Nat.ble i 380 then (bif Nat.ble i 378 then .tri 2 5 14
 else (bif Nat.ble i 379 then .tri 2 5 15
 else .tri 2 5 16))
 else (bif Nat.ble i 381 then .tri 2 5 17
 else (bif Nat.ble i 382 then .tri 2 5 18
 else .tri 2 5 19))))))

private def why384 (i : Nat) : Reason :=
 (bif Nat.ble i 407 then (bif Nat.ble i 395 then (bif Nat.ble i 389 then (bif Nat.ble i 386 then (bif Nat.ble i 384 then .tri 2 5 20
 else (bif Nat.ble i 385 then .tri 2 5 21
 else .tri 2 5 22))
 else (bif Nat.ble i 387 then .tri 2 5 24
 else (bif Nat.ble i 388 then .tri 2 5 25
 else .tri 2 5 26)))
 else (bif Nat.ble i 392 then (bif Nat.ble i 390 then .tri 2 6 7
 else (bif Nat.ble i 391 then .tri 2 6 8
 else .tri 2 6 9))
 else (bif Nat.ble i 393 then .tri 2 6 10
 else (bif Nat.ble i 394 then .tri 2 6 11
 else .tri 2 6 12))))
 else (bif Nat.ble i 401 then (bif Nat.ble i 398 then (bif Nat.ble i 396 then .tri 2 6 13
 else (bif Nat.ble i 397 then .tri 2 6 14
 else .tri 2 6 15))
 else (bif Nat.ble i 399 then .tri 2 6 16
 else (bif Nat.ble i 400 then .tri 2 6 17
 else .tri 2 6 18)))
 else (bif Nat.ble i 404 then (bif Nat.ble i 402 then .tri 2 6 19
 else (bif Nat.ble i 403 then .tri 2 6 20
 else .tri 2 6 21))
 else (bif Nat.ble i 405 then .tri 2 6 22
 else (bif Nat.ble i 406 then .tri 2 6 23
 else .tri 2 6 24)))))
 else (bif Nat.ble i 419 then (bif Nat.ble i 413 then (bif Nat.ble i 410 then (bif Nat.ble i 408 then .tri 2 6 25
 else (bif Nat.ble i 409 then .tri 2 6 26
 else .tri 2 7 8))
 else (bif Nat.ble i 411 then .tri 2 7 9
 else (bif Nat.ble i 412 then .tri 2 7 10
 else .tri 2 7 11)))
 else (bif Nat.ble i 416 then (bif Nat.ble i 414 then .tri 2 7 12
 else (bif Nat.ble i 415 then .tri 2 7 13
 else .tri 2 7 14))
 else (bif Nat.ble i 417 then .tri 2 7 15
 else (bif Nat.ble i 418 then .tri 2 7 16
 else .tri 2 7 17))))
 else (bif Nat.ble i 425 then (bif Nat.ble i 422 then (bif Nat.ble i 420 then .tri 2 7 18
 else (bif Nat.ble i 421 then .tri 2 7 19
 else .tri 2 7 20))
 else (bif Nat.ble i 423 then .tri 2 7 21
 else (bif Nat.ble i 424 then .tri 2 7 22
 else .tri 2 7 23)))
 else (bif Nat.ble i 428 then (bif Nat.ble i 426 then .tri 2 7 24
 else (bif Nat.ble i 427 then .tri 2 7 25
 else .tri 2 7 26))
 else (bif Nat.ble i 429 then .tri 2 8 9
 else (bif Nat.ble i 430 then .tri 2 8 10
 else .tri 2 8 11))))))

private def why432 (i : Nat) : Reason :=
 (bif Nat.ble i 455 then (bif Nat.ble i 443 then (bif Nat.ble i 437 then (bif Nat.ble i 434 then (bif Nat.ble i 432 then .tri 2 8 12
 else (bif Nat.ble i 433 then .tri 2 8 13
 else .tri 2 8 14))
 else (bif Nat.ble i 435 then .tri 2 8 15
 else (bif Nat.ble i 436 then .tri 2 8 16
 else .tri 2 8 17)))
 else (bif Nat.ble i 440 then (bif Nat.ble i 438 then .tri 2 8 18
 else (bif Nat.ble i 439 then .tri 2 8 19
 else .tri 2 8 20))
 else (bif Nat.ble i 441 then .tri 2 8 21
 else (bif Nat.ble i 442 then .tri 2 8 22
 else .tri 2 8 24))))
 else (bif Nat.ble i 449 then (bif Nat.ble i 446 then (bif Nat.ble i 444 then .tri 2 9 10
 else (bif Nat.ble i 445 then .tri 2 9 11
 else .tri 2 9 12))
 else (bif Nat.ble i 447 then .tri 2 9 13
 else (bif Nat.ble i 448 then .tri 2 9 14
 else .tri 2 9 15)))
 else (bif Nat.ble i 452 then (bif Nat.ble i 450 then .tri 2 9 16
 else (bif Nat.ble i 451 then .tri 2 9 17
 else .tri 2 9 18))
 else (bif Nat.ble i 453 then .tri 2 9 19
 else (bif Nat.ble i 454 then .tri 2 9 20
 else .tri 2 9 21)))))
 else (bif Nat.ble i 467 then (bif Nat.ble i 461 then (bif Nat.ble i 458 then (bif Nat.ble i 456 then .tri 2 9 22
 else (bif Nat.ble i 457 then .tri 2 9 23
 else .tri 2 9 24))
 else (bif Nat.ble i 459 then .tri 2 9 25
 else (bif Nat.ble i 460 then .tri 2 9 26
 else .tri 2 10 11)))
 else (bif Nat.ble i 464 then (bif Nat.ble i 462 then .tri 2 10 12
 else (bif Nat.ble i 463 then .tri 2 10 13
 else .tri 2 10 14))
 else (bif Nat.ble i 465 then .tri 2 10 15
 else (bif Nat.ble i 466 then .tri 2 10 16
 else .tri 2 10 17))))
 else (bif Nat.ble i 473 then (bif Nat.ble i 470 then (bif Nat.ble i 468 then .tri 2 10 18
 else (bif Nat.ble i 469 then .tri 2 10 19
 else .tri 2 10 20))
 else (bif Nat.ble i 471 then .tri 2 10 21
 else (bif Nat.ble i 472 then .tri 2 10 22
 else .tri 2 10 23)))
 else (bif Nat.ble i 476 then (bif Nat.ble i 474 then .tri 2 10 24
 else (bif Nat.ble i 475 then .tri 2 10 25
 else .tri 2 10 26))
 else (bif Nat.ble i 477 then .tri 2 11 15
 else (bif Nat.ble i 478 then .tri 2 11 16
 else .tri 2 11 17))))))

private def why480 (i : Nat) : Reason :=
 (bif Nat.ble i 503 then (bif Nat.ble i 491 then (bif Nat.ble i 485 then (bif Nat.ble i 482 then (bif Nat.ble i 480 then .tri 2 11 18
 else (bif Nat.ble i 481 then .tri 2 11 19
 else .tri 2 11 20))
 else (bif Nat.ble i 483 then .tri 2 11 21
 else (bif Nat.ble i 484 then .tri 2 11 22
 else .tri 2 12 15)))
 else (bif Nat.ble i 488 then (bif Nat.ble i 486 then .tri 2 12 16
 else (bif Nat.ble i 487 then .tri 2 12 17
 else .tri 2 12 18))
 else (bif Nat.ble i 489 then .tri 2 12 19
 else (bif Nat.ble i 490 then .tri 2 12 20
 else .tri 2 12 21))))
 else (bif Nat.ble i 497 then (bif Nat.ble i 494 then (bif Nat.ble i 492 then .tri 2 12 22
 else (bif Nat.ble i 493 then .tri 2 12 24
 else .tri 2 12 25))
 else (bif Nat.ble i 495 then .tri 2 12 26
 else (bif Nat.ble i 496 then .tri 2 13 15
 else .tri 2 13 16)))
 else (bif Nat.ble i 500 then (bif Nat.ble i 498 then .tri 2 13 17
 else (bif Nat.ble i 499 then .tri 2 13 18
 else .tri 2 13 19))
 else (bif Nat.ble i 501 then .tri 2 13 20
 else (bif Nat.ble i 502 then .tri 2 13 21
 else .tri 2 13 22)))))
 else (bif Nat.ble i 515 then (bif Nat.ble i 509 then (bif Nat.ble i 506 then (bif Nat.ble i 504 then .tri 2 13 25
 else (bif Nat.ble i 505 then .tri 2 14 15
 else .tri 2 14 16))
 else (bif Nat.ble i 507 then .tri 2 14 17
 else (bif Nat.ble i 508 then .tri 2 14 18
 else .tri 2 14 19)))
 else (bif Nat.ble i 512 then (bif Nat.ble i 510 then .tri 2 14 20
 else (bif Nat.ble i 511 then .tri 2 14 21
 else .tri 2 14 22))
 else (bif Nat.ble i 513 then .tri 2 15 19
 else (bif Nat.ble i 514 then .tri 2 15 20
 else .tri 2 15 21))))
 else (bif Nat.ble i 521 then (bif Nat.ble i 518 then (bif Nat.ble i 516 then .tri 2 15 22
 else (bif Nat.ble i 517 then .tri 2 16 19
 else .tri 2 16 20))
 else (bif Nat.ble i 519 then .tri 2 16 21
 else (bif Nat.ble i 520 then .tri 2 16 22
 else .tri 2 16 24)))
 else (bif Nat.ble i 524 then (bif Nat.ble i 522 then .tri 2 16 25
 else (bif Nat.ble i 523 then .tri 2 16 26
 else .tri 2 17 19))
 else (bif Nat.ble i 525 then .tri 2 17 20
 else (bif Nat.ble i 526 then .tri 2 17 21
 else .tri 2 17 22))))))

private def why528 (i : Nat) : Reason :=
 (bif Nat.ble i 551 then (bif Nat.ble i 539 then (bif Nat.ble i 533 then (bif Nat.ble i 530 then (bif Nat.ble i 528 then .tri 2 17 24
 else (bif Nat.ble i 529 then .tri 2 17 25
 else .tri 2 17 26))
 else (bif Nat.ble i 531 then .tri 2 18 19
 else (bif Nat.ble i 532 then .tri 2 18 20
 else .tri 2 18 21)))
 else (bif Nat.ble i 536 then (bif Nat.ble i 534 then .tri 2 18 22
 else (bif Nat.ble i 535 then .tri 2 18 24
 else .tri 2 18 26))
 else (bif Nat.ble i 537 then .tri 2 19 24
 else (bif Nat.ble i 538 then .tri 2 20 24
 else .tri 2 20 25))))
 else (bif Nat.ble i 545 then (bif Nat.ble i 542 then (bif Nat.ble i 540 then .tri 2 20 26
 else (bif Nat.ble i 541 then .tri 2 21 24
 else .tri 2 21 25))
 else (bif Nat.ble i 543 then .tri 2 21 26
 else (bif Nat.ble i 544 then .tri 2 22 24
 else .tri 3 4 5)))
 else (bif Nat.ble i 548 then (bif Nat.ble i 546 then .tri 3 4 6
 else (bif Nat.ble i 547 then .tri 3 4 7
 else .tri 3 4 8))
 else (bif Nat.ble i 549 then .tri 3 4 9
 else (bif Nat.ble i 550 then .tri 3 4 10
 else .tri 3 4 11)))))
 else (bif Nat.ble i 563 then (bif Nat.ble i 557 then (bif Nat.ble i 554 then (bif Nat.ble i 552 then .tri 3 4 12
 else (bif Nat.ble i 553 then .tri 3 4 13
 else .tri 3 4 14))
 else (bif Nat.ble i 555 then .tri 3 4 15
 else (bif Nat.ble i 556 then .tri 3 4 16
 else .tri 3 4 17)))
 else (bif Nat.ble i 560 then (bif Nat.ble i 558 then .tri 3 4 18
 else (bif Nat.ble i 559 then .tri 3 4 19
 else .tri 3 4 20))
 else (bif Nat.ble i 561 then .tri 3 4 21
 else (bif Nat.ble i 562 then .tri 3 4 22
 else .tri 3 4 23))))
 else (bif Nat.ble i 569 then (bif Nat.ble i 566 then (bif Nat.ble i 564 then .tri 3 4 24
 else (bif Nat.ble i 565 then .tri 3 4 25
 else .tri 3 4 26))
 else (bif Nat.ble i 567 then .tri 3 5 6
 else (bif Nat.ble i 568 then .tri 3 5 7
 else .tri 3 5 8)))
 else (bif Nat.ble i 572 then (bif Nat.ble i 570 then .tri 3 5 9
 else (bif Nat.ble i 571 then .tri 3 5 10
 else .tri 3 5 11))
 else (bif Nat.ble i 573 then .tri 3 5 12
 else (bif Nat.ble i 574 then .tri 3 5 13
 else .tri 3 5 14))))))

private def why576 (i : Nat) : Reason :=
 (bif Nat.ble i 599 then (bif Nat.ble i 587 then (bif Nat.ble i 581 then (bif Nat.ble i 578 then (bif Nat.ble i 576 then .tri 3 5 15
 else (bif Nat.ble i 577 then .tri 3 5 16
 else .tri 3 5 17))
 else (bif Nat.ble i 579 then .tri 3 5 18
 else (bif Nat.ble i 580 then .tri 3 5 19
 else .tri 3 5 20)))
 else (bif Nat.ble i 584 then (bif Nat.ble i 582 then .tri 3 5 21
 else (bif Nat.ble i 583 then .tri 3 5 22
 else .tri 3 5 23))
 else (bif Nat.ble i 585 then .tri 3 5 24
 else (bif Nat.ble i 586 then .tri 3 5 25
 else .tri 3 5 26))))
 else (bif Nat.ble i 593 then (bif Nat.ble i 590 then (bif Nat.ble i 588 then .tri 3 6 7
 else (bif Nat.ble i 589 then .tri 3 6 8
 else .tri 3 6 9))
 else (bif Nat.ble i 591 then .tri 3 6 10
 else (bif Nat.ble i 592 then .tri 3 6 11
 else .tri 3 6 12)))
 else (bif Nat.ble i 596 then (bif Nat.ble i 594 then .tri 3 6 13
 else (bif Nat.ble i 595 then .tri 3 6 14
 else .tri 3 6 15))
 else (bif Nat.ble i 597 then .tri 3 6 16
 else (bif Nat.ble i 598 then .tri 3 6 17
 else .tri 3 6 18)))))
 else (bif Nat.ble i 611 then (bif Nat.ble i 605 then (bif Nat.ble i 602 then (bif Nat.ble i 600 then .tri 3 6 19
 else (bif Nat.ble i 601 then .tri 3 6 20
 else .tri 3 6 21))
 else (bif Nat.ble i 603 then .tri 3 6 22
 else (bif Nat.ble i 604 then .tri 3 6 23
 else .tri 3 6 24)))
 else (bif Nat.ble i 608 then (bif Nat.ble i 606 then .tri 3 6 25
 else (bif Nat.ble i 607 then .tri 3 6 26
 else .tri 3 7 8))
 else (bif Nat.ble i 609 then .tri 3 7 9
 else (bif Nat.ble i 610 then .tri 3 7 10
 else .tri 3 7 11))))
 else (bif Nat.ble i 617 then (bif Nat.ble i 614 then (bif Nat.ble i 612 then .tri 3 7 12
 else (bif Nat.ble i 613 then .tri 3 7 13
 else .tri 3 7 14))
 else (bif Nat.ble i 615 then .tri 3 7 15
 else (bif Nat.ble i 616 then .tri 3 7 16
 else .tri 3 7 17)))
 else (bif Nat.ble i 620 then (bif Nat.ble i 618 then .tri 3 7 18
 else (bif Nat.ble i 619 then .tri 3 7 19
 else .tri 3 7 20))
 else (bif Nat.ble i 621 then .tri 3 7 21
 else (bif Nat.ble i 622 then .tri 3 7 22
 else .tri 3 8 9))))))

private def why624 (i : Nat) : Reason :=
 (bif Nat.ble i 647 then (bif Nat.ble i 635 then (bif Nat.ble i 629 then (bif Nat.ble i 626 then (bif Nat.ble i 624 then .tri 3 8 10
 else (bif Nat.ble i 625 then .tri 3 8 11
 else .tri 3 8 12))
 else (bif Nat.ble i 627 then .tri 3 8 13
 else (bif Nat.ble i 628 then .tri 3 8 14
 else .tri 3 8 15)))
 else (bif Nat.ble i 632 then (bif Nat.ble i 630 then .tri 3 8 16
 else (bif Nat.ble i 631 then .tri 3 8 17
 else .tri 3 8 18))
 else (bif Nat.ble i 633 then .tri 3 8 19
 else (bif Nat.ble i 634 then .tri 3 8 20
 else .tri 3 8 21))))
 else (bif Nat.ble i 641 then (bif Nat.ble i 638 then (bif Nat.ble i 636 then .tri 3 8 22
 else (bif Nat.ble i 637 then .tri 3 8 23
 else .tri 3 8 24))
 else (bif Nat.ble i 639 then .tri 3 8 25
 else (bif Nat.ble i 640 then .tri 3 8 26
 else .tri 3 9 10)))
 else (bif Nat.ble i 644 then (bif Nat.ble i 642 then .tri 3 9 11
 else (bif Nat.ble i 643 then .tri 3 9 12
 else .tri 3 9 13))
 else (bif Nat.ble i 645 then .tri 3 9 14
 else (bif Nat.ble i 646 then .tri 3 9 15
 else .tri 3 9 16)))))
 else (bif Nat.ble i 659 then (bif Nat.ble i 653 then (bif Nat.ble i 650 then (bif Nat.ble i 648 then .tri 3 9 17
 else (bif Nat.ble i 649 then .tri 3 9 18
 else .tri 3 9 19))
 else (bif Nat.ble i 651 then .tri 3 9 20
 else (bif Nat.ble i 652 then .tri 3 9 21
 else .tri 3 9 22)))
 else (bif Nat.ble i 656 then (bif Nat.ble i 654 then .tri 3 9 23
 else (bif Nat.ble i 655 then .tri 3 9 24
 else .tri 3 9 25))
 else (bif Nat.ble i 657 then .tri 3 9 26
 else (bif Nat.ble i 658 then .tri 3 10 11
 else .tri 3 10 12))))
 else (bif Nat.ble i 665 then (bif Nat.ble i 662 then (bif Nat.ble i 660 then .tri 3 10 13
 else (bif Nat.ble i 661 then .tri 3 10 14
 else .tri 3 10 15))
 else (bif Nat.ble i 663 then .tri 3 10 16
 else (bif Nat.ble i 664 then .tri 3 10 17
 else .tri 3 10 18)))
 else (bif Nat.ble i 668 then (bif Nat.ble i 666 then .tri 3 10 19
 else (bif Nat.ble i 667 then .tri 3 10 20
 else .tri 3 10 21))
 else (bif Nat.ble i 669 then .tri 3 10 22
 else (bif Nat.ble i 670 then .tri 3 10 23
 else .tri 3 10 24))))))

private def why672 (i : Nat) : Reason :=
 (bif Nat.ble i 695 then (bif Nat.ble i 683 then (bif Nat.ble i 677 then (bif Nat.ble i 674 then (bif Nat.ble i 672 then .tri 3 10 26
 else (bif Nat.ble i 673 then .tri 3 11 15
 else .tri 3 11 16))
 else (bif Nat.ble i 675 then .tri 3 11 17
 else (bif Nat.ble i 676 then .tri 3 11 18
 else .tri 3 11 19)))
 else (bif Nat.ble i 680 then (bif Nat.ble i 678 then .tri 3 11 20
 else (bif Nat.ble i 679 then .tri 3 11 21
 else .tri 3 11 22))
 else (bif Nat.ble i 681 then .tri 3 11 25
 else (bif Nat.ble i 682 then .tri 3 12 15
 else .tri 3 12 16))))
 else (bif Nat.ble i 689 then (bif Nat.ble i 686 then (bif Nat.ble i 684 then .tri 3 12 17
 else (bif Nat.ble i 685 then .tri 3 12 18
 else .tri 3 12 19))
 else (bif Nat.ble i 687 then .tri 3 12 20
 else (bif Nat.ble i 688 then .tri 3 12 21
 else .tri 3 12 22)))
 else (bif Nat.ble i 692 then (bif Nat.ble i 690 then .tri 3 12 25
 else (bif Nat.ble i 691 then .tri 3 13 15
 else .tri 3 13 16))
 else (bif Nat.ble i 693 then .tri 3 13 17
 else (bif Nat.ble i 694 then .tri 3 13 18
 else .tri 3 13 19)))))
 else (bif Nat.ble i 707 then (bif Nat.ble i 701 then (bif Nat.ble i 698 then (bif Nat.ble i 696 then .tri 3 13 20
 else (bif Nat.ble i 697 then .tri 3 13 21
 else .tri 3 13 22))
 else (bif Nat.ble i 699 then .tri 3 13 25
 else (bif Nat.ble i 700 then .tri 3 14 15
 else .tri 3 14 16)))
 else (bif Nat.ble i 704 then (bif Nat.ble i 702 then .tri 3 14 17
 else (bif Nat.ble i 703 then .tri 3 14 18
 else .tri 3 14 19))
 else (bif Nat.ble i 705 then .tri 3 14 20
 else (bif Nat.ble i 706 then .tri 3 14 21
 else .tri 3 15 19))))
 else (bif Nat.ble i 713 then (bif Nat.ble i 710 then (bif Nat.ble i 708 then .tri 3 15 20
 else (bif Nat.ble i 709 then .tri 3 15 21
 else .tri 3 15 22))
 else (bif Nat.ble i 711 then .tri 3 16 19
 else (bif Nat.ble i 712 then .tri 3 16 20
 else .tri 3 16 21)))
 else (bif Nat.ble i 716 then (bif Nat.ble i 714 then .tri 3 16 22
 else (bif Nat.ble i 715 then .tri 3 17 19
 else .tri 3 17 20))
 else (bif Nat.ble i 717 then .tri 3 17 21
 else (bif Nat.ble i 718 then .tri 3 17 22
 else .tri 3 18 19))))))

private def why720 (i : Nat) : Reason :=
 (bif Nat.ble i 743 then (bif Nat.ble i 731 then (bif Nat.ble i 725 then (bif Nat.ble i 722 then (bif Nat.ble i 720 then .tri 3 18 20
 else (bif Nat.ble i 721 then .tri 3 18 21
 else .tri 3 18 22))
 else (bif Nat.ble i 723 then .tri 3 20 23
 else (bif Nat.ble i 724 then .tri 3 20 24
 else .tri 3 20 25)))
 else (bif Nat.ble i 728 then (bif Nat.ble i 726 then .tri 3 20 26
 else (bif Nat.ble i 727 then .tri 3 21 24
 else .tri 3 21 25))
 else (bif Nat.ble i 729 then .tri 3 21 26
 else (bif Nat.ble i 730 then .tri 3 22 24
 else .tri 4 5 6))))
 else (bif Nat.ble i 737 then (bif Nat.ble i 734 then (bif Nat.ble i 732 then .tri 4 5 7
 else (bif Nat.ble i 733 then .tri 4 5 8
 else .tri 4 5 9))
 else (bif Nat.ble i 735 then .tri 4 5 10
 else (bif Nat.ble i 736 then .tri 4 5 11
 else .tri 4 5 12)))
 else (bif Nat.ble i 740 then (bif Nat.ble i 738 then .tri 4 5 13
 else (bif Nat.ble i 739 then .tri 4 5 14
 else .tri 4 5 15))
 else (bif Nat.ble i 741 then .tri 4 5 16
 else (bif Nat.ble i 742 then .tri 4 5 17
 else .tri 4 5 18)))))
 else (bif Nat.ble i 755 then (bif Nat.ble i 749 then (bif Nat.ble i 746 then (bif Nat.ble i 744 then .tri 4 5 19
 else (bif Nat.ble i 745 then .tri 4 5 20
 else .tri 4 5 21))
 else (bif Nat.ble i 747 then .tri 4 5 22
 else (bif Nat.ble i 748 then .tri 4 5 23
 else .tri 4 5 24)))
 else (bif Nat.ble i 752 then (bif Nat.ble i 750 then .tri 4 5 25
 else (bif Nat.ble i 751 then .tri 4 5 26
 else .tri 4 6 7))
 else (bif Nat.ble i 753 then .tri 4 6 8
 else (bif Nat.ble i 754 then .tri 4 6 9
 else .tri 4 6 10))))
 else (bif Nat.ble i 761 then (bif Nat.ble i 758 then (bif Nat.ble i 756 then .tri 4 6 11
 else (bif Nat.ble i 757 then .tri 4 6 12
 else .tri 4 6 13))
 else (bif Nat.ble i 759 then .tri 4 6 14
 else (bif Nat.ble i 760 then .tri 4 6 15
 else .tri 4 6 16)))
 else (bif Nat.ble i 764 then (bif Nat.ble i 762 then .tri 4 6 17
 else (bif Nat.ble i 763 then .tri 4 6 18
 else .tri 4 6 19))
 else (bif Nat.ble i 765 then .tri 4 6 20
 else (bif Nat.ble i 766 then .tri 4 6 21
 else .tri 4 6 22))))))

private def why768 (i : Nat) : Reason :=
 (bif Nat.ble i 791 then (bif Nat.ble i 779 then (bif Nat.ble i 773 then (bif Nat.ble i 770 then (bif Nat.ble i 768 then .tri 4 6 23
 else (bif Nat.ble i 769 then .tri 4 6 24
 else .tri 4 6 25))
 else (bif Nat.ble i 771 then .tri 4 6 26
 else (bif Nat.ble i 772 then .tri 4 7 8
 else .tri 4 7 9)))
 else (bif Nat.ble i 776 then (bif Nat.ble i 774 then .tri 4 7 10
 else (bif Nat.ble i 775 then .tri 4 7 11
 else .tri 4 7 12))
 else (bif Nat.ble i 777 then .tri 4 7 13
 else (bif Nat.ble i 778 then .tri 4 7 14
 else .tri 4 7 15))))
 else (bif Nat.ble i 785 then (bif Nat.ble i 782 then (bif Nat.ble i 780 then .tri 4 7 16
 else (bif Nat.ble i 781 then .tri 4 7 17
 else .tri 4 7 18))
 else (bif Nat.ble i 783 then .tri 4 7 19
 else (bif Nat.ble i 784 then .tri 4 7 20
 else .tri 4 7 21)))
 else (bif Nat.ble i 788 then (bif Nat.ble i 786 then .tri 4 7 22
 else (bif Nat.ble i 787 then .tri 4 7 23
 else .tri 4 7 24))
 else (bif Nat.ble i 789 then .tri 4 7 25
 else (bif Nat.ble i 790 then .tri 4 7 26
 else .tri 4 8 9)))))
 else (bif Nat.ble i 803 then (bif Nat.ble i 797 then (bif Nat.ble i 794 then (bif Nat.ble i 792 then .tri 4 8 10
 else (bif Nat.ble i 793 then .tri 4 8 11
 else .tri 4 8 12))
 else (bif Nat.ble i 795 then .tri 4 8 13
 else (bif Nat.ble i 796 then .tri 4 8 14
 else .tri 4 8 15)))
 else (bif Nat.ble i 800 then (bif Nat.ble i 798 then .tri 4 8 16
 else (bif Nat.ble i 799 then .tri 4 8 17
 else .tri 4 8 18))
 else (bif Nat.ble i 801 then .tri 4 8 19
 else (bif Nat.ble i 802 then .tri 4 8 20
 else .tri 4 8 21))))
 else (bif Nat.ble i 809 then (bif Nat.ble i 806 then (bif Nat.ble i 804 then .tri 4 8 22
 else (bif Nat.ble i 805 then .tri 4 8 24
 else .tri 4 9 10))
 else (bif Nat.ble i 807 then .tri 4 9 11
 else (bif Nat.ble i 808 then .tri 4 9 12
 else .tri 4 9 13)))
 else (bif Nat.ble i 812 then (bif Nat.ble i 810 then .tri 4 9 14
 else (bif Nat.ble i 811 then .tri 4 9 15
 else .tri 4 9 16))
 else (bif Nat.ble i 813 then .tri 4 9 17
 else (bif Nat.ble i 814 then .tri 4 9 18
 else .tri 4 9 19))))))

private def why816 (i : Nat) : Reason :=
 (bif Nat.ble i 839 then (bif Nat.ble i 827 then (bif Nat.ble i 821 then (bif Nat.ble i 818 then (bif Nat.ble i 816 then .tri 4 9 20
 else (bif Nat.ble i 817 then .tri 4 9 21
 else .tri 4 9 22))
 else (bif Nat.ble i 819 then .tri 4 10 11
 else (bif Nat.ble i 820 then .tri 4 10 12
 else .tri 4 10 13)))
 else (bif Nat.ble i 824 then (bif Nat.ble i 822 then .tri 4 10 14
 else (bif Nat.ble i 823 then .tri 4 10 15
 else .tri 4 10 16))
 else (bif Nat.ble i 825 then .tri 4 10 17
 else (bif Nat.ble i 826 then .tri 4 10 18
 else .tri 4 10 19))))
 else (bif Nat.ble i 833 then (bif Nat.ble i 830 then (bif Nat.ble i 828 then .tri 4 10 20
 else (bif Nat.ble i 829 then .tri 4 10 21
 else .tri 4 10 22))
 else (bif Nat.ble i 831 then .tri 4 10 23
 else (bif Nat.ble i 832 then .tri 4 10 25
 else .tri 4 10 26)))
 else (bif Nat.ble i 836 then (bif Nat.ble i 834 then .tri 4 11 15
 else (bif Nat.ble i 835 then .tri 4 11 16
 else .tri 4 11 17))
 else (bif Nat.ble i 837 then .tri 4 11 18
 else (bif Nat.ble i 838 then .tri 4 11 19
 else .tri 4 11 20)))))
 else (bif Nat.ble i 851 then (bif Nat.ble i 845 then (bif Nat.ble i 842 then (bif Nat.ble i 840 then .tri 4 11 21
 else (bif Nat.ble i 841 then .tri 4 11 22
 else .tri 4 11 24))
 else (bif Nat.ble i 843 then .tri 4 11 26
 else (bif Nat.ble i 844 then .tri 4 12 15
 else .tri 4 12 16)))
 else (bif Nat.ble i 848 then (bif Nat.ble i 846 then .tri 4 12 17
 else (bif Nat.ble i 847 then .tri 4 12 18
 else .tri 4 12 19))
 else (bif Nat.ble i 849 then .tri 4 12 20
 else (bif Nat.ble i 850 then .tri 4 12 21
 else .tri 4 12 22))))
 else (bif Nat.ble i 857 then (bif Nat.ble i 854 then (bif Nat.ble i 852 then .tri 4 12 25
 else (bif Nat.ble i 853 then .tri 4 13 15
 else .tri 4 13 16))
 else (bif Nat.ble i 855 then .tri 4 13 17
 else (bif Nat.ble i 856 then .tri 4 13 18
 else .tri 4 13 19)))
 else (bif Nat.ble i 860 then (bif Nat.ble i 858 then .tri 4 13 20
 else (bif Nat.ble i 859 then .tri 4 13 22
 else .tri 4 13 25))
 else (bif Nat.ble i 861 then .tri 4 14 15
 else (bif Nat.ble i 862 then .tri 4 14 16
 else .tri 4 14 17))))))

private def why864 (i : Nat) : Reason :=
 (bif Nat.ble i 887 then (bif Nat.ble i 875 then (bif Nat.ble i 869 then (bif Nat.ble i 866 then (bif Nat.ble i 864 then .tri 4 14 18
 else (bif Nat.ble i 865 then .tri 4 14 19
 else .tri 4 14 20))
 else (bif Nat.ble i 867 then .tri 4 14 21
 else (bif Nat.ble i 868 then .tri 4 15 19
 else .tri 4 15 20)))
 else (bif Nat.ble i 872 then (bif Nat.ble i 870 then .tri 4 15 21
 else (bif Nat.ble i 871 then .tri 4 15 22
 else .tri 4 16 19))
 else (bif Nat.ble i 873 then .tri 4 16 21
 else (bif Nat.ble i 874 then .tri 4 17 20
 else .tri 4 17 21))))
 else (bif Nat.ble i 881 then (bif Nat.ble i 878 then (bif Nat.ble i 876 then .tri 4 17 25
 else (bif Nat.ble i 877 then .tri 4 18 19
 else .tri 4 18 20))
 else (bif Nat.ble i 879 then .tri 4 18 21
 else (bif Nat.ble i 880 then .tri 4 18 24
 else .tri 4 19 25)))
 else (bif Nat.ble i 884 then (bif Nat.ble i 882 then .tri 4 19 26
 else (bif Nat.ble i 883 then .tri 4 20 25
 else .tri 4 20 26))
 else (bif Nat.ble i 885 then .tri 4 22 24
 else (bif Nat.ble i 886 then .tri 5 6 7
 else .tri 5 6 8)))))
 else (bif Nat.ble i 899 then (bif Nat.ble i 893 then (bif Nat.ble i 890 then (bif Nat.ble i 888 then .tri 5 6 9
 else (bif Nat.ble i 889 then .tri 5 6 10
 else .tri 5 6 11))
 else (bif Nat.ble i 891 then .tri 5 6 12
 else (bif Nat.ble i 892 then .tri 5 6 13
 else .tri 5 6 14)))
 else (bif Nat.ble i 896 then (bif Nat.ble i 894 then .tri 5 6 15
 else (bif Nat.ble i 895 then .tri 5 6 16
 else .tri 5 6 17))
 else (bif Nat.ble i 897 then .tri 5 6 18
 else (bif Nat.ble i 898 then .tri 5 6 19
 else .tri 5 6 20))))
 else (bif Nat.ble i 905 then (bif Nat.ble i 902 then (bif Nat.ble i 900 then .tri 5 6 21
 else (bif Nat.ble i 901 then .tri 5 6 22
 else .tri 5 6 23))
 else (bif Nat.ble i 903 then .tri 5 6 25
 else (bif Nat.ble i 904 then .tri 5 7 8
 else .tri 5 7 9)))
 else (bif Nat.ble i 908 then (bif Nat.ble i 906 then .tri 5 7 10
 else (bif Nat.ble i 907 then .tri 5 7 11
 else .tri 5 7 12))
 else (bif Nat.ble i 909 then .tri 5 7 13
 else (bif Nat.ble i 910 then .tri 5 7 14
 else .tri 5 7 15))))))

private def why912 (i : Nat) : Reason :=
 (bif Nat.ble i 935 then (bif Nat.ble i 923 then (bif Nat.ble i 917 then (bif Nat.ble i 914 then (bif Nat.ble i 912 then .tri 5 7 16
 else (bif Nat.ble i 913 then .tri 5 7 17
 else .tri 5 7 18))
 else (bif Nat.ble i 915 then .tri 5 7 19
 else (bif Nat.ble i 916 then .tri 5 7 20
 else .tri 5 7 21)))
 else (bif Nat.ble i 920 then (bif Nat.ble i 918 then .tri 5 7 22
 else (bif Nat.ble i 919 then .tri 5 7 23
 else .tri 5 7 24))
 else (bif Nat.ble i 921 then .tri 5 8 9
 else (bif Nat.ble i 922 then .tri 5 8 10
 else .tri 5 8 11))))
 else (bif Nat.ble i 929 then (bif Nat.ble i 926 then (bif Nat.ble i 924 then .tri 5 8 12
 else (bif Nat.ble i 925 then .tri 5 8 13
 else .tri 5 8 14))
 else (bif Nat.ble i 927 then .tri 5 8 15
 else (bif Nat.ble i 928 then .tri 5 8 16
 else .tri 5 8 17)))
 else (bif Nat.ble i 932 then (bif Nat.ble i 930 then .tri 5 8 18
 else (bif Nat.ble i 931 then .tri 5 8 19
 else .tri 5 8 20))
 else (bif Nat.ble i 933 then .tri 5 8 21
 else (bif Nat.ble i 934 then .tri 5 8 22
 else .tri 5 8 23)))))
 else (bif Nat.ble i 947 then (bif Nat.ble i 941 then (bif Nat.ble i 938 then (bif Nat.ble i 936 then .tri 5 8 24
 else (bif Nat.ble i 937 then .tri 5 9 10
 else .tri 5 9 11))
 else (bif Nat.ble i 939 then .tri 5 9 12
 else (bif Nat.ble i 940 then .tri 5 9 13
 else .tri 5 9 14)))
 else (bif Nat.ble i 944 then (bif Nat.ble i 942 then .tri 5 9 15
 else (bif Nat.ble i 943 then .tri 5 9 16
 else .tri 5 9 17))
 else (bif Nat.ble i 945 then .tri 5 9 18
 else (bif Nat.ble i 946 then .tri 5 9 19
 else .tri 5 9 20))))
 else (bif Nat.ble i 953 then (bif Nat.ble i 950 then (bif Nat.ble i 948 then .tri 5 9 21
 else (bif Nat.ble i 949 then .tri 5 9 22
 else .tri 5 9 24))
 else (bif Nat.ble i 951 then .tri 5 9 25
 else (bif Nat.ble i 952 then .tri 5 10 11
 else .tri 5 10 12)))
 else (bif Nat.ble i 956 then (bif Nat.ble i 954 then .tri 5 10 13
 else (bif Nat.ble i 955 then .tri 5 10 14
 else .tri 5 10 15))
 else (bif Nat.ble i 957 then .tri 5 10 16
 else (bif Nat.ble i 958 then .tri 5 10 17
 else .tri 5 10 18))))))

private def why960 (i : Nat) : Reason :=
 (bif Nat.ble i 983 then (bif Nat.ble i 971 then (bif Nat.ble i 965 then (bif Nat.ble i 962 then (bif Nat.ble i 960 then .tri 5 10 19
 else (bif Nat.ble i 961 then .tri 5 10 20
 else .tri 5 10 21))
 else (bif Nat.ble i 963 then .tri 5 10 22
 else (bif Nat.ble i 964 then .tri 5 10 23
 else .tri 5 10 24)))
 else (bif Nat.ble i 968 then (bif Nat.ble i 966 then .tri 5 10 25
 else (bif Nat.ble i 967 then .tri 5 10 26
 else .tri 5 11 15))
 else (bif Nat.ble i 969 then .tri 5 11 16
 else (bif Nat.ble i 970 then .tri 5 11 17
 else .tri 5 11 18))))
 else (bif Nat.ble i 977 then (bif Nat.ble i 974 then (bif Nat.ble i 972 then .tri 5 11 19
 else (bif Nat.ble i 973 then .tri 5 11 20
 else .tri 5 11 21))
 else (bif Nat.ble i 975 then .tri 5 11 22
 else (bif Nat.ble i 976 then .tri 5 12 15
 else .tri 5 12 16)))
 else (bif Nat.ble i 980 then (bif Nat.ble i 978 then .tri 5 12 17
 else (bif Nat.ble i 979 then .tri 5 12 18
 else .tri 5 12 19))
 else (bif Nat.ble i 981 then .tri 5 12 20
 else (bif Nat.ble i 982 then .tri 5 12 21
 else .tri 5 12 22)))))
 else (bif Nat.ble i 995 then (bif Nat.ble i 989 then (bif Nat.ble i 986 then (bif Nat.ble i 984 then .tri 5 12 26
 else (bif Nat.ble i 985 then .tri 5 13 15
 else .tri 5 13 16))
 else (bif Nat.ble i 987 then .tri 5 13 17
 else (bif Nat.ble i 988 then .tri 5 13 18
 else .tri 5 13 19)))
 else (bif Nat.ble i 992 then (bif Nat.ble i 990 then .tri 5 13 20
 else (bif Nat.ble i 991 then .tri 5 13 21
 else .tri 5 13 22))
 else (bif Nat.ble i 993 then .tri 5 13 25
 else (bif Nat.ble i 994 then .tri 5 14 15
 else .tri 5 14 16))))
 else (bif Nat.ble i 1001 then (bif Nat.ble i 998 then (bif Nat.ble i 996 then .tri 5 14 17
 else (bif Nat.ble i 997 then .tri 5 14 18
 else .tri 5 14 19))
 else (bif Nat.ble i 999 then .tri 5 14 20
 else (bif Nat.ble i 1000 then .tri 5 14 22
 else .tri 5 15 19)))
 else (bif Nat.ble i 1004 then (bif Nat.ble i 1002 then .tri 5 15 20
 else (bif Nat.ble i 1003 then .tri 5 15 21
 else .tri 5 15 26))
 else (bif Nat.ble i 1005 then .tri 5 17 19
 else (bif Nat.ble i 1006 then .tri 5 18 20
 else .tri 5 19 25))))))

private def why1008 (i : Nat) : Reason :=
 (bif Nat.ble i 1031 then (bif Nat.ble i 1019 then (bif Nat.ble i 1013 then (bif Nat.ble i 1010 then (bif Nat.ble i 1008 then .tri 6 7 8
 else (bif Nat.ble i 1009 then .tri 6 7 9
 else .tri 6 7 10))
 else (bif Nat.ble i 1011 then .tri 6 7 11
 else (bif Nat.ble i 1012 then .tri 6 7 12
 else .tri 6 7 13)))
 else (bif Nat.ble i 1016 then (bif Nat.ble i 1014 then .tri 6 7 14
 else (bif Nat.ble i 1015 then .tri 6 7 15
 else .tri 6 7 16))
 else (bif Nat.ble i 1017 then .tri 6 7 17
 else (bif Nat.ble i 1018 then .tri 6 7 18
 else .tri 6 7 19))))
 else (bif Nat.ble i 1025 then (bif Nat.ble i 1022 then (bif Nat.ble i 1020 then .tri 6 7 20
 else (bif Nat.ble i 1021 then .tri 6 7 21
 else .tri 6 7 22))
 else (bif Nat.ble i 1023 then .tri 6 7 23
 else (bif Nat.ble i 1024 then .tri 6 7 24
 else .tri 6 8 9)))
 else (bif Nat.ble i 1028 then (bif Nat.ble i 1026 then .tri 6 8 10
 else (bif Nat.ble i 1027 then .tri 6 8 11
 else .tri 6 8 12))
 else (bif Nat.ble i 1029 then .tri 6 8 13
 else (bif Nat.ble i 1030 then .tri 6 8 14
 else .tri 6 8 15)))))
 else (bif Nat.ble i 1043 then (bif Nat.ble i 1037 then (bif Nat.ble i 1034 then (bif Nat.ble i 1032 then .tri 6 8 16
 else (bif Nat.ble i 1033 then .tri 6 8 17
 else .tri 6 8 18))
 else (bif Nat.ble i 1035 then .tri 6 8 19
 else (bif Nat.ble i 1036 then .tri 6 8 20
 else .tri 6 8 21)))
 else (bif Nat.ble i 1040 then (bif Nat.ble i 1038 then .tri 6 8 22
 else (bif Nat.ble i 1039 then .tri 6 8 23
 else .tri 6 8 24))
 else (bif Nat.ble i 1041 then .tri 6 9 10
 else (bif Nat.ble i 1042 then .tri 6 9 11
 else .tri 6 9 12))))
 else (bif Nat.ble i 1049 then (bif Nat.ble i 1046 then (bif Nat.ble i 1044 then .tri 6 9 13
 else (bif Nat.ble i 1045 then .tri 6 9 14
 else .tri 6 9 15))
 else (bif Nat.ble i 1047 then .tri 6 9 16
 else (bif Nat.ble i 1048 then .tri 6 9 17
 else .tri 6 9 18)))
 else (bif Nat.ble i 1052 then (bif Nat.ble i 1050 then .tri 6 9 19
 else (bif Nat.ble i 1051 then .tri 6 9 20
 else .tri 6 9 21))
 else (bif Nat.ble i 1053 then .tri 6 9 22
 else (bif Nat.ble i 1054 then .tri 6 9 23
 else .tri 6 9 24))))))

private def why1056 (i : Nat) : Reason :=
 (bif Nat.ble i 1079 then (bif Nat.ble i 1067 then (bif Nat.ble i 1061 then (bif Nat.ble i 1058 then (bif Nat.ble i 1056 then .tri 6 9 25
 else (bif Nat.ble i 1057 then .tri 6 10 11
 else .tri 6 10 12))
 else (bif Nat.ble i 1059 then .tri 6 10 13
 else (bif Nat.ble i 1060 then .tri 6 10 14
 else .tri 6 10 15)))
 else (bif Nat.ble i 1064 then (bif Nat.ble i 1062 then .tri 6 10 16
 else (bif Nat.ble i 1063 then .tri 6 10 17
 else .tri 6 10 18))
 else (bif Nat.ble i 1065 then .tri 6 10 19
 else (bif Nat.ble i 1066 then .tri 6 10 20
 else .tri 6 10 21))))
 else (bif Nat.ble i 1073 then (bif Nat.ble i 1070 then (bif Nat.ble i 1068 then .tri 6 10 22
 else (bif Nat.ble i 1069 then .tri 6 10 23
 else .tri 6 10 24))
 else (bif Nat.ble i 1071 then .tri 6 10 25
 else (bif Nat.ble i 1072 then .tri 6 10 26
 else .tri 6 11 15)))
 else (bif Nat.ble i 1076 then (bif Nat.ble i 1074 then .tri 6 11 16
 else (bif Nat.ble i 1075 then .tri 6 11 17
 else .tri 6 11 18))
 else (bif Nat.ble i 1077 then .tri 6 11 19
 else (bif Nat.ble i 1078 then .tri 6 11 20
 else .tri 6 11 21)))))
 else (bif Nat.ble i 1091 then (bif Nat.ble i 1085 then (bif Nat.ble i 1082 then (bif Nat.ble i 1080 then .tri 6 11 22
 else (bif Nat.ble i 1081 then .tri 6 11 25
 else .tri 6 12 15))
 else (bif Nat.ble i 1083 then .tri 6 12 16
 else (bif Nat.ble i 1084 then .tri 6 12 17
 else .tri 6 12 18)))
 else (bif Nat.ble i 1088 then (bif Nat.ble i 1086 then .tri 6 12 19
 else (bif Nat.ble i 1087 then .tri 6 12 20
 else .tri 6 12 21))
 else (bif Nat.ble i 1089 then .tri 6 12 22
 else (bif Nat.ble i 1090 then .tri 6 12 23
 else .tri 6 12 25))))
 else (bif Nat.ble i 1097 then (bif Nat.ble i 1094 then (bif Nat.ble i 1092 then .tri 6 13 15
 else (bif Nat.ble i 1093 then .tri 6 13 16
 else .tri 6 13 18))
 else (bif Nat.ble i 1095 then .tri 6 13 19
 else (bif Nat.ble i 1096 then .tri 6 13 21
 else .tri 6 13 22)))
 else (bif Nat.ble i 1100 then (bif Nat.ble i 1098 then .tri 6 13 23
 else (bif Nat.ble i 1099 then .tri 6 13 25
 else .tri 6 14 15))
 else (bif Nat.ble i 1101 then .tri 6 14 16
 else (bif Nat.ble i 1102 then .tri 6 14 17
 else .tri 6 14 19))))))

private def why1104 (i : Nat) : Reason :=
 (bif Nat.ble i 1127 then (bif Nat.ble i 1115 then (bif Nat.ble i 1109 then (bif Nat.ble i 1106 then (bif Nat.ble i 1104 then .tri 6 14 20
 else (bif Nat.ble i 1105 then .tri 6 16 20
 else .tri 6 16 22))
 else (bif Nat.ble i 1107 then .tri 6 17 20
 else (bif Nat.ble i 1108 then .tri 6 18 24
 else .tri 6 19 25)))
 else (bif Nat.ble i 1112 then (bif Nat.ble i 1110 then .tri 6 20 25
 else (bif Nat.ble i 1111 then .tri 6 21 23
 else .tri 7 8 9))
 else (bif Nat.ble i 1113 then .tri 7 8 10
 else (bif Nat.ble i 1114 then .tri 7 8 11
 else .tri 7 8 12))))
 else (bif Nat.ble i 1121 then (bif Nat.ble i 1118 then (bif Nat.ble i 1116 then .tri 7 8 13
 else (bif Nat.ble i 1117 then .tri 7 8 14
 else .tri 7 8 15))
 else (bif Nat.ble i 1119 then .tri 7 8 16
 else (bif Nat.ble i 1120 then .tri 7 8 17
 else .tri 7 8 18)))
 else (bif Nat.ble i 1124 then (bif Nat.ble i 1122 then .tri 7 8 19
 else (bif Nat.ble i 1123 then .tri 7 8 20
 else .tri 7 8 21))
 else (bif Nat.ble i 1125 then .tri 7 8 22
 else (bif Nat.ble i 1126 then .tri 7 8 23
 else .tri 7 8 24)))))
 else (bif Nat.ble i 1139 then (bif Nat.ble i 1133 then (bif Nat.ble i 1130 then (bif Nat.ble i 1128 then .tri 7 9 10
 else (bif Nat.ble i 1129 then .tri 7 9 11
 else .tri 7 9 12))
 else (bif Nat.ble i 1131 then .tri 7 9 13
 else (bif Nat.ble i 1132 then .tri 7 9 14
 else .tri 7 9 15)))
 else (bif Nat.ble i 1136 then (bif Nat.ble i 1134 then .tri 7 9 16
 else (bif Nat.ble i 1135 then .tri 7 9 17
 else .tri 7 9 18))
 else (bif Nat.ble i 1137 then .tri 7 9 19
 else (bif Nat.ble i 1138 then .tri 7 9 20
 else .tri 7 9 21))))
 else (bif Nat.ble i 1145 then (bif Nat.ble i 1142 then (bif Nat.ble i 1140 then .tri 7 9 22
 else (bif Nat.ble i 1141 then .tri 7 9 23
 else .tri 7 9 24))
 else (bif Nat.ble i 1143 then .tri 7 10 11
 else (bif Nat.ble i 1144 then .tri 7 10 12
 else .tri 7 10 13)))
 else (bif Nat.ble i 1148 then (bif Nat.ble i 1146 then .tri 7 10 14
 else (bif Nat.ble i 1147 then .tri 7 10 15
 else .tri 7 10 16))
 else (bif Nat.ble i 1149 then .tri 7 10 17
 else (bif Nat.ble i 1150 then .tri 7 10 18
 else .tri 7 10 19))))))

private def why1152 (i : Nat) : Reason :=
 (bif Nat.ble i 1175 then (bif Nat.ble i 1163 then (bif Nat.ble i 1157 then (bif Nat.ble i 1154 then (bif Nat.ble i 1152 then .tri 7 10 20
 else (bif Nat.ble i 1153 then .tri 7 10 21
 else .tri 7 10 22))
 else (bif Nat.ble i 1155 then .tri 7 10 23
 else (bif Nat.ble i 1156 then .tri 7 10 24
 else .tri 7 10 25)))
 else (bif Nat.ble i 1160 then (bif Nat.ble i 1158 then .tri 7 10 26
 else (bif Nat.ble i 1159 then .tri 7 11 15
 else .tri 7 11 16))
 else (bif Nat.ble i 1161 then .tri 7 11 17
 else (bif Nat.ble i 1162 then .tri 7 11 18
 else .tri 7 11 19))))
 else (bif Nat.ble i 1169 then (bif Nat.ble i 1166 then (bif Nat.ble i 1164 then .tri 7 11 20
 else (bif Nat.ble i 1165 then .tri 7 11 21
 else .tri 7 11 22))
 else (bif Nat.ble i 1167 then .tri 7 12 15
 else (bif Nat.ble i 1168 then .tri 7 12 16
 else .tri 7 12 17)))
 else (bif Nat.ble i 1172 then (bif Nat.ble i 1170 then .tri 7 12 18
 else (bif Nat.ble i 1171 then .tri 7 12 19
 else .tri 7 12 20))
 else (bif Nat.ble i 1173 then .tri 7 12 21
 else (bif Nat.ble i 1174 then .tri 7 12 22
 else .tri 7 13 15)))))
 else (bif Nat.ble i 1187 then (bif Nat.ble i 1181 then (bif Nat.ble i 1178 then (bif Nat.ble i 1176 then .tri 7 13 16
 else (bif Nat.ble i 1177 then .tri 7 13 17
 else .tri 7 13 18))
 else (bif Nat.ble i 1179 then .tri 7 13 19
 else (bif Nat.ble i 1180 then .tri 7 13 20
 else .tri 7 13 21)))
 else (bif Nat.ble i 1184 then (bif Nat.ble i 1182 then .tri 7 13 22
 else (bif Nat.ble i 1183 then .tri 7 14 15
 else .tri 7 14 16))
 else (bif Nat.ble i 1185 then .tri 7 14 17
 else (bif Nat.ble i 1186 then .tri 7 14 19
 else .tri 7 14 20))))
 else (bif Nat.ble i 1193 then (bif Nat.ble i 1190 then (bif Nat.ble i 1188 then .tri 7 15 21
 else (bif Nat.ble i 1189 then .tri 7 15 22
 else .tri 7 15 25))
 else (bif Nat.ble i 1191 then .tri 7 17 21
 else (bif Nat.ble i 1192 then .tri 7 18 20
 else .tri 7 19 23)))
 else (bif Nat.ble i 1196 then (bif Nat.ble i 1194 then .tri 7 20 24
 else (bif Nat.ble i 1195 then .tri 7 21 23
 else .tri 7 21 24))
 else (bif Nat.ble i 1197 then .tri 8 9 10
 else (bif Nat.ble i 1198 then .tri 8 9 11
 else .tri 8 9 12))))))

private def why1200 (i : Nat) : Reason :=
 (bif Nat.ble i 1223 then (bif Nat.ble i 1211 then (bif Nat.ble i 1205 then (bif Nat.ble i 1202 then (bif Nat.ble i 1200 then .tri 8 9 13
 else (bif Nat.ble i 1201 then .tri 8 9 14
 else .tri 8 9 15))
 else (bif Nat.ble i 1203 then .tri 8 9 16
 else (bif Nat.ble i 1204 then .tri 8 9 17
 else .tri 8 9 18)))
 else (bif Nat.ble i 1208 then (bif Nat.ble i 1206 then .tri 8 9 19
 else (bif Nat.ble i 1207 then .tri 8 9 20
 else .tri 8 9 21))
 else (bif Nat.ble i 1209 then .tri 8 9 22
 else (bif Nat.ble i 1210 then .tri 8 9 23
 else .tri 8 9 24))))
 else (bif Nat.ble i 1217 then (bif Nat.ble i 1214 then (bif Nat.ble i 1212 then .tri 8 9 25
 else (bif Nat.ble i 1213 then .tri 8 10 11
 else .tri 8 10 12))
 else (bif Nat.ble i 1215 then .tri 8 10 13
 else (bif Nat.ble i 1216 then .tri 8 10 14
 else .tri 8 10 15)))
 else (bif Nat.ble i 1220 then (bif Nat.ble i 1218 then .tri 8 10 16
 else (bif Nat.ble i 1219 then .tri 8 10 17
 else .tri 8 10 18))
 else (bif Nat.ble i 1221 then .tri 8 10 19
 else (bif Nat.ble i 1222 then .tri 8 10 20
 else .tri 8 10 21)))))
 else (bif Nat.ble i 1235 then (bif Nat.ble i 1229 then (bif Nat.ble i 1226 then (bif Nat.ble i 1224 then .tri 8 10 22
 else (bif Nat.ble i 1225 then .tri 8 10 23
 else .tri 8 10 24))
 else (bif Nat.ble i 1227 then .tri 8 10 26
 else (bif Nat.ble i 1228 then .tri 8 11 15
 else .tri 8 11 16)))
 else (bif Nat.ble i 1232 then (bif Nat.ble i 1230 then .tri 8 11 17
 else (bif Nat.ble i 1231 then .tri 8 11 18
 else .tri 8 11 20))
 else (bif Nat.ble i 1233 then .tri 8 11 21
 else (bif Nat.ble i 1234 then .tri 8 11 22
 else .tri 8 12 15))))
 else (bif Nat.ble i 1241 then (bif Nat.ble i 1238 then (bif Nat.ble i 1236 then .tri 8 12 16
 else (bif Nat.ble i 1237 then .tri 8 12 17
 else .tri 8 12 18))
 else (bif Nat.ble i 1239 then .tri 8 12 19
 else (bif Nat.ble i 1240 then .tri 8 12 20
 else .tri 8 12 21)))
 else (bif Nat.ble i 1244 then (bif Nat.ble i 1242 then .tri 8 12 22
 else (bif Nat.ble i 1243 then .tri 8 13 15
 else .tri 8 13 16))
 else (bif Nat.ble i 1245 then .tri 8 13 18
 else (bif Nat.ble i 1246 then .tri 8 13 19
 else .tri 8 13 20))))))

private def why1248 (i : Nat) : Reason :=
 (bif Nat.ble i 1271 then (bif Nat.ble i 1259 then (bif Nat.ble i 1253 then (bif Nat.ble i 1250 then (bif Nat.ble i 1248 then .tri 8 13 21
 else (bif Nat.ble i 1249 then .tri 8 14 15
 else .tri 8 14 16))
 else (bif Nat.ble i 1251 then .tri 8 14 17
 else (bif Nat.ble i 1252 then .tri 8 14 19
 else .tri 8 14 20)))
 else (bif Nat.ble i 1256 then (bif Nat.ble i 1254 then .tri 8 15 22
 else (bif Nat.ble i 1255 then .tri 8 16 21
 else .tri 8 16 22))
 else (bif Nat.ble i 1257 then .tri 8 16 24
 else (bif Nat.ble i 1258 then .tri 8 17 21
 else .tri 8 17 22))))
 else (bif Nat.ble i 1265 then (bif Nat.ble i 1262 then (bif Nat.ble i 1260 then .tri 8 19 26
 else (bif Nat.ble i 1261 then .tri 9 10 11
 else .tri 9 10 12))
 else (bif Nat.ble i 1263 then .tri 9 10 13
 else (bif Nat.ble i 1264 then .tri 9 10 14
 else .tri 9 10 15)))
 else (bif Nat.ble i 1268 then (bif Nat.ble i 1266 then .tri 9 10 16
 else (bif Nat.ble i 1267 then .tri 9 10 17
 else .tri 9 10 18))
 else (bif Nat.ble i 1269 then .tri 9 10 19
 else (bif Nat.ble i 1270 then .tri 9 10 20
 else .tri 9 10 21)))))
 else (bif Nat.ble i 1283 then (bif Nat.ble i 1277 then (bif Nat.ble i 1274 then (bif Nat.ble i 1272 then .tri 9 10 22
 else (bif Nat.ble i 1273 then .tri 9 10 23
 else .tri 9 10 24))
 else (bif Nat.ble i 1275 then .tri 9 10 26
 else (bif Nat.ble i 1276 then .tri 9 11 15
 else .tri 9 11 16)))
 else (bif Nat.ble i 1280 then (bif Nat.ble i 1278 then .tri 9 11 17
 else (bif Nat.ble i 1279 then .tri 9 11 20
 else .tri 9 11 21))
 else (bif Nat.ble i 1281 then .tri 9 12 15
 else (bif Nat.ble i 1282 then .tri 9 12 16
 else .tri 9 12 17))))
 else (bif Nat.ble i 1289 then (bif Nat.ble i 1286 then (bif Nat.ble i 1284 then .tri 9 12 18
 else (bif Nat.ble i 1285 then .tri 9 12 19
 else .tri 9 12 20))
 else (bif Nat.ble i 1287 then .tri 9 12 22
 else (bif Nat.ble i 1288 then .tri 9 13 15
 else .tri 9 13 16)))
 else (bif Nat.ble i 1292 then (bif Nat.ble i 1290 then .tri 9 13 19
 else (bif Nat.ble i 1291 then .tri 9 13 26
 else .tri 9 14 20))
 else (bif Nat.ble i 1293 then .tri 9 19 24
 else (bif Nat.ble i 1294 then .tri 9 20 23
 else .tri 9 20 24))))))

private def why1296 (i : Nat) : Reason :=
 (bif Nat.ble i 1319 then (bif Nat.ble i 1307 then (bif Nat.ble i 1301 then (bif Nat.ble i 1298 then (bif Nat.ble i 1296 then .tri 9 20 26
 else (bif Nat.ble i 1297 then .tri 9 22 24
 else .tri 10 11 16))
 else (bif Nat.ble i 1299 then .tri 10 11 18
 else (bif Nat.ble i 1300 then .tri 10 11 19
 else .tri 10 11 22)))
 else (bif Nat.ble i 1304 then (bif Nat.ble i 1302 then .tri 10 12 15
 else (bif Nat.ble i 1303 then .tri 10 12 17
 else .tri 10 12 20))
 else (bif Nat.ble i 1305 then .tri 10 12 22
 else (bif Nat.ble i 1306 then .tri 10 14 15
 else .tri 10 14 17))))
 else (bif Nat.ble i 1313 then (bif Nat.ble i 1310 then (bif Nat.ble i 1308 then .tri 10 15 19
 else (bif Nat.ble i 1309 then .tri 10 17 19
 else .alpha [] [0, 1, 2, 3, 4]))
 else (bif Nat.ble i 1311 then .alpha [] [0, 1, 2, 3, 5]
 else (bif Nat.ble i 1312 then .alpha [] [0, 1, 2, 3, 6]
 else .alpha [] [0, 1, 2, 3, 7])))
 else (bif Nat.ble i 1316 then (bif Nat.ble i 1314 then .alpha [] [0, 1, 2, 3, 8]
 else (bif Nat.ble i 1315 then .alpha [] [0, 1, 2, 3, 9]
 else .alpha [] [0, 1, 2, 3, 10]))
 else (bif Nat.ble i 1317 then .alpha [] [0, 1, 2, 4, 5]
 else (bif Nat.ble i 1318 then .alpha [] [0, 1, 2, 4, 6]
 else .alpha [] [0, 1, 2, 4, 7])))))
 else (bif Nat.ble i 1331 then (bif Nat.ble i 1325 then (bif Nat.ble i 1322 then (bif Nat.ble i 1320 then .alpha [] [0, 1, 2, 4, 8]
 else (bif Nat.ble i 1321 then .alpha [] [0, 1, 2, 4, 9]
 else .alpha [] [0, 1, 2, 4, 10]))
 else (bif Nat.ble i 1323 then .alpha [] [0, 1, 2, 5, 6]
 else (bif Nat.ble i 1324 then .alpha [] [0, 1, 2, 5, 7]
 else .alpha [] [0, 1, 2, 5, 8])))
 else (bif Nat.ble i 1328 then (bif Nat.ble i 1326 then .alpha [] [0, 1, 2, 5, 9]
 else (bif Nat.ble i 1327 then .alpha [] [0, 1, 2, 5, 10]
 else .alpha [] [0, 1, 2, 6, 7]))
 else (bif Nat.ble i 1329 then .alpha [] [0, 1, 2, 6, 8]
 else (bif Nat.ble i 1330 then .alpha [] [0, 1, 2, 6, 9]
 else .alpha [] [0, 1, 2, 7, 8]))))
 else (bif Nat.ble i 1337 then (bif Nat.ble i 1334 then (bif Nat.ble i 1332 then .alpha [] [0, 1, 2, 7, 9]
 else (bif Nat.ble i 1333 then .alpha [] [0, 1, 2, 7, 10]
 else .alpha [] [0, 1, 2, 8, 9]))
 else (bif Nat.ble i 1335 then .alpha [] [0, 1, 2, 8, 10]
 else (bif Nat.ble i 1336 then .alpha [] [0, 1, 2, 9, 10]
 else .alpha [] [0, 1, 3, 4, 5])))
 else (bif Nat.ble i 1340 then (bif Nat.ble i 1338 then .alpha [] [0, 1, 3, 4, 6]
 else (bif Nat.ble i 1339 then .alpha [] [0, 1, 3, 4, 7]
 else .alpha [] [0, 1, 3, 4, 8]))
 else (bif Nat.ble i 1341 then .alpha [] [0, 1, 3, 4, 9]
 else (bif Nat.ble i 1342 then .alpha [] [0, 1, 3, 4, 10]
 else .alpha [] [0, 1, 3, 5, 6]))))))

private def why1344 (i : Nat) : Reason :=
 (bif Nat.ble i 1367 then (bif Nat.ble i 1355 then (bif Nat.ble i 1349 then (bif Nat.ble i 1346 then (bif Nat.ble i 1344 then .alpha [] [0, 1, 3, 5, 7]
 else (bif Nat.ble i 1345 then .alpha [] [0, 1, 3, 5, 8]
 else .alpha [] [0, 1, 3, 5, 9]))
 else (bif Nat.ble i 1347 then .alpha [] [0, 1, 3, 5, 10]
 else (bif Nat.ble i 1348 then .alpha [] [0, 1, 3, 6, 7]
 else .alpha [] [0, 1, 3, 6, 8])))
 else (bif Nat.ble i 1352 then (bif Nat.ble i 1350 then .alpha [] [0, 1, 3, 6, 9]
 else (bif Nat.ble i 1351 then .alpha [] [0, 1, 3, 6, 10]
 else .alpha [] [0, 1, 3, 7, 8]))
 else (bif Nat.ble i 1353 then .alpha [] [0, 1, 3, 7, 9]
 else (bif Nat.ble i 1354 then .alpha [] [0, 1, 3, 8, 9]
 else .alpha [] [0, 1, 3, 8, 10]))))
 else (bif Nat.ble i 1361 then (bif Nat.ble i 1358 then (bif Nat.ble i 1356 then .alpha [] [0, 1, 3, 9, 10]
 else (bif Nat.ble i 1357 then .alpha [] [0, 1, 4, 5, 6]
 else .alpha [] [0, 1, 4, 5, 7]))
 else (bif Nat.ble i 1359 then .alpha [] [0, 1, 4, 5, 8]
 else (bif Nat.ble i 1360 then .alpha [] [0, 1, 4, 5, 9]
 else .alpha [] [0, 1, 4, 5, 10])))
 else (bif Nat.ble i 1364 then (bif Nat.ble i 1362 then .alpha [] [0, 1, 4, 6, 7]
 else (bif Nat.ble i 1363 then .alpha [] [0, 1, 4, 6, 8]
 else .alpha [] [0, 1, 4, 6, 9]))
 else (bif Nat.ble i 1365 then .alpha [] [0, 1, 4, 6, 10]
 else (bif Nat.ble i 1366 then .alpha [] [0, 1, 4, 7, 8]
 else .alpha [] [0, 1, 4, 7, 9])))))
 else (bif Nat.ble i 1379 then (bif Nat.ble i 1373 then (bif Nat.ble i 1370 then (bif Nat.ble i 1368 then .alpha [] [0, 1, 4, 8, 9]
 else (bif Nat.ble i 1369 then .alpha [] [0, 1, 4, 8, 10]
 else .alpha [] [0, 1, 4, 9, 10]))
 else (bif Nat.ble i 1371 then .alpha [] [0, 1, 5, 6, 7]
 else (bif Nat.ble i 1372 then .alpha [] [0, 1, 5, 6, 8]
 else .alpha [] [0, 1, 5, 6, 9])))
 else (bif Nat.ble i 1376 then (bif Nat.ble i 1374 then .alpha [] [0, 1, 5, 6, 10]
 else (bif Nat.ble i 1375 then .alpha [] [0, 1, 5, 7, 8]
 else .alpha [] [0, 1, 5, 7, 9]))
 else (bif Nat.ble i 1377 then .alpha [] [0, 1, 5, 7, 10]
 else (bif Nat.ble i 1378 then .alpha [] [0, 1, 5, 8, 9]
 else .alpha [] [0, 1, 5, 8, 10]))))
 else (bif Nat.ble i 1385 then (bif Nat.ble i 1382 then (bif Nat.ble i 1380 then .alpha [] [0, 1, 5, 9, 10]
 else (bif Nat.ble i 1381 then .alpha [] [0, 1, 6, 7, 8]
 else .alpha [] [0, 1, 6, 7, 9]))
 else (bif Nat.ble i 1383 then .alpha [] [0, 1, 6, 7, 10]
 else (bif Nat.ble i 1384 then .alpha [] [0, 1, 6, 8, 9]
 else .alpha [] [0, 1, 6, 8, 10])))
 else (bif Nat.ble i 1388 then (bif Nat.ble i 1386 then .alpha [] [0, 1, 6, 9, 10]
 else (bif Nat.ble i 1387 then .alpha [] [0, 1, 7, 8, 9]
 else .alpha [] [0, 1, 7, 8, 10]))
 else (bif Nat.ble i 1389 then .alpha [] [0, 1, 7, 9, 10]
 else (bif Nat.ble i 1390 then .alpha [] [0, 1, 8, 9, 10]
 else .alpha [] [0, 2, 3, 4, 5]))))))

private def why1392 (i : Nat) : Reason :=
 (bif Nat.ble i 1415 then (bif Nat.ble i 1403 then (bif Nat.ble i 1397 then (bif Nat.ble i 1394 then (bif Nat.ble i 1392 then .alpha [] [0, 2, 3, 4, 6]
 else (bif Nat.ble i 1393 then .alpha [] [0, 2, 3, 4, 7]
 else .alpha [] [0, 2, 3, 4, 8]))
 else (bif Nat.ble i 1395 then .alpha [] [0, 2, 3, 4, 9]
 else (bif Nat.ble i 1396 then .alpha [] [0, 2, 3, 4, 10]
 else .alpha [] [0, 2, 3, 5, 6])))
 else (bif Nat.ble i 1400 then (bif Nat.ble i 1398 then .alpha [] [0, 2, 3, 5, 7]
 else (bif Nat.ble i 1399 then .alpha [] [0, 2, 3, 5, 8]
 else .alpha [] [0, 2, 3, 5, 9]))
 else (bif Nat.ble i 1401 then .alpha [] [0, 2, 3, 5, 10]
 else (bif Nat.ble i 1402 then .alpha [] [0, 2, 3, 6, 7]
 else .alpha [] [0, 2, 3, 6, 8]))))
 else (bif Nat.ble i 1409 then (bif Nat.ble i 1406 then (bif Nat.ble i 1404 then .alpha [] [0, 2, 3, 6, 9]
 else (bif Nat.ble i 1405 then .alpha [] [0, 2, 3, 6, 10]
 else .alpha [] [0, 2, 3, 7, 8]))
 else (bif Nat.ble i 1407 then .alpha [] [0, 2, 3, 7, 9]
 else (bif Nat.ble i 1408 then .alpha [] [0, 2, 3, 7, 10]
 else .alpha [] [0, 2, 3, 8, 9])))
 else (bif Nat.ble i 1412 then (bif Nat.ble i 1410 then .alpha [] [0, 2, 3, 8, 10]
 else (bif Nat.ble i 1411 then .alpha [] [0, 2, 3, 9, 10]
 else .alpha [] [0, 2, 4, 5, 6]))
 else (bif Nat.ble i 1413 then .alpha [] [0, 2, 4, 5, 7]
 else (bif Nat.ble i 1414 then .alpha [] [0, 2, 4, 5, 8]
 else .alpha [] [0, 2, 4, 5, 9])))))
 else (bif Nat.ble i 1427 then (bif Nat.ble i 1421 then (bif Nat.ble i 1418 then (bif Nat.ble i 1416 then .alpha [] [0, 2, 4, 5, 10]
 else (bif Nat.ble i 1417 then .alpha [] [0, 2, 4, 6, 7]
 else .alpha [] [0, 2, 4, 6, 8]))
 else (bif Nat.ble i 1419 then .alpha [] [0, 2, 4, 6, 9]
 else (bif Nat.ble i 1420 then .alpha [] [0, 2, 4, 6, 10]
 else .alpha [] [0, 2, 4, 7, 8])))
 else (bif Nat.ble i 1424 then (bif Nat.ble i 1422 then .alpha [] [0, 2, 4, 7, 9]
 else (bif Nat.ble i 1423 then .alpha [] [0, 2, 4, 7, 10]
 else .alpha [] [0, 2, 4, 8, 9]))
 else (bif Nat.ble i 1425 then .alpha [] [0, 2, 4, 8, 10]
 else (bif Nat.ble i 1426 then .alpha [] [0, 2, 4, 9, 10]
 else .alpha [] [0, 2, 5, 6, 7]))))
 else (bif Nat.ble i 1433 then (bif Nat.ble i 1430 then (bif Nat.ble i 1428 then .alpha [] [0, 2, 5, 6, 8]
 else (bif Nat.ble i 1429 then .alpha [] [0, 2, 5, 6, 9]
 else .alpha [] [0, 2, 5, 6, 10]))
 else (bif Nat.ble i 1431 then .alpha [] [0, 2, 5, 7, 8]
 else (bif Nat.ble i 1432 then .alpha [] [0, 2, 5, 7, 9]
 else .alpha [] [0, 2, 5, 7, 10])))
 else (bif Nat.ble i 1436 then (bif Nat.ble i 1434 then .alpha [] [0, 2, 5, 8, 9]
 else (bif Nat.ble i 1435 then .alpha [] [0, 2, 5, 8, 10]
 else .alpha [] [0, 2, 5, 9, 10]))
 else (bif Nat.ble i 1437 then .alpha [] [0, 2, 6, 7, 8]
 else (bif Nat.ble i 1438 then .alpha [] [0, 2, 6, 7, 9]
 else .alpha [] [0, 2, 6, 7, 10]))))))

private def why1440 (i : Nat) : Reason :=
 (bif Nat.ble i 1463 then (bif Nat.ble i 1451 then (bif Nat.ble i 1445 then (bif Nat.ble i 1442 then (bif Nat.ble i 1440 then .alpha [] [0, 2, 6, 8, 9]
 else (bif Nat.ble i 1441 then .alpha [] [0, 2, 6, 8, 10]
 else .alpha [] [0, 2, 6, 9, 10]))
 else (bif Nat.ble i 1443 then .alpha [] [0, 2, 7, 8, 9]
 else (bif Nat.ble i 1444 then .alpha [] [0, 2, 7, 8, 10]
 else .alpha [] [0, 2, 7, 9, 10])))
 else (bif Nat.ble i 1448 then (bif Nat.ble i 1446 then .alpha [] [0, 2, 8, 9, 10]
 else (bif Nat.ble i 1447 then .alpha [] [0, 3, 4, 5, 6]
 else .alpha [] [0, 3, 4, 5, 7]))
 else (bif Nat.ble i 1449 then .alpha [] [0, 3, 4, 5, 8]
 else (bif Nat.ble i 1450 then .alpha [] [0, 3, 4, 5, 9]
 else .alpha [] [0, 3, 4, 5, 10]))))
 else (bif Nat.ble i 1457 then (bif Nat.ble i 1454 then (bif Nat.ble i 1452 then .alpha [] [0, 3, 4, 6, 7]
 else (bif Nat.ble i 1453 then .alpha [] [0, 3, 4, 6, 8]
 else .alpha [] [0, 3, 4, 6, 9]))
 else (bif Nat.ble i 1455 then .alpha [] [0, 3, 4, 6, 10]
 else (bif Nat.ble i 1456 then .alpha [] [0, 3, 4, 7, 8]
 else .alpha [] [0, 3, 4, 7, 9])))
 else (bif Nat.ble i 1460 then (bif Nat.ble i 1458 then .alpha [] [0, 3, 4, 7, 10]
 else (bif Nat.ble i 1459 then .alpha [] [0, 3, 4, 8, 9]
 else .alpha [] [0, 3, 4, 8, 10]))
 else (bif Nat.ble i 1461 then .alpha [] [0, 3, 4, 9, 10]
 else (bif Nat.ble i 1462 then .alpha [] [0, 3, 5, 6, 7]
 else .alpha [] [0, 3, 5, 6, 8])))))
 else (bif Nat.ble i 1475 then (bif Nat.ble i 1469 then (bif Nat.ble i 1466 then (bif Nat.ble i 1464 then .alpha [] [0, 3, 5, 6, 9]
 else (bif Nat.ble i 1465 then .alpha [] [0, 3, 5, 6, 10]
 else .alpha [] [0, 3, 5, 7, 8]))
 else (bif Nat.ble i 1467 then .alpha [] [0, 3, 5, 7, 9]
 else (bif Nat.ble i 1468 then .alpha [] [0, 3, 5, 7, 10]
 else .alpha [] [0, 3, 5, 8, 9])))
 else (bif Nat.ble i 1472 then (bif Nat.ble i 1470 then .alpha [] [0, 3, 5, 9, 10]
 else (bif Nat.ble i 1471 then .alpha [] [0, 3, 6, 7, 8]
 else .alpha [] [0, 3, 6, 7, 9]))
 else (bif Nat.ble i 1473 then .alpha [] [0, 3, 6, 8, 9]
 else (bif Nat.ble i 1474 then .alpha [] [0, 3, 6, 9, 10]
 else .alpha [] [0, 3, 7, 8, 9]))))
 else (bif Nat.ble i 1481 then (bif Nat.ble i 1478 then (bif Nat.ble i 1476 then .alpha [] [0, 3, 7, 8, 10]
 else (bif Nat.ble i 1477 then .alpha [] [0, 3, 7, 9, 10]
 else .alpha [] [0, 3, 8, 9, 10]))
 else (bif Nat.ble i 1479 then .alpha [] [0, 4, 5, 6, 7]
 else (bif Nat.ble i 1480 then .alpha [] [0, 4, 5, 6, 8]
 else .alpha [] [0, 4, 5, 6, 9])))
 else (bif Nat.ble i 1484 then (bif Nat.ble i 1482 then .alpha [] [0, 4, 5, 6, 10]
 else (bif Nat.ble i 1483 then .alpha [] [0, 4, 5, 7, 8]
 else .alpha [] [0, 4, 5, 7, 9]))
 else (bif Nat.ble i 1485 then .alpha [] [0, 4, 5, 8, 9]
 else (bif Nat.ble i 1486 then .alpha [] [0, 4, 5, 9, 10]
 else .alpha [] [0, 4, 6, 7, 8]))))))

private def why1488 (i : Nat) : Reason :=
 (bif Nat.ble i 1511 then (bif Nat.ble i 1499 then (bif Nat.ble i 1493 then (bif Nat.ble i 1490 then (bif Nat.ble i 1488 then .alpha [] [0, 4, 6, 7, 9]
 else (bif Nat.ble i 1489 then .alpha [] [0, 4, 6, 8, 9]
 else .alpha [] [0, 4, 6, 8, 10]))
 else (bif Nat.ble i 1491 then .alpha [] [0, 4, 6, 9, 10]
 else (bif Nat.ble i 1492 then .alpha [] [0, 4, 7, 8, 9]
 else .alpha [] [0, 4, 7, 8, 10])))
 else (bif Nat.ble i 1496 then (bif Nat.ble i 1494 then .alpha [] [0, 4, 7, 9, 10]
 else (bif Nat.ble i 1495 then .alpha [] [0, 4, 8, 9, 10]
 else .alpha [] [0, 5, 6, 7, 8]))
 else (bif Nat.ble i 1497 then .alpha [] [0, 5, 6, 7, 9]
 else (bif Nat.ble i 1498 then .alpha [] [0, 5, 6, 7, 10]
 else .alpha [] [0, 5, 6, 8, 9]))))
 else (bif Nat.ble i 1505 then (bif Nat.ble i 1502 then (bif Nat.ble i 1500 then .alpha [] [0, 5, 6, 8, 10]
 else (bif Nat.ble i 1501 then .alpha [] [0, 5, 6, 9, 10]
 else .alpha [] [0, 5, 7, 8, 9]))
 else (bif Nat.ble i 1503 then .alpha [] [0, 5, 7, 8, 10]
 else (bif Nat.ble i 1504 then .alpha [] [0, 5, 8, 9, 10]
 else .alpha [] [0, 6, 7, 8, 9])))
 else (bif Nat.ble i 1508 then (bif Nat.ble i 1506 then .alpha [] [0, 6, 7, 8, 10]
 else (bif Nat.ble i 1507 then .alpha [] [0, 6, 7, 9, 10]
 else .alpha [] [0, 6, 8, 9, 10]))
 else (bif Nat.ble i 1509 then .alpha [] [0, 7, 8, 9, 10]
 else (bif Nat.ble i 1510 then .alpha [] [1, 2, 3, 4, 5]
 else .alpha [] [1, 2, 3, 4, 6])))))
 else (bif Nat.ble i 1523 then (bif Nat.ble i 1517 then (bif Nat.ble i 1514 then (bif Nat.ble i 1512 then .alpha [] [1, 2, 3, 4, 7]
 else (bif Nat.ble i 1513 then .alpha [] [1, 2, 3, 4, 8]
 else .alpha [] [1, 2, 3, 4, 9]))
 else (bif Nat.ble i 1515 then .alpha [] [1, 2, 3, 4, 10]
 else (bif Nat.ble i 1516 then .alpha [] [1, 2, 3, 5, 6]
 else .alpha [] [1, 2, 3, 5, 7])))
 else (bif Nat.ble i 1520 then (bif Nat.ble i 1518 then .alpha [] [1, 2, 3, 5, 8]
 else (bif Nat.ble i 1519 then .alpha [] [1, 2, 3, 5, 9]
 else .alpha [] [1, 2, 3, 5, 10]))
 else (bif Nat.ble i 1521 then .alpha [] [1, 2, 3, 6, 7]
 else (bif Nat.ble i 1522 then .alpha [] [1, 2, 3, 6, 8]
 else .alpha [] [1, 2, 3, 6, 9]))))
 else (bif Nat.ble i 1529 then (bif Nat.ble i 1526 then (bif Nat.ble i 1524 then .alpha [] [1, 2, 3, 6, 10]
 else (bif Nat.ble i 1525 then .alpha [] [1, 2, 3, 7, 8]
 else .alpha [] [1, 2, 3, 7, 9]))
 else (bif Nat.ble i 1527 then .alpha [] [1, 2, 3, 7, 10]
 else (bif Nat.ble i 1528 then .alpha [] [1, 2, 3, 8, 9]
 else .alpha [] [1, 2, 3, 8, 10])))
 else (bif Nat.ble i 1532 then (bif Nat.ble i 1530 then .alpha [] [1, 2, 3, 9, 10]
 else (bif Nat.ble i 1531 then .alpha [] [1, 2, 4, 5, 6]
 else .alpha [] [1, 2, 4, 5, 7]))
 else (bif Nat.ble i 1533 then .alpha [] [1, 2, 4, 6, 7]
 else (bif Nat.ble i 1534 then .alpha [] [1, 2, 4, 6, 8]
 else .alpha [] [1, 2, 4, 6, 9]))))))

private def why1536 (i : Nat) : Reason :=
 (bif Nat.ble i 1559 then (bif Nat.ble i 1547 then (bif Nat.ble i 1541 then (bif Nat.ble i 1538 then (bif Nat.ble i 1536 then .alpha [] [1, 2, 4, 6, 10]
 else (bif Nat.ble i 1537 then .alpha [] [1, 2, 4, 7, 8]
 else .alpha [] [1, 2, 4, 7, 9]))
 else (bif Nat.ble i 1539 then .alpha [] [1, 2, 4, 7, 10]
 else (bif Nat.ble i 1540 then .alpha [] [1, 2, 4, 8, 9]
 else .alpha [] [1, 2, 4, 8, 10])))
 else (bif Nat.ble i 1544 then (bif Nat.ble i 1542 then .alpha [] [1, 2, 4, 9, 10]
 else (bif Nat.ble i 1543 then .alpha [] [1, 2, 5, 6, 7]
 else .alpha [] [1, 2, 5, 6, 8]))
 else (bif Nat.ble i 1545 then .alpha [] [1, 2, 5, 6, 9]
 else (bif Nat.ble i 1546 then .alpha [] [1, 2, 5, 6, 10]
 else .alpha [] [1, 2, 5, 7, 8]))))
 else (bif Nat.ble i 1553 then (bif Nat.ble i 1550 then (bif Nat.ble i 1548 then .alpha [] [1, 2, 5, 7, 9]
 else (bif Nat.ble i 1549 then .alpha [] [1, 2, 5, 7, 10]
 else .alpha [] [1, 2, 5, 8, 9]))
 else (bif Nat.ble i 1551 then .alpha [] [1, 2, 5, 8, 10]
 else (bif Nat.ble i 1552 then .alpha [] [1, 2, 5, 9, 10]
 else .alpha [] [1, 2, 6, 7, 8])))
 else (bif Nat.ble i 1556 then (bif Nat.ble i 1554 then .alpha [] [1, 2, 6, 7, 9]
 else (bif Nat.ble i 1555 then .alpha [] [1, 2, 6, 7, 10]
 else .alpha [] [1, 2, 6, 8, 10]))
 else (bif Nat.ble i 1557 then .alpha [] [1, 2, 6, 9, 10]
 else (bif Nat.ble i 1558 then .alpha [] [1, 2, 7, 8, 9]
 else .alpha [] [1, 2, 7, 8, 10])))))
 else (bif Nat.ble i 1571 then (bif Nat.ble i 1565 then (bif Nat.ble i 1562 then (bif Nat.ble i 1560 then .alpha [] [1, 2, 7, 9, 10]
 else (bif Nat.ble i 1561 then .alpha [] [1, 2, 8, 9, 10]
 else .alpha [] [1, 3, 4, 5, 6]))
 else (bif Nat.ble i 1563 then .alpha [] [1, 3, 4, 5, 7]
 else (bif Nat.ble i 1564 then .alpha [] [1, 3, 4, 5, 8]
 else .alpha [] [1, 3, 4, 5, 9])))
 else (bif Nat.ble i 1568 then (bif Nat.ble i 1566 then .alpha [] [1, 3, 4, 5, 10]
 else (bif Nat.ble i 1567 then .alpha [] [1, 3, 4, 6, 7]
 else .alpha [] [1, 3, 4, 6, 8]))
 else (bif Nat.ble i 1569 then .alpha [] [1, 3, 4, 6, 9]
 else (bif Nat.ble i 1570 then .alpha [] [1, 3, 4, 6, 10]
 else .alpha [] [1, 3, 4, 7, 8]))))
 else (bif Nat.ble i 1577 then (bif Nat.ble i 1574 then (bif Nat.ble i 1572 then .alpha [] [1, 3, 4, 7, 9]
 else (bif Nat.ble i 1573 then .alpha [] [1, 3, 4, 7, 10]
 else .alpha [] [1, 3, 4, 8, 9]))
 else (bif Nat.ble i 1575 then .alpha [] [1, 3, 4, 8, 10]
 else (bif Nat.ble i 1576 then .alpha [] [1, 3, 4, 9, 10]
 else .alpha [] [1, 3, 5, 6, 7])))
 else (bif Nat.ble i 1580 then (bif Nat.ble i 1578 then .alpha [] [1, 3, 5, 6, 8]
 else (bif Nat.ble i 1579 then .alpha [] [1, 3, 5, 6, 9]
 else .alpha [] [1, 3, 5, 6, 10]))
 else (bif Nat.ble i 1581 then .alpha [] [1, 3, 5, 7, 8]
 else (bif Nat.ble i 1582 then .alpha [] [1, 3, 5, 7, 9]
 else .alpha [] [1, 3, 5, 7, 10]))))))

private def why1584 (i : Nat) : Reason :=
 (bif Nat.ble i 1607 then (bif Nat.ble i 1595 then (bif Nat.ble i 1589 then (bif Nat.ble i 1586 then (bif Nat.ble i 1584 then .alpha [] [1, 3, 5, 8, 9]
 else (bif Nat.ble i 1585 then .alpha [] [1, 3, 5, 8, 10]
 else .alpha [] [1, 3, 5, 9, 10]))
 else (bif Nat.ble i 1587 then .alpha [] [1, 3, 6, 7, 8]
 else (bif Nat.ble i 1588 then .alpha [] [1, 3, 6, 7, 9]
 else .alpha [] [1, 3, 6, 7, 10])))
 else (bif Nat.ble i 1592 then (bif Nat.ble i 1590 then .alpha [] [1, 3, 6, 8, 9]
 else (bif Nat.ble i 1591 then .alpha [] [1, 3, 6, 8, 10]
 else .alpha [] [1, 3, 6, 9, 10]))
 else (bif Nat.ble i 1593 then .alpha [] [1, 3, 7, 8, 9]
 else (bif Nat.ble i 1594 then .alpha [] [1, 3, 7, 8, 10]
 else .alpha [] [1, 3, 7, 9, 10]))))
 else (bif Nat.ble i 1601 then (bif Nat.ble i 1598 then (bif Nat.ble i 1596 then .alpha [] [1, 3, 8, 9, 10]
 else (bif Nat.ble i 1597 then .alpha [] [1, 4, 5, 6, 7]
 else .alpha [] [1, 4, 5, 6, 9]))
 else (bif Nat.ble i 1599 then .alpha [] [1, 4, 5, 6, 10]
 else (bif Nat.ble i 1600 then .alpha [] [1, 4, 5, 7, 8]
 else .alpha [] [1, 4, 5, 7, 9])))
 else (bif Nat.ble i 1604 then (bif Nat.ble i 1602 then .alpha [] [1, 4, 5, 7, 10]
 else (bif Nat.ble i 1603 then .alpha [] [1, 4, 5, 8, 9]
 else .alpha [] [1, 4, 5, 8, 10]))
 else (bif Nat.ble i 1605 then .alpha [] [1, 4, 5, 9, 10]
 else (bif Nat.ble i 1606 then .alpha [] [1, 4, 6, 7, 8]
 else .alpha [] [1, 4, 6, 7, 9])))))
 else (bif Nat.ble i 1619 then (bif Nat.ble i 1613 then (bif Nat.ble i 1610 then (bif Nat.ble i 1608 then .alpha [] [1, 4, 6, 7, 10]
 else (bif Nat.ble i 1609 then .alpha [] [1, 4, 6, 8, 9]
 else .alpha [] [1, 4, 6, 8, 10]))
 else (bif Nat.ble i 1611 then .alpha [] [1, 4, 6, 9, 10]
 else (bif Nat.ble i 1612 then .alpha [] [1, 4, 7, 8, 9]
 else .alpha [] [1, 4, 7, 8, 10])))
 else (bif Nat.ble i 1616 then (bif Nat.ble i 1614 then .alpha [] [1, 4, 7, 9, 10]
 else (bif Nat.ble i 1615 then .alpha [] [1, 4, 8, 9, 10]
 else .alpha [] [1, 5, 6, 7, 8]))
 else (bif Nat.ble i 1617 then .alpha [] [1, 5, 6, 7, 9]
 else (bif Nat.ble i 1618 then .alpha [] [1, 5, 6, 7, 10]
 else .alpha [] [1, 5, 6, 8, 9]))))
 else (bif Nat.ble i 1625 then (bif Nat.ble i 1622 then (bif Nat.ble i 1620 then .alpha [] [1, 5, 6, 8, 10]
 else (bif Nat.ble i 1621 then .alpha [] [1, 5, 6, 9, 10]
 else .alpha [] [1, 5, 7, 8, 9]))
 else (bif Nat.ble i 1623 then .alpha [] [1, 5, 7, 8, 10]
 else (bif Nat.ble i 1624 then .alpha [] [1, 5, 7, 9, 10]
 else .alpha [] [1, 5, 8, 9, 10])))
 else (bif Nat.ble i 1628 then (bif Nat.ble i 1626 then .alpha [] [1, 6, 7, 8, 10]
 else (bif Nat.ble i 1627 then .alpha [] [1, 6, 7, 9, 10]
 else .alpha [] [1, 6, 8, 9, 10]))
 else (bif Nat.ble i 1629 then .alpha [] [1, 7, 8, 9, 10]
 else (bif Nat.ble i 1630 then .alpha [] [2, 3, 4, 5, 6]
 else .alpha [] [2, 3, 4, 5, 7]))))))

private def why1632 (i : Nat) : Reason :=
 (bif Nat.ble i 1655 then (bif Nat.ble i 1643 then (bif Nat.ble i 1637 then (bif Nat.ble i 1634 then (bif Nat.ble i 1632 then .alpha [] [2, 3, 4, 5, 8]
 else (bif Nat.ble i 1633 then .alpha [] [2, 3, 4, 5, 9]
 else .alpha [] [2, 3, 4, 5, 10]))
 else (bif Nat.ble i 1635 then .alpha [] [2, 3, 4, 6, 7]
 else (bif Nat.ble i 1636 then .alpha [] [2, 3, 4, 6, 9]
 else .alpha [] [2, 3, 4, 6, 10])))
 else (bif Nat.ble i 1640 then (bif Nat.ble i 1638 then .alpha [] [2, 3, 4, 7, 8]
 else (bif Nat.ble i 1639 then .alpha [] [2, 3, 4, 7, 9]
 else .alpha [] [2, 3, 4, 7, 10]))
 else (bif Nat.ble i 1641 then .alpha [] [2, 3, 4, 8, 9]
 else (bif Nat.ble i 1642 then .alpha [] [2, 3, 4, 8, 10]
 else .alpha [] [2, 3, 4, 9, 10]))))
 else (bif Nat.ble i 1649 then (bif Nat.ble i 1646 then (bif Nat.ble i 1644 then .alpha [] [2, 3, 5, 6, 7]
 else (bif Nat.ble i 1645 then .alpha [] [2, 3, 5, 6, 9]
 else .alpha [] [2, 3, 5, 6, 10]))
 else (bif Nat.ble i 1647 then .alpha [] [2, 3, 5, 7, 8]
 else (bif Nat.ble i 1648 then .alpha [] [2, 3, 5, 7, 9]
 else .alpha [] [2, 3, 5, 7, 10])))
 else (bif Nat.ble i 1652 then (bif Nat.ble i 1650 then .alpha [] [2, 3, 5, 8, 9]
 else (bif Nat.ble i 1651 then .alpha [] [2, 3, 5, 8, 10]
 else .alpha [] [2, 3, 5, 9, 10]))
 else (bif Nat.ble i 1653 then .alpha [] [2, 3, 6, 7, 8]
 else (bif Nat.ble i 1654 then .alpha [] [2, 3, 6, 7, 9]
 else .alpha [] [2, 3, 6, 7, 10])))))
 else (bif Nat.ble i 1667 then (bif Nat.ble i 1661 then (bif Nat.ble i 1658 then (bif Nat.ble i 1656 then .alpha [] [2, 3, 6, 8, 9]
 else (bif Nat.ble i 1657 then .alpha [] [2, 3, 6, 8, 10]
 else .alpha [] [2, 3, 6, 9, 10]))
 else (bif Nat.ble i 1659 then .alpha [] [2, 3, 7, 8, 9]
 else (bif Nat.ble i 1660 then .alpha [] [2, 3, 7, 8, 10]
 else .alpha [] [2, 3, 7, 9, 10])))
 else (bif Nat.ble i 1664 then (bif Nat.ble i 1662 then .alpha [] [2, 3, 8, 9, 10]
 else (bif Nat.ble i 1663 then .alpha [] [2, 4, 5, 6, 7]
 else .alpha [] [2, 4, 5, 6, 8]))
 else (bif Nat.ble i 1665 then .alpha [] [2, 4, 5, 6, 9]
 else (bif Nat.ble i 1666 then .alpha [] [2, 4, 5, 6, 10]
 else .alpha [] [2, 4, 5, 7, 8]))))
 else (bif Nat.ble i 1673 then (bif Nat.ble i 1670 then (bif Nat.ble i 1668 then .alpha [] [2, 4, 5, 7, 9]
 else (bif Nat.ble i 1669 then .alpha [] [2, 4, 5, 7, 10]
 else .alpha [] [2, 4, 5, 9, 10]))
 else (bif Nat.ble i 1671 then .alpha [] [2, 4, 6, 7, 8]
 else (bif Nat.ble i 1672 then .alpha [] [2, 4, 6, 7, 9]
 else .alpha [] [2, 4, 6, 7, 10])))
 else (bif Nat.ble i 1676 then (bif Nat.ble i 1674 then .alpha [] [2, 4, 6, 8, 9]
 else (bif Nat.ble i 1675 then .alpha [] [2, 4, 6, 8, 10]
 else .alpha [] [2, 4, 6, 9, 10]))
 else (bif Nat.ble i 1677 then .alpha [] [2, 4, 7, 8, 9]
 else (bif Nat.ble i 1678 then .alpha [] [2, 4, 7, 8, 10]
 else .alpha [] [2, 4, 7, 9, 10]))))))

private def why1680 (i : Nat) : Reason :=
 (bif Nat.ble i 1703 then (bif Nat.ble i 1691 then (bif Nat.ble i 1685 then (bif Nat.ble i 1682 then (bif Nat.ble i 1680 then .alpha [] [2, 4, 8, 9, 10]
 else (bif Nat.ble i 1681 then .alpha [] [2, 5, 6, 7, 8]
 else .alpha [] [2, 5, 6, 7, 9]))
 else (bif Nat.ble i 1683 then .alpha [] [2, 5, 6, 7, 10]
 else (bif Nat.ble i 1684 then .alpha [] [2, 5, 6, 8, 10]
 else .alpha [] [2, 5, 6, 9, 10])))
 else (bif Nat.ble i 1688 then (bif Nat.ble i 1686 then .alpha [] [2, 5, 7, 8, 9]
 else (bif Nat.ble i 1687 then .alpha [] [2, 5, 7, 8, 10]
 else .alpha [] [2, 5, 7, 9, 10]))
 else (bif Nat.ble i 1689 then .alpha [] [2, 5, 8, 9, 10]
 else (bif Nat.ble i 1690 then .alpha [] [2, 6, 7, 8, 10]
 else .alpha [] [2, 7, 8, 9, 10]))))
 else (bif Nat.ble i 1697 then (bif Nat.ble i 1694 then (bif Nat.ble i 1692 then .alpha [] [3, 4, 5, 6, 7]
 else (bif Nat.ble i 1693 then .alpha [] [3, 4, 5, 6, 9]
 else .alpha [] [3, 4, 5, 6, 10]))
 else (bif Nat.ble i 1695 then .alpha [] [3, 4, 5, 7, 8]
 else (bif Nat.ble i 1696 then .alpha [] [3, 4, 5, 7, 9]
 else .alpha [] [3, 4, 5, 7, 10])))
 else (bif Nat.ble i 1700 then (bif Nat.ble i 1698 then .alpha [] [3, 4, 5, 9, 10]
 else (bif Nat.ble i 1699 then .alpha [] [3, 4, 6, 7, 8]
 else .alpha [] [3, 4, 6, 7, 9]))
 else (bif Nat.ble i 1701 then .alpha [] [3, 4, 6, 7, 10]
 else (bif Nat.ble i 1702 then .alpha [] [3, 4, 6, 8, 10]
 else .alpha [] [3, 4, 6, 9, 10])))))
 else (bif Nat.ble i 1715 then (bif Nat.ble i 1709 then (bif Nat.ble i 1706 then (bif Nat.ble i 1704 then .alpha [] [3, 4, 7, 8, 10]
 else (bif Nat.ble i 1705 then .alpha [] [3, 5, 6, 7, 8]
 else .alpha [] [3, 5, 6, 7, 9]))
 else (bif Nat.ble i 1707 then .alpha [] [3, 5, 6, 7, 10]
 else (bif Nat.ble i 1708 then .alpha [] [3, 5, 6, 8, 9]
 else .alpha [] [3, 5, 6, 8, 10])))
 else (bif Nat.ble i 1712 then (bif Nat.ble i 1710 then .alpha [] [3, 5, 6, 9, 10]
 else (bif Nat.ble i 1711 then .alpha [] [3, 5, 7, 8, 9]
 else .alpha [] [3, 5, 7, 8, 10]))
 else (bif Nat.ble i 1713 then .alpha [] [3, 5, 7, 9, 10]
 else (bif Nat.ble i 1714 then .alpha [] [3, 5, 8, 9, 10]
 else .alpha [] [3, 6, 7, 8, 9]))))
 else (bif Nat.ble i 1721 then (bif Nat.ble i 1718 then (bif Nat.ble i 1716 then .alpha [] [3, 6, 7, 8, 10]
 else (bif Nat.ble i 1717 then .alpha [] [3, 6, 7, 9, 10]
 else .alpha [] [4, 5, 6, 7, 8]))
 else (bif Nat.ble i 1719 then .alpha [] [4, 5, 6, 7, 9]
 else (bif Nat.ble i 1720 then .alpha [] [4, 5, 6, 7, 10]
 else .alpha [] [4, 5, 6, 8, 9])))
 else (bif Nat.ble i 1724 then (bif Nat.ble i 1722 then .alpha [] [4, 5, 6, 8, 10]
 else (bif Nat.ble i 1723 then .alpha [] [4, 5, 6, 9, 10]
 else .alpha [] [4, 5, 7, 8, 9]))
 else (bif Nat.ble i 1725 then .alpha [] [4, 5, 7, 8, 10]
 else (bif Nat.ble i 1726 then .alpha [] [4, 5, 7, 9, 10]
 else .alpha [] [4, 6, 7, 8, 9]))))))

private def why1728 (i : Nat) : Reason :=
 (bif Nat.ble i 1751 then (bif Nat.ble i 1739 then (bif Nat.ble i 1733 then (bif Nat.ble i 1730 then (bif Nat.ble i 1728 then .alpha [] [4, 6, 7, 8, 10]
 else (bif Nat.ble i 1729 then .alpha [] [4, 6, 7, 9, 10]
 else .alpha [] [4, 6, 8, 9, 10]))
 else (bif Nat.ble i 1731 then .alpha [] [4, 7, 8, 9, 10]
 else (bif Nat.ble i 1732 then .alpha [] [5, 6, 7, 8, 9]
 else .alpha [] [5, 6, 7, 8, 10])))
 else (bif Nat.ble i 1736 then (bif Nat.ble i 1734 then .alpha [] [5, 6, 7, 9, 10]
 else (bif Nat.ble i 1735 then .alpha [] [5, 6, 8, 9, 10]
 else .alpha [] [5, 7, 8, 9, 10]))
 else (bif Nat.ble i 1737 then .alpha [] [6, 7, 8, 9, 10]
 else (bif Nat.ble i 1738 then .alpha [0] [0, 1, 2, 3, 11, 12]
 else .alpha [0] [0, 1, 2, 3, 11, 14]))))
 else (bif Nat.ble i 1745 then (bif Nat.ble i 1742 then (bif Nat.ble i 1740 then .alpha [0] [0, 1, 2, 4, 11, 12]
 else (bif Nat.ble i 1741 then .alpha [0] [0, 1, 2, 4, 12, 14]
 else .alpha [0] [0, 1, 2, 5, 11, 12]))
 else (bif Nat.ble i 1743 then .alpha [0] [0, 1, 2, 6, 11, 12]
 else (bif Nat.ble i 1744 then .alpha [0] [0, 1, 2, 7, 11, 12]
 else .alpha [0] [0, 1, 2, 8, 11, 12])))
 else (bif Nat.ble i 1748 then (bif Nat.ble i 1746 then .alpha [0] [0, 1, 2, 9, 11, 12]
 else (bif Nat.ble i 1747 then .alpha [0] [0, 1, 2, 10, 11, 12]
 else .alpha [0] [0, 1, 2, 11, 12, 13]))
 else (bif Nat.ble i 1749 then .alpha [0] [0, 1, 3, 4, 11, 12]
 else (bif Nat.ble i 1750 then .alpha [0] [0, 1, 3, 4, 11, 13]
 else .alpha [0] [0, 1, 3, 4, 12, 13])))))
 else (bif Nat.ble i 1763 then (bif Nat.ble i 1757 then (bif Nat.ble i 1754 then (bif Nat.ble i 1752 then .alpha [0] [0, 1, 3, 5, 11, 12]
 else (bif Nat.ble i 1753 then .alpha [0] [0, 1, 3, 5, 11, 13]
 else .alpha [0] [0, 1, 3, 5, 12, 13]))
 else (bif Nat.ble i 1755 then .alpha [0] [0, 1, 3, 5, 12, 14]
 else (bif Nat.ble i 1756 then .alpha [0] [0, 1, 3, 6, 11, 12]
 else .alpha [0] [0, 1, 3, 6, 11, 13])))
 else (bif Nat.ble i 1760 then (bif Nat.ble i 1758 then .alpha [0] [0, 1, 3, 6, 12, 13]
 else (bif Nat.ble i 1759 then .alpha [0] [0, 1, 3, 7, 11, 12]
 else .alpha [0] [0, 1, 3, 7, 11, 13]))
 else (bif Nat.ble i 1761 then .alpha [0] [0, 1, 3, 7, 12, 13]
 else (bif Nat.ble i 1762 then .alpha [0] [0, 1, 3, 8, 11, 12]
 else .alpha [0] [0, 1, 3, 8, 11, 13]))))
 else (bif Nat.ble i 1769 then (bif Nat.ble i 1766 then (bif Nat.ble i 1764 then .alpha [0] [0, 1, 3, 8, 12, 13]
 else (bif Nat.ble i 1765 then .alpha [0] [0, 1, 3, 9, 11, 12]
 else .alpha [0] [0, 1, 3, 9, 11, 13]))
 else (bif Nat.ble i 1767 then .alpha [0] [0, 1, 3, 9, 12, 13]
 else (bif Nat.ble i 1768 then .alpha [0] [0, 1, 3, 10, 11, 12]
 else .alpha [0] [0, 1, 3, 10, 11, 13])))
 else (bif Nat.ble i 1772 then (bif Nat.ble i 1770 then .alpha [0] [0, 1, 3, 10, 12, 13]
 else (bif Nat.ble i 1771 then .alpha [0] [0, 1, 3, 11, 12, 13]
 else .alpha [0] [0, 1, 4, 5, 11, 12]))
 else (bif Nat.ble i 1773 then .alpha [0] [0, 1, 4, 5, 12, 13]
 else (bif Nat.ble i 1774 then .alpha [0] [0, 1, 4, 6, 11, 12]
 else .alpha [0] [0, 1, 4, 6, 11, 13]))))))

private def why1776 (i : Nat) : Reason :=
 (bif Nat.ble i 1799 then (bif Nat.ble i 1787 then (bif Nat.ble i 1781 then (bif Nat.ble i 1778 then (bif Nat.ble i 1776 then .alpha [0] [0, 1, 4, 6, 12, 13]
 else (bif Nat.ble i 1777 then .alpha [0] [0, 1, 4, 7, 11, 12]
 else .alpha [0] [0, 1, 4, 7, 12, 13]))
 else (bif Nat.ble i 1779 then .alpha [0] [0, 1, 4, 8, 11, 12]
 else (bif Nat.ble i 1780 then .alpha [0] [0, 1, 4, 8, 11, 13]
 else .alpha [0] [0, 1, 4, 8, 11, 14])))
 else (bif Nat.ble i 1784 then (bif Nat.ble i 1782 then .alpha [0] [0, 1, 4, 8, 12, 13]
 else (bif Nat.ble i 1783 then .alpha [0] [0, 1, 4, 9, 11, 12]
 else .alpha [0] [0, 1, 4, 9, 11, 13]))
 else (bif Nat.ble i 1785 then .alpha [0] [0, 1, 4, 9, 12, 13]
 else (bif Nat.ble i 1786 then .alpha [0] [0, 1, 4, 10, 11, 12]
 else .alpha [0] [0, 1, 4, 10, 11, 13]))))
 else (bif Nat.ble i 1793 then (bif Nat.ble i 1790 then (bif Nat.ble i 1788 then .alpha [0] [0, 1, 4, 10, 12, 13]
 else (bif Nat.ble i 1789 then .alpha [0] [0, 1, 4, 11, 12, 13]
 else .alpha [0] [0, 1, 5, 6, 11, 12]))
 else (bif Nat.ble i 1791 then .alpha [0] [0, 1, 5, 6, 12, 13]
 else (bif Nat.ble i 1792 then .alpha [0] [0, 1, 5, 7, 11, 12]
 else .alpha [0] [0, 1, 5, 7, 11, 13])))
 else (bif Nat.ble i 1796 then (bif Nat.ble i 1794 then .alpha [0] [0, 1, 5, 7, 12, 13]
 else (bif Nat.ble i 1795 then .alpha [0] [0, 1, 5, 8, 11, 12]
 else .alpha [0] [0, 1, 5, 8, 11, 13]))
 else (bif Nat.ble i 1797 then .alpha [0] [0, 1, 5, 8, 12, 13]
 else (bif Nat.ble i 1798 then .alpha [0] [0, 1, 5, 9, 11, 12]
 else .alpha [0] [0, 1, 5, 9, 11, 13])))))
 else (bif Nat.ble i 1811 then (bif Nat.ble i 1805 then (bif Nat.ble i 1802 then (bif Nat.ble i 1800 then .alpha [0] [0, 1, 5, 9, 12, 13]
 else (bif Nat.ble i 1801 then .alpha [0] [0, 1, 5, 10, 11, 12]
 else .alpha [0] [0, 1, 5, 10, 11, 13]))
 else (bif Nat.ble i 1803 then .alpha [0] [0, 1, 5, 10, 12, 13]
 else (bif Nat.ble i 1804 then .alpha [0] [0, 1, 5, 11, 12, 13]
 else .alpha [0] [0, 1, 6, 7, 11, 12])))
 else (bif Nat.ble i 1808 then (bif Nat.ble i 1806 then .alpha [0] [0, 1, 6, 7, 12, 13]
 else (bif Nat.ble i 1807 then .alpha [0] [0, 1, 6, 8, 11, 12]
 else .alpha [0] [0, 1, 6, 8, 12, 13]))
 else (bif Nat.ble i 1809 then .alpha [0] [0, 1, 6, 11, 12, 13]
 else (bif Nat.ble i 1810 then .alpha [0] [0, 1, 7, 8, 11, 12]
 else .alpha [0] [0, 1, 7, 8, 11, 13]))))
 else (bif Nat.ble i 1817 then (bif Nat.ble i 1814 then (bif Nat.ble i 1812 then .alpha [0] [0, 1, 7, 8, 12, 13]
 else (bif Nat.ble i 1813 then .alpha [0] [0, 1, 7, 9, 11, 12]
 else .alpha [0] [0, 1, 7, 9, 11, 13]))
 else (bif Nat.ble i 1815 then .alpha [0] [0, 1, 7, 9, 12, 13]
 else (bif Nat.ble i 1816 then .alpha [0] [0, 1, 7, 10, 11, 13]
 else .alpha [0] [0, 1, 7, 11, 12, 13])))
 else (bif Nat.ble i 1820 then (bif Nat.ble i 1818 then .alpha [0] [0, 1, 7, 11, 12, 14]
 else (bif Nat.ble i 1819 then .alpha [0] [0, 1, 8, 9, 11, 12]
 else .alpha [0] [0, 1, 8, 9, 11, 13]))
 else (bif Nat.ble i 1821 then .alpha [0] [0, 1, 8, 9, 12, 13]
 else (bif Nat.ble i 1822 then .alpha [0] [0, 1, 8, 10, 11, 12]
 else .alpha [0] [0, 1, 8, 10, 12, 13]))))))

private def why1824 (i : Nat) : Reason :=
 (bif Nat.ble i 1847 then (bif Nat.ble i 1835 then (bif Nat.ble i 1829 then (bif Nat.ble i 1826 then (bif Nat.ble i 1824 then .alpha [0] [0, 1, 8, 11, 12, 13]
 else (bif Nat.ble i 1825 then .alpha [0] [0, 1, 9, 10, 11, 12]
 else .alpha [0] [0, 1, 9, 10, 11, 13]))
 else (bif Nat.ble i 1827 then .alpha [0] [0, 1, 9, 10, 12, 13]
 else (bif Nat.ble i 1828 then .alpha [0] [0, 1, 9, 11, 12, 13]
 else .alpha [0] [0, 1, 10, 11, 12, 13])))
 else (bif Nat.ble i 1832 then (bif Nat.ble i 1830 then .alpha [0] [0, 1, 11, 12, 13, 14]
 else (bif Nat.ble i 1831 then .alpha [0] [0, 2, 3, 4, 11, 12]
 else .alpha [0] [0, 2, 3, 4, 11, 13]))
 else (bif Nat.ble i 1833 then .alpha [0] [0, 2, 3, 4, 11, 14]
 else (bif Nat.ble i 1834 then .alpha [0] [0, 2, 3, 4, 12, 13]
 else .alpha [0] [0, 2, 3, 5, 11, 12]))))
 else (bif Nat.ble i 1841 then (bif Nat.ble i 1838 then (bif Nat.ble i 1836 then .alpha [0] [0, 2, 3, 5, 11, 13]
 else (bif Nat.ble i 1837 then .alpha [0] [0, 2, 3, 5, 12, 13]
 else .alpha [0] [0, 2, 3, 6, 11, 12]))
 else (bif Nat.ble i 1839 then .alpha [0] [0, 2, 3, 6, 11, 13]
 else (bif Nat.ble i 1840 then .alpha [0] [0, 2, 3, 6, 11, 14]
 else .alpha [0] [0, 2, 3, 6, 12, 13])))
 else (bif Nat.ble i 1844 then (bif Nat.ble i 1842 then .alpha [0] [0, 2, 3, 6, 13, 14]
 else (bif Nat.ble i 1843 then .alpha [0] [0, 2, 3, 7, 11, 12]
 else .alpha [0] [0, 2, 3, 7, 11, 13]))
 else (bif Nat.ble i 1845 then .alpha [0] [0, 2, 3, 7, 12, 13]
 else (bif Nat.ble i 1846 then .alpha [0] [0, 2, 3, 7, 13, 14]
 else .alpha [0] [0, 2, 3, 8, 11, 12])))))
 else (bif Nat.ble i 1859 then (bif Nat.ble i 1853 then (bif Nat.ble i 1850 then (bif Nat.ble i 1848 then .alpha [0] [0, 2, 3, 8, 11, 13]
 else (bif Nat.ble i 1849 then .alpha [0] [0, 2, 3, 8, 11, 14]
 else .alpha [0] [0, 2, 3, 8, 12, 13]))
 else (bif Nat.ble i 1851 then .alpha [0] [0, 2, 3, 9, 11, 12]
 else (bif Nat.ble i 1852 then .alpha [0] [0, 2, 3, 9, 11, 13]
 else .alpha [0] [0, 2, 3, 9, 11, 14])))
 else (bif Nat.ble i 1856 then (bif Nat.ble i 1854 then .alpha [0] [0, 2, 3, 9, 12, 13]
 else (bif Nat.ble i 1855 then .alpha [0] [0, 2, 3, 9, 13, 14]
 else .alpha [0] [0, 2, 3, 10, 11, 12]))
 else (bif Nat.ble i 1857 then .alpha [0] [0, 2, 3, 10, 11, 13]
 else (bif Nat.ble i 1858 then .alpha [0] [0, 2, 3, 10, 12, 13]
 else .alpha [0] [0, 2, 3, 10, 12, 14]))))
 else (bif Nat.ble i 1865 then (bif Nat.ble i 1862 then (bif Nat.ble i 1860 then .alpha [0] [0, 2, 3, 10, 13, 14]
 else (bif Nat.ble i 1861 then .alpha [0] [0, 2, 3, 11, 12, 13]
 else .alpha [0] [0, 2, 3, 11, 12, 14]))
 else (bif Nat.ble i 1863 then .alpha [0] [0, 2, 3, 11, 13, 14]
 else (bif Nat.ble i 1864 then .alpha [0] [0, 2, 4, 5, 11, 12]
 else .alpha [0] [0, 2, 4, 5, 11, 13])))
 else (bif Nat.ble i 1868 then (bif Nat.ble i 1866 then .alpha [0] [0, 2, 4, 5, 12, 13]
 else (bif Nat.ble i 1867 then .alpha [0] [0, 2, 4, 5, 13, 14]
 else .alpha [0] [0, 2, 4, 6, 11, 12]))
 else (bif Nat.ble i 1869 then .alpha [0] [0, 2, 4, 6, 11, 13]
 else (bif Nat.ble i 1870 then .alpha [0] [0, 2, 4, 6, 12, 13]
 else .alpha [0] [0, 2, 4, 6, 12, 14]))))))

private def why1872 (i : Nat) : Reason :=
 (bif Nat.ble i 1895 then (bif Nat.ble i 1883 then (bif Nat.ble i 1877 then (bif Nat.ble i 1874 then (bif Nat.ble i 1872 then .alpha [0] [0, 2, 4, 7, 11, 12]
 else (bif Nat.ble i 1873 then .alpha [0] [0, 2, 4, 7, 11, 13]
 else .alpha [0] [0, 2, 4, 7, 11, 14]))
 else (bif Nat.ble i 1875 then .alpha [0] [0, 2, 4, 7, 12, 13]
 else (bif Nat.ble i 1876 then .alpha [0] [0, 2, 4, 7, 12, 14]
 else .alpha [0] [0, 2, 4, 7, 13, 14])))
 else (bif Nat.ble i 1880 then (bif Nat.ble i 1878 then .alpha [0] [0, 2, 4, 8, 11, 12]
 else (bif Nat.ble i 1879 then .alpha [0] [0, 2, 4, 8, 11, 13]
 else .alpha [0] [0, 2, 4, 8, 11, 14]))
 else (bif Nat.ble i 1881 then .alpha [0] [0, 2, 4, 8, 12, 13]
 else (bif Nat.ble i 1882 then .alpha [0] [0, 2, 4, 8, 12, 14]
 else .alpha [0] [0, 2, 4, 8, 13, 14]))))
 else (bif Nat.ble i 1889 then (bif Nat.ble i 1886 then (bif Nat.ble i 1884 then .alpha [0] [0, 2, 4, 9, 11, 12]
 else (bif Nat.ble i 1885 then .alpha [0] [0, 2, 4, 9, 11, 13]
 else .alpha [0] [0, 2, 4, 9, 11, 14]))
 else (bif Nat.ble i 1887 then .alpha [0] [0, 2, 4, 9, 12, 13]
 else (bif Nat.ble i 1888 then .alpha [0] [0, 2, 4, 9, 12, 14]
 else .alpha [0] [0, 2, 4, 9, 13, 14])))
 else (bif Nat.ble i 1892 then (bif Nat.ble i 1890 then .alpha [0] [0, 2, 4, 10, 11, 12]
 else (bif Nat.ble i 1891 then .alpha [0] [0, 2, 4, 10, 11, 13]
 else .alpha [0] [0, 2, 4, 10, 12, 13]))
 else (bif Nat.ble i 1893 then .alpha [0] [0, 2, 4, 10, 12, 14]
 else (bif Nat.ble i 1894 then .alpha [0] [0, 2, 4, 10, 13, 14]
 else .alpha [0] [0, 2, 4, 11, 12, 13])))))
 else (bif Nat.ble i 1907 then (bif Nat.ble i 1901 then (bif Nat.ble i 1898 then (bif Nat.ble i 1896 then .alpha [0] [0, 2, 4, 11, 12, 14]
 else (bif Nat.ble i 1897 then .alpha [0] [0, 2, 4, 11, 13, 14]
 else .alpha [0] [0, 2, 5, 6, 11, 13]))
 else (bif Nat.ble i 1899 then .alpha [0] [0, 2, 5, 6, 12, 13]
 else (bif Nat.ble i 1900 then .alpha [0] [0, 2, 5, 6, 13, 14]
 else .alpha [0] [0, 2, 5, 7, 11, 12])))
 else (bif Nat.ble i 1904 then (bif Nat.ble i 1902 then .alpha [0] [0, 2, 5, 7, 11, 13]
 else (bif Nat.ble i 1903 then .alpha [0] [0, 2, 5, 7, 12, 13]
 else .alpha [0] [0, 2, 5, 8, 11, 12]))
 else (bif Nat.ble i 1905 then .alpha [0] [0, 2, 5, 8, 11, 13]
 else (bif Nat.ble i 1906 then .alpha [0] [0, 2, 5, 8, 11, 14]
 else .alpha [0] [0, 2, 5, 8, 12, 13]))))
 else (bif Nat.ble i 1913 then (bif Nat.ble i 1910 then (bif Nat.ble i 1908 then .alpha [0] [0, 2, 5, 8, 12, 14]
 else (bif Nat.ble i 1909 then .alpha [0] [0, 2, 5, 8, 13, 14]
 else .alpha [0] [0, 2, 5, 9, 11, 12]))
 else (bif Nat.ble i 1911 then .alpha [0] [0, 2, 5, 9, 11, 13]
 else (bif Nat.ble i 1912 then .alpha [0] [0, 2, 5, 9, 12, 13]
 else .alpha [0] [0, 2, 5, 9, 13, 14])))
 else (bif Nat.ble i 1916 then (bif Nat.ble i 1914 then .alpha [0] [0, 2, 5, 10, 11, 12]
 else (bif Nat.ble i 1915 then .alpha [0] [0, 2, 5, 10, 11, 13]
 else .alpha [0] [0, 2, 5, 10, 12, 13]))
 else (bif Nat.ble i 1917 then .alpha [0] [0, 2, 5, 10, 12, 14]
 else (bif Nat.ble i 1918 then .alpha [0] [0, 2, 5, 10, 13, 14]
 else .alpha [0] [0, 2, 5, 11, 12, 13]))))))

private def why1920 (i : Nat) : Reason :=
 (bif Nat.ble i 1943 then (bif Nat.ble i 1931 then (bif Nat.ble i 1925 then (bif Nat.ble i 1922 then (bif Nat.ble i 1920 then .alpha [0] [0, 2, 5, 11, 12, 14]
 else (bif Nat.ble i 1921 then .alpha [0] [0, 2, 6, 7, 11, 12]
 else .alpha [0] [0, 2, 6, 7, 11, 13]))
 else (bif Nat.ble i 1923 then .alpha [0] [0, 2, 6, 7, 11, 14]
 else (bif Nat.ble i 1924 then .alpha [0] [0, 2, 6, 7, 12, 13]
 else .alpha [0] [0, 2, 6, 7, 13, 14])))
 else (bif Nat.ble i 1928 then (bif Nat.ble i 1926 then .alpha [0] [0, 2, 6, 8, 11, 12]
 else (bif Nat.ble i 1927 then .alpha [0] [0, 2, 6, 8, 11, 13]
 else .alpha [0] [0, 2, 6, 8, 12, 13]))
 else (bif Nat.ble i 1929 then .alpha [0] [0, 2, 6, 8, 13, 14]
 else (bif Nat.ble i 1930 then .alpha [0] [0, 2, 6, 9, 11, 12]
 else .alpha [0] [0, 2, 6, 9, 11, 13]))))
 else (bif Nat.ble i 1937 then (bif Nat.ble i 1934 then (bif Nat.ble i 1932 then .alpha [0] [0, 2, 6, 9, 12, 13]
 else (bif Nat.ble i 1933 then .alpha [0] [0, 2, 6, 9, 13, 14]
 else .alpha [0] [0, 2, 6, 10, 11, 12]))
 else (bif Nat.ble i 1935 then .alpha [0] [0, 2, 6, 10, 11, 13]
 else (bif Nat.ble i 1936 then .alpha [0] [0, 2, 6, 10, 12, 13]
 else .alpha [0] [0, 2, 6, 11, 12, 13])))
 else (bif Nat.ble i 1940 then (bif Nat.ble i 1938 then .alpha [0] [0, 2, 6, 11, 12, 14]
 else (bif Nat.ble i 1939 then .alpha [0] [0, 2, 6, 11, 13, 14]
 else .alpha [0] [0, 2, 6, 12, 13, 14]))
 else (bif Nat.ble i 1941 then .alpha [0] [0, 2, 7, 8, 11, 12]
 else (bif Nat.ble i 1942 then .alpha [0] [0, 2, 7, 8, 11, 13]
 else .alpha [0] [0, 2, 7, 8, 12, 13])))))
 else (bif Nat.ble i 1955 then (bif Nat.ble i 1949 then (bif Nat.ble i 1946 then (bif Nat.ble i 1944 then .alpha [0] [0, 2, 7, 8, 12, 14]
 else (bif Nat.ble i 1945 then .alpha [0] [0, 2, 7, 8, 13, 14]
 else .alpha [0] [0, 2, 7, 9, 11, 12]))
 else (bif Nat.ble i 1947 then .alpha [0] [0, 2, 7, 9, 11, 13]
 else (bif Nat.ble i 1948 then .alpha [0] [0, 2, 7, 9, 12, 13]
 else .alpha [0] [0, 2, 7, 10, 11, 12])))
 else (bif Nat.ble i 1952 then (bif Nat.ble i 1950 then .alpha [0] [0, 2, 7, 10, 11, 13]
 else (bif Nat.ble i 1951 then .alpha [0] [0, 2, 7, 10, 12, 13]
 else .alpha [0] [0, 2, 7, 11, 12, 13]))
 else (bif Nat.ble i 1953 then .alpha [0] [0, 2, 7, 11, 12, 14]
 else (bif Nat.ble i 1954 then .alpha [0] [0, 2, 7, 11, 13, 14]
 else .alpha [0] [0, 2, 8, 9, 11, 12]))))
 else (bif Nat.ble i 1961 then (bif Nat.ble i 1958 then (bif Nat.ble i 1956 then .alpha [0] [0, 2, 8, 9, 11, 13]
 else (bif Nat.ble i 1957 then .alpha [0] [0, 2, 8, 9, 11, 14]
 else .alpha [0] [0, 2, 8, 9, 12, 13]))
 else (bif Nat.ble i 1959 then .alpha [0] [0, 2, 8, 10, 11, 13]
 else (bif Nat.ble i 1960 then .alpha [0] [0, 2, 8, 11, 12, 13]
 else .alpha [0] [0, 2, 8, 11, 12, 14])))
 else (bif Nat.ble i 1964 then (bif Nat.ble i 1962 then .alpha [0] [0, 2, 8, 11, 13, 14]
 else (bif Nat.ble i 1963 then .alpha [0] [0, 2, 8, 12, 13, 14]
 else .alpha [0] [0, 2, 9, 10, 11, 13]))
 else (bif Nat.ble i 1965 then .alpha [0] [0, 2, 9, 10, 12, 13]
 else (bif Nat.ble i 1966 then .alpha [0] [0, 2, 9, 11, 12, 13]
 else .alpha [0] [0, 2, 9, 11, 12, 14]))))))

private def why1968 (i : Nat) : Reason :=
 (bif Nat.ble i 1991 then (bif Nat.ble i 1979 then (bif Nat.ble i 1973 then (bif Nat.ble i 1970 then (bif Nat.ble i 1968 then .alpha [0] [0, 2, 9, 11, 13, 14]
 else (bif Nat.ble i 1969 then .alpha [0] [0, 2, 9, 12, 13, 14]
 else .alpha [0] [0, 2, 10, 11, 12, 13]))
 else (bif Nat.ble i 1971 then .alpha [0] [0, 2, 10, 11, 12, 14]
 else (bif Nat.ble i 1972 then .alpha [0] [0, 2, 10, 11, 13, 14]
 else .alpha [0] [0, 2, 11, 12, 13, 14])))
 else (bif Nat.ble i 1976 then (bif Nat.ble i 1974 then .alpha [0] [0, 3, 4, 5, 11, 13]
 else (bif Nat.ble i 1975 then .alpha [0] [0, 3, 4, 5, 12, 13]
 else .alpha [0] [0, 3, 4, 5, 13, 14]))
 else (bif Nat.ble i 1977 then .alpha [0] [0, 3, 4, 6, 11, 12]
 else (bif Nat.ble i 1978 then .alpha [0] [0, 3, 4, 6, 11, 13]
 else .alpha [0] [0, 3, 4, 6, 11, 14]))))
 else (bif Nat.ble i 1985 then (bif Nat.ble i 1982 then (bif Nat.ble i 1980 then .alpha [0] [0, 3, 4, 6, 12, 13]
 else (bif Nat.ble i 1981 then .alpha [0] [0, 3, 4, 7, 11, 13]
 else .alpha [0] [0, 3, 4, 7, 12, 13]))
 else (bif Nat.ble i 1983 then .alpha [0] [0, 3, 4, 7, 12, 14]
 else (bif Nat.ble i 1984 then .alpha [0] [0, 3, 4, 8, 11, 12]
 else .alpha [0] [0, 3, 4, 8, 11, 13])))
 else (bif Nat.ble i 1988 then (bif Nat.ble i 1986 then .alpha [0] [0, 3, 4, 8, 12, 13]
 else (bif Nat.ble i 1987 then .alpha [0] [0, 3, 4, 9, 11, 12]
 else .alpha [0] [0, 3, 4, 9, 11, 13]))
 else (bif Nat.ble i 1989 then .alpha [0] [0, 3, 4, 9, 12, 13]
 else (bif Nat.ble i 1990 then .alpha [0] [0, 3, 4, 9, 12, 14]
 else .alpha [0] [0, 3, 4, 9, 13, 14])))))
 else (bif Nat.ble i 2003 then (bif Nat.ble i 1997 then (bif Nat.ble i 1994 then (bif Nat.ble i 1992 then .alpha [0] [0, 3, 4, 10, 11, 13]
 else (bif Nat.ble i 1993 then .alpha [0] [0, 3, 4, 10, 12, 13]
 else .alpha [0] [0, 3, 4, 11, 12, 13]))
 else (bif Nat.ble i 1995 then .alpha [0] [0, 3, 4, 12, 13, 14]
 else (bif Nat.ble i 1996 then .alpha [0] [0, 3, 5, 6, 11, 12]
 else .alpha [0] [0, 3, 5, 6, 11, 13])))
 else (bif Nat.ble i 2000 then (bif Nat.ble i 1998 then .alpha [0] [0, 3, 5, 6, 11, 14]
 else (bif Nat.ble i 1999 then .alpha [0] [0, 3, 5, 6, 12, 13]
 else .alpha [0] [0, 3, 5, 6, 13, 14]))
 else (bif Nat.ble i 2001 then .alpha [0] [0, 3, 5, 7, 11, 12]
 else (bif Nat.ble i 2002 then .alpha [0] [0, 3, 5, 7, 11, 13]
 else .alpha [0] [0, 3, 5, 7, 11, 14]))))
 else (bif Nat.ble i 2009 then (bif Nat.ble i 2006 then (bif Nat.ble i 2004 then .alpha [0] [0, 3, 5, 7, 12, 13]
 else (bif Nat.ble i 2005 then .alpha [0] [0, 3, 5, 7, 12, 14]
 else .alpha [0] [0, 3, 5, 8, 11, 12]))
 else (bif Nat.ble i 2007 then .alpha [0] [0, 3, 5, 8, 11, 13]
 else (bif Nat.ble i 2008 then .alpha [0] [0, 3, 5, 8, 11, 14]
 else .alpha [0] [0, 3, 5, 8, 12, 13])))
 else (bif Nat.ble i 2012 then (bif Nat.ble i 2010 then .alpha [0] [0, 3, 5, 8, 12, 14]
 else (bif Nat.ble i 2011 then .alpha [0] [0, 3, 5, 8, 13, 14]
 else .alpha [0] [0, 3, 5, 9, 11, 12]))
 else (bif Nat.ble i 2013 then .alpha [0] [0, 3, 5, 9, 11, 13]
 else (bif Nat.ble i 2014 then .alpha [0] [0, 3, 5, 9, 11, 14]
 else .alpha [0] [0, 3, 5, 9, 12, 13]))))))

private def why2016 (i : Nat) : Reason :=
 (bif Nat.ble i 2031 then (bif Nat.ble i 2023 then (bif Nat.ble i 2019 then (bif Nat.ble i 2017 then (bif Nat.ble i 2016 then .alpha [0] [0, 3, 5, 9, 12, 14]
 else .alpha [0] [0, 3, 5, 10, 11, 13])
 else (bif Nat.ble i 2018 then .alpha [0] [0, 3, 5, 10, 11, 14]
 else .alpha [0] [0, 3, 5, 10, 12, 13]))
 else (bif Nat.ble i 2021 then (bif Nat.ble i 2020 then .alpha [0] [0, 3, 5, 10, 12, 14]
 else .alpha [0] [0, 3, 5, 11, 12, 13])
 else (bif Nat.ble i 2022 then .alpha [0] [0, 3, 5, 11, 12, 14]
 else .alpha [0] [0, 3, 5, 11, 13, 14])))
 else (bif Nat.ble i 2027 then (bif Nat.ble i 2025 then (bif Nat.ble i 2024 then .alpha [0] [0, 3, 6, 7, 11, 12]
 else .alpha [0] [0, 3, 6, 7, 11, 13])
 else (bif Nat.ble i 2026 then .alpha [0] [0, 3, 6, 7, 11, 14]
 else .alpha [0] [0, 3, 6, 7, 12, 13]))
 else (bif Nat.ble i 2029 then (bif Nat.ble i 2028 then .alpha [0] [0, 3, 6, 7, 12, 14]
 else .alpha [0] [0, 3, 6, 7, 13, 14])
 else (bif Nat.ble i 2030 then .alpha [0] [0, 3, 6, 8, 11, 12]
 else .alpha [0] [0, 3, 6, 8, 11, 13]))))
 else (bif Nat.ble i 2039 then (bif Nat.ble i 2035 then (bif Nat.ble i 2033 then (bif Nat.ble i 2032 then .alpha [0] [0, 3, 6, 8, 11, 14]
 else .alpha [0] [0, 3, 6, 8, 12, 13])
 else (bif Nat.ble i 2034 then .alpha [0] [0, 3, 6, 9, 11, 12]
 else .alpha [0] [0, 3, 6, 9, 11, 13]))
 else (bif Nat.ble i 2037 then (bif Nat.ble i 2036 then .alpha [0] [0, 3, 6, 9, 11, 14]
 else .alpha [0] [0, 3, 6, 9, 12, 13])
 else (bif Nat.ble i 2038 then .alpha [0] [0, 3, 6, 9, 13, 14]
 else .alpha [0] [0, 3, 6, 10, 11, 12])))
 else (bif Nat.ble i 2043 then (bif Nat.ble i 2041 then (bif Nat.ble i 2040 then .alpha [0] [0, 3, 6, 10, 11, 13]
 else .alpha [0] [0, 3, 6, 10, 12, 13])
 else (bif Nat.ble i 2042 then .alpha [0] [0, 3, 6, 11, 12, 13]
 else .alpha [0] [0, 3, 6, 11, 12, 14]))
 else (bif Nat.ble i 2045 then (bif Nat.ble i 2044 then .alpha [0] [0, 3, 6, 11, 13, 14]
 else .alpha [0] [0, 3, 7, 8, 11, 12])
 else (bif Nat.ble i 2046 then .alpha [0] [0, 3, 7, 8, 11, 13]
 else .alpha [0] [0, 3, 7, 8, 12, 13])))))

private def why (i : Nat) : Reason :=
 (bif Nat.ble i 1007 then (bif Nat.ble i 479 then (bif Nat.ble i 239 then (bif Nat.ble i 95 then (bif Nat.ble i 47 then why0 i
 else why48 i)
 else (bif Nat.ble i 143 then why96 i
 else (bif Nat.ble i 191 then why144 i
 else why192 i)))
 else (bif Nat.ble i 335 then (bif Nat.ble i 287 then why240 i
 else why288 i)
 else (bif Nat.ble i 383 then why336 i
 else (bif Nat.ble i 431 then why384 i
 else why432 i))))
 else (bif Nat.ble i 719 then (bif Nat.ble i 575 then (bif Nat.ble i 527 then why480 i
 else why528 i)
 else (bif Nat.ble i 623 then why576 i
 else (bif Nat.ble i 671 then why624 i
 else why672 i)))
 else (bif Nat.ble i 863 then (bif Nat.ble i 767 then why720 i
 else (bif Nat.ble i 815 then why768 i
 else why816 i))
 else (bif Nat.ble i 911 then why864 i
 else (bif Nat.ble i 959 then why912 i
 else why960 i)))))
 else (bif Nat.ble i 1535 then (bif Nat.ble i 1247 then (bif Nat.ble i 1103 then (bif Nat.ble i 1055 then why1008 i
 else why1056 i)
 else (bif Nat.ble i 1151 then why1104 i
 else (bif Nat.ble i 1199 then why1152 i
 else why1200 i)))
 else (bif Nat.ble i 1391 then (bif Nat.ble i 1295 then why1248 i
 else (bif Nat.ble i 1343 then why1296 i
 else why1344 i))
 else (bif Nat.ble i 1439 then why1392 i
 else (bif Nat.ble i 1487 then why1440 i
 else why1488 i))))
 else (bif Nat.ble i 1775 then (bif Nat.ble i 1631 then (bif Nat.ble i 1583 then why1536 i
 else why1584 i)
 else (bif Nat.ble i 1679 then why1632 i
 else (bif Nat.ble i 1727 then why1680 i
 else why1728 i)))
 else (bif Nat.ble i 1919 then (bif Nat.ble i 1823 then why1776 i
 else (bif Nat.ble i 1871 then why1824 i
 else why1872 i))
 else (bif Nat.ble i 1967 then why1920 i
 else (bif Nat.ble i 2015 then why1968 i
 else why2016 i))))))

private def step (i : Nat) : Bool := legal (fact i) (why i)
private theorem stepOk0 : interval step 0 32 = true := by decide +kernel
private theorem stepOk32 : interval step 32 64 = true := by decide +kernel
private theorem stepOk64 : interval step 64 96 = true := by decide +kernel
private theorem stepOk96 : interval step 96 128 = true := by decide +kernel
private theorem stepOk128 : interval step 128 160 = true := by decide +kernel
private theorem stepOk160 : interval step 160 192 = true := by decide +kernel
private theorem stepOk192 : interval step 192 224 = true := by decide +kernel
private theorem stepOk224 : interval step 224 256 = true := by decide +kernel
private theorem stepOk256 : interval step 256 288 = true := by decide +kernel
private theorem stepOk288 : interval step 288 320 = true := by decide +kernel
private theorem stepOk320 : interval step 320 352 = true := by decide +kernel
private theorem stepOk352 : interval step 352 384 = true := by decide +kernel
private theorem stepOk384 : interval step 384 416 = true := by decide +kernel
private theorem stepOk416 : interval step 416 448 = true := by decide +kernel
private theorem stepOk448 : interval step 448 480 = true := by decide +kernel
private theorem stepOk480 : interval step 480 512 = true := by decide +kernel
private theorem stepOk512 : interval step 512 544 = true := by decide +kernel
private theorem stepOk544 : interval step 544 576 = true := by decide +kernel
private theorem stepOk576 : interval step 576 608 = true := by decide +kernel
private theorem stepOk608 : interval step 608 640 = true := by decide +kernel
private theorem stepOk640 : interval step 640 672 = true := by decide +kernel
private theorem stepOk672 : interval step 672 704 = true := by decide +kernel
private theorem stepOk704 : interval step 704 736 = true := by decide +kernel
private theorem stepOk736 : interval step 736 768 = true := by decide +kernel
private theorem stepOk768 : interval step 768 800 = true := by decide +kernel
private theorem stepOk800 : interval step 800 832 = true := by decide +kernel
private theorem stepOk832 : interval step 832 864 = true := by decide +kernel
private theorem stepOk864 : interval step 864 896 = true := by decide +kernel
private theorem stepOk896 : interval step 896 928 = true := by decide +kernel
private theorem stepOk928 : interval step 928 960 = true := by decide +kernel
private theorem stepOk960 : interval step 960 992 = true := by decide +kernel
private theorem stepOk992 : interval step 992 1024 = true := by decide +kernel
private theorem stepOk1024 : interval step 1024 1056 = true := by decide +kernel
private theorem stepOk1056 : interval step 1056 1088 = true := by decide +kernel
private theorem stepOk1088 : interval step 1088 1120 = true := by decide +kernel
private theorem stepOk1120 : interval step 1120 1152 = true := by decide +kernel
private theorem stepOk1152 : interval step 1152 1184 = true := by decide +kernel
private theorem stepOk1184 : interval step 1184 1216 = true := by decide +kernel
private theorem stepOk1216 : interval step 1216 1248 = true := by decide +kernel
private theorem stepOk1248 : interval step 1248 1280 = true := by decide +kernel
private theorem stepOk1280 : interval step 1280 1312 = true := by decide +kernel
private theorem stepOk1312 : interval step 1312 1344 = true := by decide +kernel
private theorem stepOk1344 : interval step 1344 1376 = true := by decide +kernel
private theorem stepOk1376 : interval step 1376 1408 = true := by decide +kernel
private theorem stepOk1408 : interval step 1408 1440 = true := by decide +kernel
private theorem stepOk1440 : interval step 1440 1472 = true := by decide +kernel
private theorem stepOk1472 : interval step 1472 1504 = true := by decide +kernel
private theorem stepOk1504 : interval step 1504 1536 = true := by decide +kernel
private theorem stepOk1536 : interval step 1536 1568 = true := by decide +kernel
private theorem stepOk1568 : interval step 1568 1600 = true := by decide +kernel
private theorem stepOk1600 : interval step 1600 1632 = true := by decide +kernel
private theorem stepOk1632 : interval step 1632 1664 = true := by decide +kernel
private theorem stepOk1664 : interval step 1664 1696 = true := by decide +kernel
private theorem stepOk1696 : interval step 1696 1728 = true := by decide +kernel
private theorem stepOk1728 : interval step 1728 1760 = true := by decide +kernel
private theorem stepOk1760 : interval step 1760 1792 = true := by decide +kernel
private theorem stepOk1792 : interval step 1792 1824 = true := by decide +kernel
private theorem stepOk1824 : interval step 1824 1856 = true := by decide +kernel
private theorem stepOk1856 : interval step 1856 1888 = true := by decide +kernel
private theorem stepOk1888 : interval step 1888 1920 = true := by decide +kernel
private theorem stepOk1920 : interval step 1920 1952 = true := by decide +kernel
private theorem stepOk1952 : interval step 1952 1984 = true := by decide +kernel
private theorem stepOk1984 : interval step 1984 2016 = true := by decide +kernel
private theorem stepOk2016 : interval step 2016 2048 = true := by decide +kernel
private theorem stepAll : interval step 0 2048 = true :=
  (intervals (intervals (intervals (intervals (intervals (intervals stepOk0 stepOk32) (intervals stepOk64 stepOk96)) (intervals (intervals stepOk128 stepOk160) (intervals stepOk192 stepOk224))) (intervals (intervals (intervals stepOk256 stepOk288) (intervals stepOk320 stepOk352)) (intervals (intervals stepOk384 stepOk416) (intervals stepOk448 stepOk480)))) (intervals (intervals (intervals (intervals stepOk512 stepOk544) (intervals stepOk576 stepOk608)) (intervals (intervals stepOk640 stepOk672) (intervals stepOk704 stepOk736))) (intervals (intervals (intervals stepOk768 stepOk800) (intervals stepOk832 stepOk864)) (intervals (intervals stepOk896 stepOk928) (intervals stepOk960 stepOk992))))) (intervals (intervals (intervals (intervals (intervals stepOk1024 stepOk1056) (intervals stepOk1088 stepOk1120)) (intervals (intervals stepOk1152 stepOk1184) (intervals stepOk1216 stepOk1248))) (intervals (intervals (intervals stepOk1280 stepOk1312) (intervals stepOk1344 stepOk1376)) (intervals (intervals stepOk1408 stepOk1440) (intervals stepOk1472 stepOk1504)))) (intervals (intervals (intervals (intervals stepOk1536 stepOk1568) (intervals stepOk1600 stepOk1632)) (intervals (intervals stepOk1664 stepOk1696) (intervals stepOk1728 stepOk1760))) (intervals (intervals (intervals stepOk1792 stepOk1824) (intervals stepOk1856 stepOk1888)) (intervals (intervals stepOk1920 stepOk1952) (intervals stepOk1984 stepOk2016))))))

theorem valid {p : Nat → Bool} (d : Model p)
    (prior : ∀ i, i < 0 → Holds (fun v => p v = true) (fact i)) :
    ∀ i, i < 2048 → Holds (fun v => p v = true) (fact i) := by
  intro i hi
  by_cases early : i < 0
  · exact prior i early
  exact d.sound (List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega)))

end Erdos151.Order67.Master.Priv.Pair.Data.Input0
