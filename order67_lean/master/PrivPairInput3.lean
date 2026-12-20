import order67_lean.master.PrivPairCheck
import order67_lean.master.PrivPairData

/-! Graph constraints justifying clauses 6144 to 8191. -/
namespace Erdos151.Order67.Master.Priv.Pair.Data.Input3
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def why0 (i : Nat) : Reason :=
 (bif Nat.ble i 6167 then (bif Nat.ble i 6155 then (bif Nat.ble i 6149 then (bif Nat.ble i 6146 then (bif Nat.ble i 6144 then .alpha [0, 1] [5, 6, 10, 11, 13, 16, 18]
 else (bif Nat.ble i 6145 then .alpha [0, 1] [5, 6, 10, 12, 13, 16, 17]
 else .alpha [0, 1] [5, 6, 10, 12, 14, 16, 17]))
 else (bif Nat.ble i 6147 then .alpha [0, 1] [5, 6, 10, 13, 14, 16, 18]
 else (bif Nat.ble i 6148 then .alpha [0, 1] [5, 7, 10, 11, 13, 16, 18]
 else .alpha [0, 1] [5, 7, 10, 12, 13, 16, 17])))
 else (bif Nat.ble i 6152 then (bif Nat.ble i 6150 then .alpha [0, 1] [5, 7, 10, 12, 14, 17, 18]
 else (bif Nat.ble i 6151 then .alpha [0, 1] [5, 7, 10, 13, 14, 16, 18]
 else .alpha [0, 1] [5, 7, 10, 13, 14, 17, 18]))
 else (bif Nat.ble i 6153 then .alpha [0, 1] [5, 8, 9, 12, 14, 17, 18]
 else (bif Nat.ble i 6154 then .alpha [0, 1] [5, 8, 9, 13, 14, 16, 18]
 else .alpha [0, 1] [5, 8, 10, 12, 13, 16, 17]))))
 else (bif Nat.ble i 6161 then (bif Nat.ble i 6158 then (bif Nat.ble i 6156 then .alpha [0, 1] [5, 8, 10, 12, 14, 16, 17]
 else (bif Nat.ble i 6157 then .alpha [0, 1] [5, 8, 10, 13, 14, 16, 17]
 else .alpha [0, 1] [5, 8, 10, 13, 14, 17, 18]))
 else (bif Nat.ble i 6159 then .alpha [0, 1] [5, 8, 12, 13, 14, 17, 18]
 else (bif Nat.ble i 6160 then .alpha [0, 1] [5, 8, 13, 14, 16, 17, 18]
 else .alpha [0, 1] [5, 9, 10, 12, 14, 15, 16])))
 else (bif Nat.ble i 6164 then (bif Nat.ble i 6162 then .alpha [0, 1] [5, 9, 10, 12, 14, 16, 18]
 else (bif Nat.ble i 6163 then .alpha [0, 1] [5, 9, 10, 12, 14, 17, 18]
 else .alpha [0, 1] [5, 9, 10, 13, 14, 17, 18]))
 else (bif Nat.ble i 6165 then .alpha [0, 1] [5, 9, 12, 13, 14, 16, 18]
 else (bif Nat.ble i 6166 then .alpha [0, 1] [5, 9, 12, 13, 14, 17, 18]
 else .alpha [0, 1] [5, 10, 12, 13, 14, 17, 18])))))
 else (bif Nat.ble i 6179 then (bif Nat.ble i 6173 then (bif Nat.ble i 6170 then (bif Nat.ble i 6168 then .alpha [0, 1] [6, 7, 9, 13, 14, 15, 18]
 else (bif Nat.ble i 6169 then .alpha [0, 1] [6, 7, 9, 13, 14, 17, 18]
 else .alpha [0, 1] [6, 7, 12, 13, 14, 17, 18]))
 else (bif Nat.ble i 6171 then .alpha [0, 1] [6, 7, 13, 14, 16, 17, 18]
 else (bif Nat.ble i 6172 then .alpha [0, 1] [6, 8, 9, 11, 13, 16, 18]
 else .alpha [0, 1] [6, 8, 9, 11, 14, 16, 18])))
 else (bif Nat.ble i 6176 then (bif Nat.ble i 6174 then .alpha [0, 1] [6, 8, 9, 12, 14, 15, 18]
 else (bif Nat.ble i 6175 then .alpha [0, 1] [6, 8, 9, 13, 14, 16, 18]
 else .alpha [0, 1] [6, 8, 9, 13, 14, 17, 18]))
 else (bif Nat.ble i 6177 then .alpha [0, 1] [6, 8, 10, 12, 13, 16, 17]
 else (bif Nat.ble i 6178 then .alpha [0, 1] [6, 8, 10, 12, 13, 17, 18]
 else .alpha [0, 1] [6, 8, 10, 13, 14, 17, 18]))))
 else (bif Nat.ble i 6185 then (bif Nat.ble i 6182 then (bif Nat.ble i 6180 then .alpha [0, 1] [6, 8, 11, 14, 15, 16, 18]
 else (bif Nat.ble i 6181 then .alpha [0, 1] [6, 8, 12, 13, 14, 17, 18]
 else .alpha [0, 1] [6, 8, 13, 14, 16, 17, 18]))
 else (bif Nat.ble i 6183 then .alpha [0, 1] [6, 9, 10, 13, 14, 17, 18]
 else (bif Nat.ble i 6184 then .alpha [0, 1] [6, 9, 12, 13, 14, 17, 18]
 else .alpha [0, 1] [6, 9, 12, 14, 15, 17, 18])))
 else (bif Nat.ble i 6188 then (bif Nat.ble i 6186 then .alpha [0, 1] [6, 9, 13, 14, 16, 17, 18]
 else (bif Nat.ble i 6187 then .alpha [0, 1] [6, 10, 13, 14, 16, 17, 18]
 else .alpha [0, 1] [7, 8, 9, 11, 12, 17, 18]))
 else (bif Nat.ble i 6189 then .alpha [0, 1] [7, 8, 9, 13, 14, 16, 18]
 else (bif Nat.ble i 6190 then .alpha [0, 1] [7, 8, 10, 12, 14, 16, 18]
 else .alpha [0, 1] [7, 8, 10, 13, 14, 16, 17]))))))

private def why48 (i : Nat) : Reason :=
 (bif Nat.ble i 6215 then (bif Nat.ble i 6203 then (bif Nat.ble i 6197 then (bif Nat.ble i 6194 then (bif Nat.ble i 6192 then .alpha [0, 1] [7, 8, 12, 13, 14, 17, 18]
 else (bif Nat.ble i 6193 then .alpha [0, 1] [7, 8, 13, 14, 15, 17, 18]
 else .alpha [0, 1] [7, 8, 13, 14, 16, 17, 18]))
 else (bif Nat.ble i 6195 then .alpha [0, 1] [7, 9, 10, 12, 14, 16, 18]
 else (bif Nat.ble i 6196 then .alpha [0, 1] [7, 9, 10, 13, 14, 17, 18]
 else .alpha [0, 1] [7, 10, 12, 13, 14, 17, 18])))
 else (bif Nat.ble i 6200 then (bif Nat.ble i 6198 then .alpha [0, 1] [7, 10, 13, 14, 16, 17, 18]
 else (bif Nat.ble i 6199 then .alpha [0, 1] [8, 9, 11, 13, 14, 16, 18]
 else .alpha [0, 1] [8, 9, 12, 14, 15, 17, 18]))
 else (bif Nat.ble i 6201 then .alpha [0, 1] [8, 11, 12, 14, 15, 17, 18]
 else (bif Nat.ble i 6202 then .alpha [0, 1] [9, 10, 13, 14, 15, 17, 18]
 else .alpha [0, 1] [9, 12, 13, 14, 16, 17, 18]))))
 else (bif Nat.ble i 6209 then (bif Nat.ble i 6206 then (bif Nat.ble i 6204 then .alpha [0, 1] [10, 12, 13, 14, 16, 17, 18]
 else (bif Nat.ble i 6205 then .alpha [0, 2] [0, 1, 2, 11, 12, 19, 20]
 else .alpha [0, 2] [0, 1, 3, 11, 13, 19, 21]))
 else (bif Nat.ble i 6207 then .alpha [0, 2] [0, 1, 7, 11, 12, 19, 20]
 else (bif Nat.ble i 6208 then .alpha [0, 2] [0, 1, 8, 11, 12, 19, 20]
 else .alpha [0, 2] [0, 2, 4, 12, 14, 19, 20])))
 else (bif Nat.ble i 6212 then (bif Nat.ble i 6210 then .alpha [0, 2] [0, 2, 4, 12, 14, 19, 21]
 else (bif Nat.ble i 6211 then .alpha [0, 2] [0, 2, 6, 11, 14, 20, 21]
 else .alpha [0, 2] [0, 2, 8, 11, 13, 19, 20]))
 else (bif Nat.ble i 6213 then .alpha [0, 2] [0, 2, 9, 11, 12, 19, 20]
 else (bif Nat.ble i 6214 then .alpha [0, 2] [0, 3, 9, 11, 12, 19, 20]
 else .alpha [0, 2] [0, 3, 9, 12, 13, 20, 21])))))
 else (bif Nat.ble i 6227 then (bif Nat.ble i 6221 then (bif Nat.ble i 6218 then (bif Nat.ble i 6216 then .alpha [0, 2] [0, 3, 10, 11, 13, 19, 20]
 else (bif Nat.ble i 6217 then .alpha [0, 2] [0, 4, 6, 11, 13, 19, 20]
 else .alpha [0, 2] [0, 4, 6, 12, 13, 19, 20]))
 else (bif Nat.ble i 6219 then .alpha [0, 2] [0, 4, 10, 11, 12, 19, 20]
 else (bif Nat.ble i 6220 then .alpha [0, 2] [0, 4, 10, 11, 13, 19, 20]
 else .alpha [0, 2] [0, 4, 10, 12, 14, 19, 21])))
 else (bif Nat.ble i 6224 then (bif Nat.ble i 6222 then .alpha [0, 2] [0, 5, 6, 11, 13, 20, 21]
 else (bif Nat.ble i 6223 then .alpha [0, 2] [0, 5, 8, 12, 13, 19, 20]
 else .alpha [0, 2] [0, 5, 8, 12, 13, 20, 21]))
 else (bif Nat.ble i 6225 then .alpha [0, 2] [0, 5, 9, 11, 13, 19, 20]
 else (bif Nat.ble i 6226 then .alpha [0, 2] [0, 5, 9, 12, 13, 19, 20]
 else .alpha [0, 2] [0, 5, 9, 12, 13, 20, 21]))))
 else (bif Nat.ble i 6233 then (bif Nat.ble i 6230 then (bif Nat.ble i 6228 then .alpha [0, 2] [0, 5, 10, 11, 12, 19, 20]
 else (bif Nat.ble i 6229 then .alpha [0, 2] [0, 5, 10, 11, 13, 19, 20]
 else .alpha [0, 2] [0, 5, 10, 12, 13, 19, 20]))
 else (bif Nat.ble i 6231 then .alpha [0, 2] [0, 6, 7, 12, 13, 20, 21]
 else (bif Nat.ble i 6232 then .alpha [0, 2] [0, 6, 9, 12, 13, 19, 20]
 else .alpha [0, 2] [0, 7, 9, 12, 13, 19, 20])))
 else (bif Nat.ble i 6236 then (bif Nat.ble i 6234 then .alpha [0, 2] [0, 8, 9, 12, 13, 19, 20]
 else (bif Nat.ble i 6235 then .alpha [0, 2] [0, 9, 10, 11, 12, 19, 20]
 else .alpha [0, 2] [0, 9, 10, 11, 13, 19, 20]))
 else (bif Nat.ble i 6237 then .alpha [0, 2] [0, 9, 10, 11, 13, 21, 22]
 else (bif Nat.ble i 6238 then .alpha [0, 2] [0, 9, 10, 12, 13, 19, 20]
 else .alpha [0, 2] [0, 10, 12, 13, 14, 20, 21]))))))

private def why96 (i : Nat) : Reason :=
 (bif Nat.ble i 6263 then (bif Nat.ble i 6251 then (bif Nat.ble i 6245 then (bif Nat.ble i 6242 then (bif Nat.ble i 6240 then .alpha [0, 2] [1, 2, 4, 11, 14, 19, 21]
 else (bif Nat.ble i 6241 then .alpha [0, 2] [1, 2, 4, 12, 14, 19, 21]
 else .alpha [0, 2] [1, 2, 7, 11, 14, 19, 21]))
 else (bif Nat.ble i 6243 then .alpha [0, 2] [1, 2, 7, 11, 14, 21, 22]
 else (bif Nat.ble i 6244 then .alpha [0, 2] [1, 2, 8, 11, 14, 19, 21]
 else .alpha [0, 2] [1, 2, 8, 11, 14, 19, 22])))
 else (bif Nat.ble i 6248 then (bif Nat.ble i 6246 then .alpha [0, 2] [1, 2, 9, 11, 14, 19, 21]
 else (bif Nat.ble i 6247 then .alpha [0, 2] [1, 2, 9, 11, 14, 20, 21]
 else .alpha [0, 2] [1, 2, 9, 12, 14, 21, 22]))
 else (bif Nat.ble i 6249 then .alpha [0, 2] [1, 3, 5, 12, 14, 19, 21]
 else (bif Nat.ble i 6250 then .alpha [0, 2] [1, 3, 5, 12, 14, 19, 22]
 else .alpha [0, 2] [1, 3, 7, 11, 14, 21, 22]))))
 else (bif Nat.ble i 6257 then (bif Nat.ble i 6254 then (bif Nat.ble i 6252 then .alpha [0, 2] [1, 3, 7, 12, 14, 19, 22]
 else (bif Nat.ble i 6253 then .alpha [0, 2] [1, 3, 7, 12, 14, 20, 21]
 else .alpha [0, 2] [1, 3, 7, 12, 14, 21, 22]))
 else (bif Nat.ble i 6255 then .alpha [0, 2] [1, 3, 8, 12, 14, 21, 22]
 else (bif Nat.ble i 6256 then .alpha [0, 2] [1, 3, 9, 11, 14, 19, 21]
 else .alpha [0, 2] [1, 3, 9, 11, 14, 19, 22])))
 else (bif Nat.ble i 6260 then (bif Nat.ble i 6258 then .alpha [0, 2] [1, 3, 9, 12, 14, 19, 22]
 else (bif Nat.ble i 6259 then .alpha [0, 2] [1, 3, 9, 12, 14, 20, 21]
 else .alpha [0, 2] [1, 3, 9, 12, 14, 20, 22]))
 else (bif Nat.ble i 6261 then .alpha [0, 2] [1, 3, 9, 13, 14, 20, 21]
 else (bif Nat.ble i 6262 then .alpha [0, 2] [1, 3, 10, 11, 14, 19, 22]
 else .alpha [0, 2] [1, 3, 10, 12, 14, 20, 21])))))
 else (bif Nat.ble i 6275 then (bif Nat.ble i 6269 then (bif Nat.ble i 6266 then (bif Nat.ble i 6264 then .alpha [0, 2] [1, 3, 10, 13, 14, 20, 21]
 else (bif Nat.ble i 6265 then .alpha [0, 2] [1, 4, 8, 12, 14, 20, 21]
 else .alpha [0, 2] [1, 4, 9, 11, 14, 19, 21]))
 else (bif Nat.ble i 6267 then .alpha [0, 2] [1, 4, 10, 11, 14, 19, 21]
 else (bif Nat.ble i 6268 then .alpha [0, 2] [1, 4, 10, 11, 14, 19, 22]
 else .alpha [0, 2] [1, 4, 10, 12, 14, 20, 21])))
 else (bif Nat.ble i 6272 then (bif Nat.ble i 6270 then .alpha [0, 2] [1, 5, 6, 11, 14, 21, 22]
 else (bif Nat.ble i 6271 then .alpha [0, 2] [1, 5, 7, 11, 14, 19, 22]
 else .alpha [0, 2] [1, 5, 7, 11, 14, 21, 22]))
 else (bif Nat.ble i 6273 then .alpha [0, 2] [1, 5, 7, 12, 14, 21, 22]
 else (bif Nat.ble i 6274 then .alpha [0, 2] [1, 5, 9, 12, 14, 20, 21]
 else .alpha [0, 2] [1, 6, 10, 12, 14, 21, 22]))))
 else (bif Nat.ble i 6281 then (bif Nat.ble i 6278 then (bif Nat.ble i 6276 then .alpha [0, 2] [1, 7, 8, 12, 14, 21, 22]
 else (bif Nat.ble i 6277 then .alpha [0, 2] [1, 7, 11, 12, 14, 19, 20]
 else .alpha [0, 2] [1, 7, 11, 12, 14, 19, 21]))
 else (bif Nat.ble i 6279 then .alpha [0, 2] [1, 7, 11, 12, 14, 19, 22]
 else (bif Nat.ble i 6280 then .alpha [0, 2] [1, 7, 11, 12, 14, 20, 21]
 else .alpha [0, 2] [1, 7, 11, 12, 19, 20, 21])))
 else (bif Nat.ble i 6284 then (bif Nat.ble i 6282 then .alpha [0, 2] [1, 7, 11, 12, 19, 21, 22]
 else (bif Nat.ble i 6283 then .alpha [0, 2] [1, 7, 11, 14, 19, 20, 21]
 else .alpha [0, 2] [1, 7, 11, 14, 19, 21, 22]))
 else (bif Nat.ble i 6285 then .alpha [0, 2] [1, 7, 12, 14, 19, 21, 22]
 else (bif Nat.ble i 6286 then .alpha [0, 2] [1, 8, 9, 11, 14, 19, 21]
 else .alpha [0, 2] [1, 8, 9, 11, 14, 20, 21]))))))

private def why144 (i : Nat) : Reason :=
 (bif Nat.ble i 6311 then (bif Nat.ble i 6299 then (bif Nat.ble i 6293 then (bif Nat.ble i 6290 then (bif Nat.ble i 6288 then .alpha [0, 2] [1, 8, 9, 12, 14, 20, 21]
 else (bif Nat.ble i 6289 then .alpha [0, 2] [1, 8, 10, 12, 14, 20, 21]
 else .alpha [0, 2] [1, 9, 10, 11, 14, 19, 21]))
 else (bif Nat.ble i 6291 then .alpha [0, 2] [1, 9, 10, 11, 14, 19, 22]
 else (bif Nat.ble i 6292 then .alpha [0, 2] [1, 9, 10, 11, 14, 20, 21]
 else .alpha [0, 2] [1, 9, 10, 11, 14, 21, 22])))
 else (bif Nat.ble i 6296 then (bif Nat.ble i 6294 then .alpha [0, 2] [1, 9, 10, 12, 14, 20, 21]
 else (bif Nat.ble i 6295 then .alpha [0, 2] [2, 3, 4, 13, 14, 19, 22]
 else .alpha [0, 2] [2, 3, 4, 13, 14, 20, 21]))
 else (bif Nat.ble i 6297 then .alpha [0, 2] [2, 3, 6, 11, 14, 19, 22]
 else (bif Nat.ble i 6298 then .alpha [0, 2] [2, 3, 9, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 3, 9, 13, 14, 20, 22]))))
 else (bif Nat.ble i 6305 then (bif Nat.ble i 6302 then (bif Nat.ble i 6300 then .alpha [0, 2] [2, 3, 10, 12, 14, 19, 22]
 else (bif Nat.ble i 6301 then .alpha [0, 2] [2, 3, 10, 12, 14, 20, 21]
 else .alpha [0, 2] [2, 3, 10, 13, 14, 19, 22]))
 else (bif Nat.ble i 6303 then .alpha [0, 2] [2, 3, 10, 13, 14, 20, 21]
 else (bif Nat.ble i 6304 then .alpha [0, 2] [2, 4, 6, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 4, 6, 13, 14, 20, 22])))
 else (bif Nat.ble i 6308 then (bif Nat.ble i 6306 then .alpha [0, 2] [2, 4, 7, 12, 14, 21, 22]
 else (bif Nat.ble i 6307 then .alpha [0, 2] [2, 4, 7, 13, 14, 20, 22]
 else .alpha [0, 2] [2, 4, 8, 11, 14, 21, 22]))
 else (bif Nat.ble i 6309 then .alpha [0, 2] [2, 4, 8, 12, 14, 21, 22]
 else (bif Nat.ble i 6310 then .alpha [0, 2] [2, 4, 8, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 4, 9, 12, 14, 20, 21])))))
 else (bif Nat.ble i 6323 then (bif Nat.ble i 6317 then (bif Nat.ble i 6314 then (bif Nat.ble i 6312 then .alpha [0, 2] [2, 4, 9, 13, 14, 19, 22]
 else (bif Nat.ble i 6313 then .alpha [0, 2] [2, 4, 9, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 4, 9, 13, 14, 20, 22]))
 else (bif Nat.ble i 6315 then .alpha [0, 2] [2, 4, 10, 13, 14, 19, 21]
 else (bif Nat.ble i 6316 then .alpha [0, 2] [2, 4, 10, 13, 14, 19, 22]
 else .alpha [0, 2] [2, 4, 10, 13, 14, 20, 21])))
 else (bif Nat.ble i 6320 then (bif Nat.ble i 6318 then .alpha [0, 2] [2, 5, 6, 13, 14, 20, 21]
 else (bif Nat.ble i 6319 then .alpha [0, 2] [2, 5, 8, 13, 14, 19, 22]
 else .alpha [0, 2] [2, 5, 9, 12, 14, 20, 21]))
 else (bif Nat.ble i 6321 then .alpha [0, 2] [2, 5, 9, 13, 14, 20, 21]
 else (bif Nat.ble i 6322 then .alpha [0, 2] [2, 5, 10, 11, 14, 21, 22]
 else .alpha [0, 2] [2, 5, 10, 12, 14, 20, 21]))))
 else (bif Nat.ble i 6329 then (bif Nat.ble i 6326 then (bif Nat.ble i 6324 then .alpha [0, 2] [2, 5, 10, 13, 14, 19, 21]
 else (bif Nat.ble i 6325 then .alpha [0, 2] [2, 5, 10, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 6, 8, 11, 14, 20, 21]))
 else (bif Nat.ble i 6327 then .alpha [0, 2] [2, 6, 8, 11, 14, 21, 22]
 else (bif Nat.ble i 6328 then .alpha [0, 2] [2, 6, 8, 12, 14, 21, 22]
 else .alpha [0, 2] [2, 6, 9, 11, 14, 20, 21])))
 else (bif Nat.ble i 6332 then (bif Nat.ble i 6330 then .alpha [0, 2] [2, 6, 9, 13, 14, 19, 22]
 else (bif Nat.ble i 6331 then .alpha [0, 2] [2, 6, 9, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 7, 10, 11, 14, 19, 22]))
 else (bif Nat.ble i 6333 then .alpha [0, 2] [2, 7, 11, 13, 14, 19, 21]
 else (bif Nat.ble i 6334 then .alpha [0, 2] [2, 7, 11, 13, 14, 21, 22]
 else .alpha [0, 2] [2, 8, 10, 13, 14, 20, 22]))))))

private def why192 (i : Nat) : Reason :=
 (bif Nat.ble i 6359 then (bif Nat.ble i 6347 then (bif Nat.ble i 6341 then (bif Nat.ble i 6338 then (bif Nat.ble i 6336 then .alpha [0, 2] [2, 8, 11, 13, 14, 19, 21]
 else (bif Nat.ble i 6337 then .alpha [0, 2] [2, 8, 11, 13, 14, 19, 22]
 else .alpha [0, 2] [2, 8, 11, 13, 14, 20, 21]))
 else (bif Nat.ble i 6339 then .alpha [0, 2] [2, 8, 11, 13, 14, 20, 22]
 else (bif Nat.ble i 6340 then .alpha [0, 2] [2, 8, 11, 13, 19, 21, 22]
 else .alpha [0, 2] [2, 8, 11, 14, 19, 21, 22])))
 else (bif Nat.ble i 6344 then (bif Nat.ble i 6342 then .alpha [0, 2] [2, 8, 13, 14, 19, 20, 21]
 else (bif Nat.ble i 6343 then .alpha [0, 2] [2, 9, 10, 13, 14, 20, 21]
 else .alpha [0, 2] [2, 9, 10, 13, 14, 20, 22]))
 else (bif Nat.ble i 6345 then .alpha [0, 2] [2, 9, 11, 14, 19, 21, 22]
 else (bif Nat.ble i 6346 then .alpha [0, 2] [2, 10, 11, 13, 14, 21, 22]
 else .alpha [0, 2] [2, 10, 12, 13, 19, 20, 21]))))
 else (bif Nat.ble i 6353 then (bif Nat.ble i 6350 then (bif Nat.ble i 6348 then .alpha [0, 2] [3, 4, 5, 13, 14, 20, 22]
 else (bif Nat.ble i 6349 then .alpha [0, 2] [3, 4, 8, 13, 14, 20, 22]
 else .alpha [0, 2] [3, 4, 9, 11, 14, 21, 22]))
 else (bif Nat.ble i 6351 then .alpha [0, 2] [3, 4, 9, 12, 14, 21, 22]
 else (bif Nat.ble i 6352 then .alpha [0, 2] [3, 4, 10, 11, 14, 21, 22]
 else .alpha [0, 2] [3, 5, 6, 13, 14, 20, 22])))
 else (bif Nat.ble i 6356 then (bif Nat.ble i 6354 then .alpha [0, 2] [3, 5, 8, 12, 13, 19, 22]
 else (bif Nat.ble i 6355 then .alpha [0, 2] [3, 5, 9, 11, 13, 20, 22]
 else .alpha [0, 2] [3, 5, 10, 11, 12, 20, 21]))
 else (bif Nat.ble i 6357 then .alpha [0, 2] [3, 5, 10, 11, 12, 21, 22]
 else (bif Nat.ble i 6358 then .alpha [0, 2] [3, 5, 10, 12, 14, 19, 22]
 else .alpha [0, 2] [3, 5, 10, 12, 14, 21, 22])))))
 else (bif Nat.ble i 6371 then (bif Nat.ble i 6365 then (bif Nat.ble i 6362 then (bif Nat.ble i 6360 then .alpha [0, 2] [3, 6, 9, 11, 14, 19, 22]
 else (bif Nat.ble i 6361 then .alpha [0, 2] [3, 6, 9, 13, 14, 20, 22]
 else .alpha [0, 2] [3, 6, 9, 13, 14, 21, 22]))
 else (bif Nat.ble i 6363 then .alpha [0, 2] [3, 6, 10, 11, 14, 21, 22]
 else (bif Nat.ble i 6364 then .alpha [0, 2] [3, 6, 10, 12, 14, 21, 22]
 else .alpha [0, 2] [3, 7, 9, 12, 14, 20, 22])))
 else (bif Nat.ble i 6368 then (bif Nat.ble i 6366 then .alpha [0, 2] [3, 8, 9, 12, 14, 21, 22]
 else (bif Nat.ble i 6367 then .alpha [0, 2] [3, 9, 10, 12, 13, 20, 22]
 else .alpha [0, 2] [3, 9, 10, 12, 14, 19, 22]))
 else (bif Nat.ble i 6369 then .alpha [0, 2] [3, 9, 12, 13, 14, 19, 20]
 else (bif Nat.ble i 6370 then .alpha [0, 2] [3, 9, 12, 13, 14, 19, 21]
 else .alpha [0, 2] [3, 9, 12, 13, 14, 19, 22]))))
 else (bif Nat.ble i 6377 then (bif Nat.ble i 6374 then (bif Nat.ble i 6372 then .alpha [0, 2] [3, 9, 12, 13, 14, 20, 22]
 else (bif Nat.ble i 6373 then .alpha [0, 2] [3, 9, 12, 13, 14, 21, 22]
 else .alpha [0, 2] [3, 9, 12, 13, 20, 21, 22]))
 else (bif Nat.ble i 6375 then .alpha [0, 2] [4, 5, 7, 13, 14, 20, 22]
 else (bif Nat.ble i 6376 then .alpha [0, 2] [4, 5, 7, 13, 14, 21, 22]
 else .alpha [0, 2] [4, 5, 10, 12, 14, 21, 22])))
 else (bif Nat.ble i 6380 then (bif Nat.ble i 6378 then .alpha [0, 2] [4, 6, 8, 13, 14, 20, 22]
 else (bif Nat.ble i 6379 then .alpha [0, 2] [4, 6, 9, 12, 14, 21, 22]
 else .alpha [0, 2] [4, 6, 10, 12, 13, 20, 21]))
 else (bif Nat.ble i 6381 then .alpha [0, 2] [4, 7, 10, 12, 13, 19, 22]
 else (bif Nat.ble i 6382 then .alpha [0, 2] [4, 7, 10, 13, 14, 20, 22]
 else .alpha [0, 2] [4, 8, 10, 13, 14, 20, 22]))))))

private def why240 (i : Nat) : Reason :=
 (bif Nat.ble i 6407 then (bif Nat.ble i 6395 then (bif Nat.ble i 6389 then (bif Nat.ble i 6386 then (bif Nat.ble i 6384 then .alpha [0, 2] [4, 9, 10, 12, 14, 21, 22]
 else (bif Nat.ble i 6385 then .alpha [0, 2] [5, 6, 7, 13, 14, 21, 22]
 else .alpha [0, 2] [5, 6, 8, 13, 14, 20, 22]))
 else (bif Nat.ble i 6387 then .alpha [0, 2] [5, 6, 10, 12, 13, 20, 22]
 else (bif Nat.ble i 6388 then .alpha [0, 2] [5, 6, 10, 12, 14, 20, 21]
 else .alpha [0, 2] [5, 6, 10, 12, 14, 20, 22])))
 else (bif Nat.ble i 6392 then (bif Nat.ble i 6390 then .alpha [0, 2] [5, 6, 10, 12, 14, 21, 22]
 else (bif Nat.ble i 6391 then .alpha [0, 2] [5, 6, 10, 13, 14, 20, 21]
 else .alpha [0, 2] [5, 6, 10, 13, 14, 21, 22]))
 else (bif Nat.ble i 6393 then .alpha [0, 2] [5, 7, 8, 13, 14, 20, 22]
 else (bif Nat.ble i 6394 then .alpha [0, 2] [5, 7, 10, 13, 14, 20, 22]
 else .alpha [0, 2] [5, 7, 10, 13, 14, 21, 22]))))
 else (bif Nat.ble i 6401 then (bif Nat.ble i 6398 then (bif Nat.ble i 6396 then .alpha [0, 2] [5, 8, 9, 12, 14, 20, 22]
 else (bif Nat.ble i 6397 then .alpha [0, 2] [5, 9, 10, 11, 13, 20, 22]
 else .alpha [0, 2] [5, 9, 10, 11, 13, 21, 22]))
 else (bif Nat.ble i 6399 then .alpha [0, 2] [5, 9, 10, 12, 14, 21, 22]
 else (bif Nat.ble i 6400 then .alpha [0, 2] [5, 9, 10, 13, 14, 20, 22]
 else .alpha [0, 2] [6, 7, 8, 13, 14, 20, 22])))
 else (bif Nat.ble i 6404 then (bif Nat.ble i 6402 then .alpha [0, 2] [6, 7, 10, 13, 14, 21, 22]
 else (bif Nat.ble i 6403 then .alpha [0, 2] [6, 8, 9, 12, 14, 21, 22]
 else .alpha [0, 2] [6, 8, 9, 13, 14, 21, 22]))
 else (bif Nat.ble i 6405 then .alpha [0, 2] [6, 8, 10, 13, 14, 20, 21]
 else (bif Nat.ble i 6406 then .alpha [0, 2] [6, 8, 10, 13, 14, 21, 22]
 else .alpha [0, 2] [7, 8, 10, 12, 14, 21, 22])))))
 else (bif Nat.ble i 6419 then (bif Nat.ble i 6413 then (bif Nat.ble i 6410 then (bif Nat.ble i 6408 then .alpha [0, 2] [7, 8, 10, 13, 14, 21, 22]
 else (bif Nat.ble i 6409 then .alpha [0, 2] [7, 9, 10, 13, 14, 20, 22]
 else .alpha [0, 2] [8, 9, 10, 13, 14, 20, 21]))
 else (bif Nat.ble i 6411 then .alpha [0, 2] [8, 9, 10, 13, 14, 21, 22]
 else (bif Nat.ble i 6412 then .alpha [0, 2] [9, 10, 13, 14, 19, 21, 22]
 else .alpha [0, 3] [0, 9, 10, 12, 13, 23, 24])))
 else (bif Nat.ble i 6416 then (bif Nat.ble i 6414 then .alpha [0, 3] [1, 5, 6, 11, 14, 25, 26]
 else (bif Nat.ble i 6415 then .alpha [0, 3] [1, 5, 6, 12, 14, 25, 26]
 else .alpha [0, 3] [1, 5, 8, 11, 12, 24, 25]))
 else (bif Nat.ble i 6417 then .alpha [0, 3] [2, 4, 9, 13, 14, 24, 25]
 else (bif Nat.ble i 6418 then .alpha [0, 3] [3, 5, 6, 12, 14, 25, 26]
 else .alpha [0, 3] [4, 9, 10, 12, 14, 25, 26]))))
 else (bif Nat.ble i 6425 then (bif Nat.ble i 6422 then (bif Nat.ble i 6420 then .alpha [0, 3] [6, 7, 8, 13, 14, 25, 26]
 else (bif Nat.ble i 6421 then .alpha [0, 3] [6, 7, 10, 13, 14, 25, 26]
 else .alpha [0, 3] [8, 9, 10, 12, 14, 25, 26]))
 else (bif Nat.ble i 6423 then .alpha [1, 2] [0, 2, 8, 15, 16, 19, 20]
 else (bif Nat.ble i 6424 then .alpha [1, 2] [0, 2, 8, 15, 17, 20, 21]
 else .alpha [1, 2] [0, 3, 9, 15, 17, 20, 21])))
 else (bif Nat.ble i 6428 then (bif Nat.ble i 6426 then .alpha [1, 2] [0, 3, 9, 16, 17, 19, 21]
 else (bif Nat.ble i 6427 then .alpha [1, 2] [0, 3, 9, 16, 17, 20, 21]
 else .alpha [1, 2] [0, 3, 9, 16, 17, 20, 22]))
 else (bif Nat.ble i 6429 then .alpha [1, 2] [0, 4, 6, 15, 17, 20, 21]
 else (bif Nat.ble i 6430 then .alpha [1, 2] [0, 4, 9, 15, 17, 19, 20]
 else .alpha [1, 2] [0, 4, 10, 16, 17, 20, 21]))))))

private def why288 (i : Nat) : Reason :=
 (bif Nat.ble i 6455 then (bif Nat.ble i 6443 then (bif Nat.ble i 6437 then (bif Nat.ble i 6434 then (bif Nat.ble i 6432 then .alpha [1, 2] [0, 4, 10, 16, 17, 21, 22]
 else (bif Nat.ble i 6433 then .alpha [1, 2] [0, 5, 8, 16, 17, 20, 21]
 else .alpha [1, 2] [0, 5, 8, 16, 17, 20, 22]))
 else (bif Nat.ble i 6435 then .alpha [1, 2] [0, 6, 8, 15, 17, 20, 21]
 else (bif Nat.ble i 6436 then .alpha [1, 2] [0, 6, 8, 15, 17, 21, 22]
 else .alpha [1, 2] [0, 7, 10, 15, 16, 19, 20])))
 else (bif Nat.ble i 6440 then (bif Nat.ble i 6438 then .alpha [1, 2] [0, 8, 9, 15, 17, 19, 20]
 else (bif Nat.ble i 6439 then .alpha [1, 2] [1, 3, 7, 15, 18, 19, 22]
 else .alpha [1, 2] [1, 3, 7, 15, 18, 20, 22]))
 else (bif Nat.ble i 6441 then .alpha [1, 2] [1, 3, 9, 15, 18, 19, 22]
 else (bif Nat.ble i 6442 then .alpha [1, 2] [1, 5, 6, 15, 18, 21, 22]
 else .alpha [1, 2] [1, 5, 7, 15, 18, 21, 22]))))
 else (bif Nat.ble i 6449 then (bif Nat.ble i 6446 then (bif Nat.ble i 6444 then .alpha [1, 2] [1, 5, 8, 15, 18, 20, 21]
 else (bif Nat.ble i 6445 then .alpha [1, 2] [1, 6, 10, 15, 18, 21, 22]
 else .alpha [1, 2] [1, 7, 15, 16, 19, 21, 22]))
 else (bif Nat.ble i 6447 then .alpha [1, 2] [1, 7, 15, 18, 19, 21, 22]
 else (bif Nat.ble i 6448 then .alpha [1, 2] [2, 4, 8, 16, 18, 19, 21]
 else .alpha [1, 2] [2, 4, 8, 16, 18, 19, 22])))
 else (bif Nat.ble i 6452 then (bif Nat.ble i 6450 then .alpha [1, 2] [2, 4, 8, 16, 18, 20, 21]
 else (bif Nat.ble i 6451 then .alpha [1, 2] [2, 4, 8, 17, 18, 20, 22]
 else .alpha [1, 2] [2, 4, 9, 15, 18, 20, 22]))
 else (bif Nat.ble i 6453 then .alpha [1, 2] [2, 4, 10, 16, 18, 19, 22]
 else (bif Nat.ble i 6454 then .alpha [1, 2] [2, 4, 10, 17, 18, 21, 22]
 else .alpha [1, 2] [2, 5, 6, 16, 18, 21, 22])))))
 else (bif Nat.ble i 6467 then (bif Nat.ble i 6461 then (bif Nat.ble i 6458 then (bif Nat.ble i 6456 then .alpha [1, 2] [2, 5, 7, 16, 18, 21, 22]
 else (bif Nat.ble i 6457 then .alpha [1, 2] [2, 6, 8, 16, 18, 21, 22]
 else .alpha [1, 2] [2, 6, 9, 15, 18, 20, 22]))
 else (bif Nat.ble i 6459 then .alpha [1, 2] [2, 6, 10, 17, 18, 21, 22]
 else (bif Nat.ble i 6460 then .alpha [1, 2] [2, 8, 15, 16, 18, 19, 21]
 else .alpha [1, 2] [2, 8, 15, 16, 18, 19, 22])))
 else (bif Nat.ble i 6464 then (bif Nat.ble i 6462 then .alpha [1, 2] [2, 8, 15, 16, 18, 20, 21]
 else (bif Nat.ble i 6463 then .alpha [1, 2] [2, 8, 15, 16, 19, 21, 22]
 else .alpha [1, 2] [2, 8, 15, 17, 18, 19, 20]))
 else (bif Nat.ble i 6465 then .alpha [1, 2] [2, 8, 15, 17, 18, 19, 21]
 else (bif Nat.ble i 6466 then .alpha [1, 2] [2, 8, 15, 17, 18, 19, 22]
 else .alpha [1, 2] [2, 8, 15, 17, 18, 20, 22]))))
 else (bif Nat.ble i 6473 then (bif Nat.ble i 6470 then (bif Nat.ble i 6468 then .alpha [1, 2] [2, 8, 15, 17, 18, 21, 22]
 else (bif Nat.ble i 6469 then .alpha [1, 2] [2, 8, 16, 18, 19, 21, 22]
 else .alpha [1, 2] [3, 4, 8, 16, 18, 20, 22]))
 else (bif Nat.ble i 6471 then .alpha [1, 2] [3, 4, 8, 17, 18, 20, 22]
 else (bif Nat.ble i 6472 then .alpha [1, 2] [3, 4, 9, 17, 18, 20, 21]
 else .alpha [1, 2] [3, 4, 9, 17, 18, 20, 22])))
 else (bif Nat.ble i 6476 then (bif Nat.ble i 6474 then .alpha [1, 2] [3, 4, 10, 17, 18, 20, 22]
 else (bif Nat.ble i 6475 then .alpha [1, 2] [3, 4, 10, 17, 18, 21, 22]
 else .alpha [1, 2] [3, 5, 6, 17, 18, 20, 22]))
 else (bif Nat.ble i 6477 then .alpha [1, 2] [3, 6, 9, 16, 18, 21, 22]
 else (bif Nat.ble i 6478 then .alpha [1, 2] [3, 6, 9, 17, 18, 20, 22]
 else .alpha [1, 2] [3, 6, 9, 17, 18, 21, 22]))))))

private def why336 (i : Nat) : Reason :=
 (bif Nat.ble i 6503 then (bif Nat.ble i 6491 then (bif Nat.ble i 6485 then (bif Nat.ble i 6482 then (bif Nat.ble i 6480 then .alpha [1, 2] [3, 9, 15, 17, 18, 19, 22]
 else (bif Nat.ble i 6481 then .alpha [1, 2] [3, 9, 15, 17, 18, 20, 21]
 else .alpha [1, 2] [3, 9, 15, 17, 18, 20, 22]))
 else (bif Nat.ble i 6483 then .alpha [1, 2] [3, 9, 15, 17, 18, 21, 22]
 else (bif Nat.ble i 6484 then .alpha [1, 2] [3, 9, 15, 17, 20, 21, 22]
 else .alpha [1, 2] [3, 9, 16, 17, 18, 19, 22])))
 else (bif Nat.ble i 6488 then (bif Nat.ble i 6486 then .alpha [1, 2] [3, 9, 16, 17, 18, 20, 21]
 else (bif Nat.ble i 6487 then .alpha [1, 2] [3, 9, 16, 17, 18, 20, 22]
 else .alpha [1, 2] [3, 9, 16, 17, 18, 21, 22]))
 else (bif Nat.ble i 6489 then .alpha [1, 2] [3, 9, 17, 18, 20, 21, 22]
 else (bif Nat.ble i 6490 then .alpha [1, 2] [4, 5, 9, 17, 18, 20, 22]
 else .alpha [1, 2] [4, 5, 10, 17, 18, 20, 22]))))
 else (bif Nat.ble i 6497 then (bif Nat.ble i 6494 then (bif Nat.ble i 6492 then .alpha [1, 2] [4, 6, 8, 17, 18, 21, 22]
 else (bif Nat.ble i 6493 then .alpha [1, 2] [4, 8, 10, 17, 18, 21, 22]
 else .alpha [1, 2] [4, 8, 17, 18, 19, 21, 22]))
 else (bif Nat.ble i 6495 then .alpha [1, 2] [4, 10, 16, 17, 18, 20, 21]
 else (bif Nat.ble i 6496 then .alpha [1, 2] [4, 10, 16, 17, 18, 21, 22]
 else .alpha [1, 2] [4, 10, 17, 18, 19, 20, 21])))
 else (bif Nat.ble i 6500 then (bif Nat.ble i 6498 then .alpha [1, 2] [4, 10, 17, 18, 19, 21, 22]
 else (bif Nat.ble i 6499 then .alpha [1, 2] [4, 10, 17, 18, 20, 21, 22]
 else .alpha [1, 2] [5, 6, 8, 17, 18, 20, 22]))
 else (bif Nat.ble i 6501 then .alpha [1, 2] [5, 7, 10, 17, 18, 20, 22]
 else (bif Nat.ble i 6502 then .alpha [1, 2] [5, 8, 9, 16, 18, 20, 21]
 else .alpha [1, 2] [5, 8, 9, 17, 18, 20, 22])))))
 else (bif Nat.ble i 6515 then (bif Nat.ble i 6509 then (bif Nat.ble i 6506 then (bif Nat.ble i 6504 then .alpha [1, 2] [5, 8, 10, 16, 17, 20, 21]
 else (bif Nat.ble i 6505 then .alpha [1, 2] [5, 9, 10, 16, 18, 21, 22]
 else .alpha [1, 2] [6, 8, 10, 17, 18, 20, 21]))
 else (bif Nat.ble i 6507 then .alpha [1, 2] [8, 9, 10, 16, 18, 20, 22]
 else (bif Nat.ble i 6508 then .alpha [1, 3] [2, 4, 10, 16, 18, 23, 24]
 else .alpha [1, 3] [2, 6, 9, 15, 18, 25, 26])))
 else (bif Nat.ble i 6512 then (bif Nat.ble i 6510 then .alpha [1, 3] [3, 4, 9, 17, 18, 24, 26]
 else (bif Nat.ble i 6511 then .alpha [1, 3] [3, 4, 10, 17, 18, 24, 26]
 else .alpha [1, 3] [3, 5, 7, 17, 18, 24, 26]))
 else (bif Nat.ble i 6513 then .alpha [1, 3] [3, 9, 16, 17, 18, 24, 25]
 else (bif Nat.ble i 6514 then .alpha [1, 3] [3, 9, 16, 17, 18, 24, 26]
 else .alpha [1, 3] [4, 7, 10, 17, 18, 24, 26]))))
 else (bif Nat.ble i 6521 then (bif Nat.ble i 6518 then (bif Nat.ble i 6516 then .alpha [1, 3] [4, 10, 16, 17, 18, 24, 26]
 else (bif Nat.ble i 6517 then .alpha [1, 3] [4, 10, 16, 17, 18, 25, 26]
 else .alpha [1, 3] [5, 7, 10, 16, 17, 24, 26]))
 else (bif Nat.ble i 6519 then .alpha [1, 3] [5, 7, 10, 17, 18, 24, 26]
 else (bif Nat.ble i 6520 then .alpha [1, 3] [5, 8, 10, 17, 18, 24, 25]
 else .alpha [1, 3] [6, 7, 10, 17, 18, 24, 26])))
 else (bif Nat.ble i 6524 then (bif Nat.ble i 6522 then .alpha [2, 3] [0, 4, 10, 19, 21, 23, 24]
 else (bif Nat.ble i 6523 then .alpha [2, 3] [1, 3, 8, 19, 20, 24, 25]
 else .alpha [2, 3] [1, 3, 9, 21, 22, 25, 26]))
 else (bif Nat.ble i 6525 then .alpha [2, 3] [1, 5, 6, 21, 22, 25, 26]
 else (bif Nat.ble i 6526 then .alpha [2, 3] [1, 5, 10, 20, 21, 23, 26]
 else .alpha [2, 3] [1, 7, 8, 21, 22, 25, 26]))))))

private def why384 (i : Nat) : Reason :=
 (bif Nat.ble i 6551 then (bif Nat.ble i 6539 then (bif Nat.ble i 6533 then (bif Nat.ble i 6530 then (bif Nat.ble i 6528 then .alpha [2, 3] [1, 8, 9, 21, 22, 25, 26]
 else (bif Nat.ble i 6529 then .alpha [2, 3] [1, 10, 20, 21, 22, 25, 26]
 else .alpha [2, 3] [2, 3, 9, 21, 22, 25, 26]))
 else (bif Nat.ble i 6531 then .alpha [2, 3] [2, 4, 10, 20, 21, 23, 26]
 else (bif Nat.ble i 6532 then .alpha [2, 3] [2, 4, 10, 20, 21, 24, 26]
 else .alpha [2, 3] [2, 5, 6, 21, 22, 25, 26])))
 else (bif Nat.ble i 6536 then (bif Nat.ble i 6534 then .alpha [2, 3] [2, 7, 8, 19, 22, 25, 26]
 else (bif Nat.ble i 6535 then .alpha [2, 3] [2, 7, 8, 21, 22, 25, 26]
 else .alpha [2, 3] [2, 8, 9, 21, 22, 25, 26]))
 else (bif Nat.ble i 6537 then .alpha [2, 3] [3, 6, 7, 19, 22, 25, 26]
 else (bif Nat.ble i 6538 then .alpha [2, 3] [3, 7, 8, 21, 22, 25, 26]
 else .alpha [2, 3] [3, 8, 10, 20, 21, 25, 26]))))
 else (bif Nat.ble i 6545 then (bif Nat.ble i 6542 then (bif Nat.ble i 6540 then .alpha [2, 3] [3, 9, 20, 21, 22, 25, 26]
 else (bif Nat.ble i 6541 then .alpha [2, 3] [4, 5, 6, 21, 22, 25, 26]
 else .alpha [2, 3] [4, 5, 8, 20, 21, 24, 26]))
 else (bif Nat.ble i 6543 then .alpha [2, 3] [4, 6, 8, 20, 22, 25, 26]
 else (bif Nat.ble i 6544 then .alpha [2, 3] [4, 6, 9, 21, 22, 24, 26]
 else .alpha [2, 3] [4, 6, 10, 21, 22, 24, 26])))
 else (bif Nat.ble i 6548 then (bif Nat.ble i 6546 then .alpha [2, 3] [4, 7, 8, 21, 22, 25, 26]
 else (bif Nat.ble i 6547 then .alpha [2, 3] [4, 8, 9, 21, 22, 25, 26]
 else .alpha [2, 3] [4, 9, 10, 20, 21, 24, 26]))
 else (bif Nat.ble i 6549 then .alpha [2, 3] [5, 6, 7, 21, 22, 25, 26]
 else (bif Nat.ble i 6550 then .alpha [2, 3] [5, 6, 8, 20, 22, 25, 26]
 else .alpha [2, 3] [5, 6, 8, 21, 22, 24, 26])))))
 else (bif Nat.ble i 6563 then (bif Nat.ble i 6557 then (bif Nat.ble i 6554 then (bif Nat.ble i 6552 then .alpha [2, 3] [5, 6, 9, 20, 22, 24, 26]
 else (bif Nat.ble i 6553 then .alpha [2, 3] [5, 6, 20, 21, 22, 25, 26]
 else .alpha [2, 3] [5, 6, 21, 22, 24, 25, 26]))
 else (bif Nat.ble i 6555 then .alpha [2, 3] [5, 7, 8, 21, 22, 25, 26]
 else (bif Nat.ble i 6556 then .alpha [2, 3] [5, 8, 20, 21, 22, 25, 26]
 else .alpha [2, 3] [5, 10, 20, 21, 22, 25, 26])))
 else (bif Nat.ble i 6560 then (bif Nat.ble i 6558 then .alpha [2, 3] [6, 7, 10, 20, 22, 24, 26]
 else (bif Nat.ble i 6559 then .alpha [2, 3] [6, 7, 19, 21, 22, 25, 26]
 else .alpha [2, 3] [6, 7, 20, 21, 22, 25, 26]))
 else (bif Nat.ble i 6561 then .alpha [2, 3] [6, 7, 21, 22, 24, 25, 26]
 else (bif Nat.ble i 6562 then .alpha [2, 3] [6, 10, 20, 21, 22, 25, 26]
 else .alpha [2, 3] [6, 10, 21, 22, 24, 25, 26]))))
 else (bif Nat.ble i 6569 then (bif Nat.ble i 6566 then (bif Nat.ble i 6564 then .alpha [2, 3] [7, 8, 9, 20, 22, 25, 26]
 else (bif Nat.ble i 6565 then .alpha [2, 3] [7, 8, 20, 21, 22, 25, 26]
 else .alpha [2, 3] [7, 8, 21, 22, 24, 25, 26]))
 else (bif Nat.ble i 6567 then .alpha [2, 3] [7, 10, 20, 21, 22, 25, 26]
 else (bif Nat.ble i 6568 then .alpha [2, 3] [8, 9, 10, 21, 22, 25, 26]
 else .alpha [2, 3] [8, 9, 20, 21, 22, 25, 26])))
 else (bif Nat.ble i 6572 then (bif Nat.ble i 6570 then .alpha [2, 3] [8, 9, 21, 22, 24, 25, 26]
 else (bif Nat.ble i 6571 then .alpha [2, 3] [8, 10, 20, 21, 22, 25, 26]
 else .alpha [2, 3] [9, 10, 20, 21, 22, 25, 26]))
 else (bif Nat.ble i 6573 then .degree 0 0
 else (bif Nat.ble i 6574 then .degree 0 0
 else .degree 0 0))))))

private def why432 (i : Nat) : Reason :=
 (bif Nat.ble i 6599 then (bif Nat.ble i 6587 then (bif Nat.ble i 6581 then (bif Nat.ble i 6578 then (bif Nat.ble i 6576 then .degree 0 0
 else (bif Nat.ble i 6577 then .degree 0 0
 else .degree 0 0))
 else (bif Nat.ble i 6579 then .degree 0 0
 else (bif Nat.ble i 6580 then .degree 0 0
 else .degree 0 0)))
 else (bif Nat.ble i 6584 then (bif Nat.ble i 6582 then .degree 0 0
 else (bif Nat.ble i 6583 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6585 then .degree 0 2
 else (bif Nat.ble i 6586 then .degree 0 2
 else .degree 0 2))))
 else (bif Nat.ble i 6593 then (bif Nat.ble i 6590 then (bif Nat.ble i 6588 then .degree 0 2
 else (bif Nat.ble i 6589 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6591 then .degree 0 2
 else (bif Nat.ble i 6592 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6596 then (bif Nat.ble i 6594 then .degree 0 2
 else (bif Nat.ble i 6595 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6597 then .degree 0 2
 else (bif Nat.ble i 6598 then .degree 0 2
 else .degree 0 2)))))
 else (bif Nat.ble i 6611 then (bif Nat.ble i 6605 then (bif Nat.ble i 6602 then (bif Nat.ble i 6600 then .degree 0 2
 else (bif Nat.ble i 6601 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6603 then .degree 0 2
 else (bif Nat.ble i 6604 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6608 then (bif Nat.ble i 6606 then .degree 0 2
 else (bif Nat.ble i 6607 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6609 then .degree 0 2
 else (bif Nat.ble i 6610 then .degree 0 2
 else .degree 0 2))))
 else (bif Nat.ble i 6617 then (bif Nat.ble i 6614 then (bif Nat.ble i 6612 then .degree 0 2
 else (bif Nat.ble i 6613 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6615 then .degree 0 2
 else (bif Nat.ble i 6616 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6620 then (bif Nat.ble i 6618 then .degree 0 2
 else (bif Nat.ble i 6619 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6621 then .degree 0 2
 else (bif Nat.ble i 6622 then .degree 0 2
 else .degree 0 2))))))

private def why480 (i : Nat) : Reason :=
 (bif Nat.ble i 6647 then (bif Nat.ble i 6635 then (bif Nat.ble i 6629 then (bif Nat.ble i 6626 then (bif Nat.ble i 6624 then .degree 0 2
 else (bif Nat.ble i 6625 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6627 then .degree 0 2
 else (bif Nat.ble i 6628 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6632 then (bif Nat.ble i 6630 then .degree 0 2
 else (bif Nat.ble i 6631 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6633 then .degree 0 2
 else (bif Nat.ble i 6634 then .degree 0 2
 else .degree 0 2))))
 else (bif Nat.ble i 6641 then (bif Nat.ble i 6638 then (bif Nat.ble i 6636 then .degree 0 2
 else (bif Nat.ble i 6637 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6639 then .degree 0 2
 else (bif Nat.ble i 6640 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6644 then (bif Nat.ble i 6642 then .degree 0 2
 else (bif Nat.ble i 6643 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6645 then .degree 0 2
 else (bif Nat.ble i 6646 then .degree 0 2
 else .degree 0 2)))))
 else (bif Nat.ble i 6659 then (bif Nat.ble i 6653 then (bif Nat.ble i 6650 then (bif Nat.ble i 6648 then .degree 0 2
 else (bif Nat.ble i 6649 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6651 then .degree 0 2
 else (bif Nat.ble i 6652 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6656 then (bif Nat.ble i 6654 then .degree 0 2
 else (bif Nat.ble i 6655 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6657 then .degree 0 2
 else (bif Nat.ble i 6658 then .degree 0 2
 else .degree 0 2))))
 else (bif Nat.ble i 6665 then (bif Nat.ble i 6662 then (bif Nat.ble i 6660 then .degree 0 2
 else (bif Nat.ble i 6661 then .degree 0 2
 else .degree 0 2))
 else (bif Nat.ble i 6663 then .degree 0 2
 else (bif Nat.ble i 6664 then .degree 0 2
 else .degree 0 2)))
 else (bif Nat.ble i 6668 then (bif Nat.ble i 6666 then .degree 0 2
 else (bif Nat.ble i 6667 then .degree 0 3
 else .degree 0 3))
 else (bif Nat.ble i 6669 then .degree 0 3
 else (bif Nat.ble i 6670 then .degree 0 3
 else .degree 0 3))))))

private def why528 (i : Nat) : Reason :=
 (bif Nat.ble i 6695 then (bif Nat.ble i 6683 then (bif Nat.ble i 6677 then (bif Nat.ble i 6674 then (bif Nat.ble i 6672 then .degree 0 3
 else (bif Nat.ble i 6673 then .degree 0 3
 else .degree 0 3))
 else (bif Nat.ble i 6675 then .degree 0 3
 else (bif Nat.ble i 6676 then .degree 0 3
 else .degree 0 4)))
 else (bif Nat.ble i 6680 then (bif Nat.ble i 6678 then .degree 0 4
 else (bif Nat.ble i 6679 then .degree 0 4
 else .degree 0 4))
 else (bif Nat.ble i 6681 then .degree 0 4
 else (bif Nat.ble i 6682 then .degree 0 4
 else .degree 0 4))))
 else (bif Nat.ble i 6689 then (bif Nat.ble i 6686 then (bif Nat.ble i 6684 then .degree 0 4
 else (bif Nat.ble i 6685 then .degree 0 4
 else .degree 0 4))
 else (bif Nat.ble i 6687 then .degree 0 4
 else (bif Nat.ble i 6688 then .degree 0 4
 else .degree 0 4)))
 else (bif Nat.ble i 6692 then (bif Nat.ble i 6690 then .degree 0 4
 else (bif Nat.ble i 6691 then .degree 0 4
 else .degree 0 4))
 else (bif Nat.ble i 6693 then .degree 0 4
 else (bif Nat.ble i 6694 then .degree 0 4
 else .degree 0 4)))))
 else (bif Nat.ble i 6707 then (bif Nat.ble i 6701 then (bif Nat.ble i 6698 then (bif Nat.ble i 6696 then .degree 0 4
 else (bif Nat.ble i 6697 then .orderD 0 1 false
 else .exclusive 0))
 else (bif Nat.ble i 6699 then .double 0 0 false
 else (bif Nat.ble i 6700 then .double 0 0 false
 else .double 0 1 false)))
 else (bif Nat.ble i 6704 then (bif Nat.ble i 6702 then .double 0 1 false
 else (bif Nat.ble i 6703 then .double 0 1 false
 else .double 0 2 false))
 else (bif Nat.ble i 6705 then .double 0 2 false
 else (bif Nat.ble i 6706 then .double 0 2 false
 else .double 0 2 true))))
 else (bif Nat.ble i 6713 then (bif Nat.ble i 6710 then (bif Nat.ble i 6708 then .double 0 2 true
 else (bif Nat.ble i 6709 then .double 0 3 true
 else .double 0 3 true))
 else (bif Nat.ble i 6711 then .room 0 0
 else (bif Nat.ble i 6712 then .room 0 0
 else .room 0 1)))
 else (bif Nat.ble i 6716 then (bif Nat.ble i 6714 then .degree 1 0
 else (bif Nat.ble i 6715 then .degree 1 0
 else .degree 1 0))
 else (bif Nat.ble i 6717 then .degree 1 0
 else (bif Nat.ble i 6718 then .degree 1 0
 else .degree 1 0))))))

private def why576 (i : Nat) : Reason :=
 (bif Nat.ble i 6743 then (bif Nat.ble i 6731 then (bif Nat.ble i 6725 then (bif Nat.ble i 6722 then (bif Nat.ble i 6720 then .degree 1 0
 else (bif Nat.ble i 6721 then .degree 1 0
 else .degree 1 2))
 else (bif Nat.ble i 6723 then .degree 1 2
 else (bif Nat.ble i 6724 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6728 then (bif Nat.ble i 6726 then .degree 1 2
 else (bif Nat.ble i 6727 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6729 then .degree 1 2
 else (bif Nat.ble i 6730 then .degree 1 2
 else .degree 1 2))))
 else (bif Nat.ble i 6737 then (bif Nat.ble i 6734 then (bif Nat.ble i 6732 then .degree 1 2
 else (bif Nat.ble i 6733 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6735 then .degree 1 2
 else (bif Nat.ble i 6736 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6740 then (bif Nat.ble i 6738 then .degree 1 2
 else (bif Nat.ble i 6739 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6741 then .degree 1 2
 else (bif Nat.ble i 6742 then .degree 1 2
 else .degree 1 2)))))
 else (bif Nat.ble i 6755 then (bif Nat.ble i 6749 then (bif Nat.ble i 6746 then (bif Nat.ble i 6744 then .degree 1 2
 else (bif Nat.ble i 6745 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6747 then .degree 1 2
 else (bif Nat.ble i 6748 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6752 then (bif Nat.ble i 6750 then .degree 1 2
 else (bif Nat.ble i 6751 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6753 then .degree 1 2
 else (bif Nat.ble i 6754 then .degree 1 2
 else .degree 1 2))))
 else (bif Nat.ble i 6761 then (bif Nat.ble i 6758 then (bif Nat.ble i 6756 then .degree 1 2
 else (bif Nat.ble i 6757 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6759 then .degree 1 2
 else (bif Nat.ble i 6760 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6764 then (bif Nat.ble i 6762 then .degree 1 2
 else (bif Nat.ble i 6763 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6765 then .degree 1 2
 else (bif Nat.ble i 6766 then .degree 1 2
 else .degree 1 2))))))

private def why624 (i : Nat) : Reason :=
 (bif Nat.ble i 6791 then (bif Nat.ble i 6779 then (bif Nat.ble i 6773 then (bif Nat.ble i 6770 then (bif Nat.ble i 6768 then .degree 1 2
 else (bif Nat.ble i 6769 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6771 then .degree 1 2
 else (bif Nat.ble i 6772 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6776 then (bif Nat.ble i 6774 then .degree 1 2
 else (bif Nat.ble i 6775 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6777 then .degree 1 2
 else (bif Nat.ble i 6778 then .degree 1 2
 else .degree 1 2))))
 else (bif Nat.ble i 6785 then (bif Nat.ble i 6782 then (bif Nat.ble i 6780 then .degree 1 2
 else (bif Nat.ble i 6781 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6783 then .degree 1 2
 else (bif Nat.ble i 6784 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6788 then (bif Nat.ble i 6786 then .degree 1 2
 else (bif Nat.ble i 6787 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6789 then .degree 1 2
 else (bif Nat.ble i 6790 then .degree 1 2
 else .degree 1 2)))))
 else (bif Nat.ble i 6803 then (bif Nat.ble i 6797 then (bif Nat.ble i 6794 then (bif Nat.ble i 6792 then .degree 1 2
 else (bif Nat.ble i 6793 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6795 then .degree 1 2
 else (bif Nat.ble i 6796 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6800 then (bif Nat.ble i 6798 then .degree 1 2
 else (bif Nat.ble i 6799 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6801 then .degree 1 2
 else (bif Nat.ble i 6802 then .degree 1 2
 else .degree 1 2))))
 else (bif Nat.ble i 6809 then (bif Nat.ble i 6806 then (bif Nat.ble i 6804 then .degree 1 2
 else (bif Nat.ble i 6805 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6807 then .degree 1 2
 else (bif Nat.ble i 6808 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6812 then (bif Nat.ble i 6810 then .degree 1 2
 else (bif Nat.ble i 6811 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6813 then .degree 1 2
 else (bif Nat.ble i 6814 then .degree 1 2
 else .degree 1 2))))))

private def why672 (i : Nat) : Reason :=
 (bif Nat.ble i 6839 then (bif Nat.ble i 6827 then (bif Nat.ble i 6821 then (bif Nat.ble i 6818 then (bif Nat.ble i 6816 then .degree 1 2
 else (bif Nat.ble i 6817 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6819 then .degree 1 2
 else (bif Nat.ble i 6820 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6824 then (bif Nat.ble i 6822 then .degree 1 2
 else (bif Nat.ble i 6823 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6825 then .degree 1 2
 else (bif Nat.ble i 6826 then .degree 1 2
 else .degree 1 2))))
 else (bif Nat.ble i 6833 then (bif Nat.ble i 6830 then (bif Nat.ble i 6828 then .degree 1 2
 else (bif Nat.ble i 6829 then .degree 1 2
 else .degree 1 2))
 else (bif Nat.ble i 6831 then .degree 1 2
 else (bif Nat.ble i 6832 then .degree 1 2
 else .degree 1 2)))
 else (bif Nat.ble i 6836 then (bif Nat.ble i 6834 then .degree 1 3
 else (bif Nat.ble i 6835 then .degree 1 3
 else .degree 1 3))
 else (bif Nat.ble i 6837 then .degree 1 3
 else (bif Nat.ble i 6838 then .degree 1 3
 else .degree 1 3)))))
 else (bif Nat.ble i 6851 then (bif Nat.ble i 6845 then (bif Nat.ble i 6842 then (bif Nat.ble i 6840 then .degree 1 3
 else (bif Nat.ble i 6841 then .degree 1 3
 else .degree 1 3))
 else (bif Nat.ble i 6843 then .degree 1 3
 else (bif Nat.ble i 6844 then .degree 1 3
 else .degree 1 3)))
 else (bif Nat.ble i 6848 then (bif Nat.ble i 6846 then .degree 1 3
 else (bif Nat.ble i 6847 then .degree 1 3
 else .degree 1 3))
 else (bif Nat.ble i 6849 then .degree 1 3
 else (bif Nat.ble i 6850 then .degree 1 3
 else .degree 1 3))))
 else (bif Nat.ble i 6857 then (bif Nat.ble i 6854 then (bif Nat.ble i 6852 then .degree 1 3
 else (bif Nat.ble i 6853 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6855 then .degree 1 4
 else (bif Nat.ble i 6856 then .degree 1 4
 else .degree 1 4)))
 else (bif Nat.ble i 6860 then (bif Nat.ble i 6858 then .degree 1 4
 else (bif Nat.ble i 6859 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6861 then .degree 1 4
 else (bif Nat.ble i 6862 then .degree 1 4
 else .degree 1 4))))))

private def why720 (i : Nat) : Reason :=
 (bif Nat.ble i 6887 then (bif Nat.ble i 6875 then (bif Nat.ble i 6869 then (bif Nat.ble i 6866 then (bif Nat.ble i 6864 then .degree 1 4
 else (bif Nat.ble i 6865 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6867 then .degree 1 4
 else (bif Nat.ble i 6868 then .degree 1 4
 else .degree 1 4)))
 else (bif Nat.ble i 6872 then (bif Nat.ble i 6870 then .degree 1 4
 else (bif Nat.ble i 6871 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6873 then .degree 1 4
 else (bif Nat.ble i 6874 then .degree 1 4
 else .degree 1 4))))
 else (bif Nat.ble i 6881 then (bif Nat.ble i 6878 then (bif Nat.ble i 6876 then .degree 1 4
 else (bif Nat.ble i 6877 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6879 then .degree 1 4
 else (bif Nat.ble i 6880 then .degree 1 4
 else .degree 1 4)))
 else (bif Nat.ble i 6884 then (bif Nat.ble i 6882 then .degree 1 4
 else (bif Nat.ble i 6883 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6885 then .degree 1 4
 else (bif Nat.ble i 6886 then .degree 1 4
 else .degree 1 4)))))
 else (bif Nat.ble i 6899 then (bif Nat.ble i 6893 then (bif Nat.ble i 6890 then (bif Nat.ble i 6888 then .degree 1 4
 else (bif Nat.ble i 6889 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6891 then .degree 1 4
 else (bif Nat.ble i 6892 then .degree 1 4
 else .degree 1 4)))
 else (bif Nat.ble i 6896 then (bif Nat.ble i 6894 then .degree 1 4
 else (bif Nat.ble i 6895 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6897 then .degree 1 4
 else (bif Nat.ble i 6898 then .degree 1 4
 else .degree 1 4))))
 else (bif Nat.ble i 6905 then (bif Nat.ble i 6902 then (bif Nat.ble i 6900 then .degree 1 4
 else (bif Nat.ble i 6901 then .degree 1 4
 else .degree 1 4))
 else (bif Nat.ble i 6903 then .degree 1 4
 else (bif Nat.ble i 6904 then .degree 1 4
 else .orderD 1 2 false)))
 else (bif Nat.ble i 6908 then (bif Nat.ble i 6906 then .exclusive 1
 else (bif Nat.ble i 6907 then .double 1 0 false
 else .double 1 0 false))
 else (bif Nat.ble i 6909 then .double 1 0 false
 else (bif Nat.ble i 6910 then .double 1 0 true
 else .double 1 0 true))))))

private def why768 (i : Nat) : Reason :=
 (bif Nat.ble i 6935 then (bif Nat.ble i 6923 then (bif Nat.ble i 6917 then (bif Nat.ble i 6914 then (bif Nat.ble i 6912 then .double 1 1 false
 else (bif Nat.ble i 6913 then .double 1 1 false
 else .double 1 1 false))
 else (bif Nat.ble i 6915 then .double 1 1 true
 else (bif Nat.ble i 6916 then .double 1 1 true
 else .double 1 2 false)))
 else (bif Nat.ble i 6920 then (bif Nat.ble i 6918 then .double 1 2 false
 else (bif Nat.ble i 6919 then .double 1 2 false
 else .double 1 2 false))
 else (bif Nat.ble i 6921 then .double 1 2 false
 else (bif Nat.ble i 6922 then .double 1 2 false
 else .double 1 2 true))))
 else (bif Nat.ble i 6929 then (bif Nat.ble i 6926 then (bif Nat.ble i 6924 then .double 1 2 true
 else (bif Nat.ble i 6925 then .double 1 3 false
 else .double 1 3 false))
 else (bif Nat.ble i 6927 then .double 1 3 false
 else (bif Nat.ble i 6928 then .double 1 3 false
 else .double 1 3 false)))
 else (bif Nat.ble i 6932 then (bif Nat.ble i 6930 then .double 1 3 true
 else (bif Nat.ble i 6931 then .double 1 3 true
 else .double 1 3 true))
 else (bif Nat.ble i 6933 then .room 1 0
 else (bif Nat.ble i 6934 then .room 1 0
 else .room 1 0)))))
 else (bif Nat.ble i 6947 then (bif Nat.ble i 6941 then (bif Nat.ble i 6938 then (bif Nat.ble i 6936 then .room 1 1
 else (bif Nat.ble i 6937 then .room 1 1
 else .room 1 1))
 else (bif Nat.ble i 6939 then .room 1 1
 else (bif Nat.ble i 6940 then .degree 2 0
 else .degree 2 0)))
 else (bif Nat.ble i 6944 then (bif Nat.ble i 6942 then .degree 2 0
 else (bif Nat.ble i 6943 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6945 then .degree 2 2
 else (bif Nat.ble i 6946 then .degree 2 2
 else .degree 2 2))))
 else (bif Nat.ble i 6953 then (bif Nat.ble i 6950 then (bif Nat.ble i 6948 then .degree 2 2
 else (bif Nat.ble i 6949 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6951 then .degree 2 2
 else (bif Nat.ble i 6952 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 6956 then (bif Nat.ble i 6954 then .degree 2 2
 else (bif Nat.ble i 6955 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6957 then .degree 2 2
 else (bif Nat.ble i 6958 then .degree 2 2
 else .degree 2 2))))))

private def why816 (i : Nat) : Reason :=
 (bif Nat.ble i 6983 then (bif Nat.ble i 6971 then (bif Nat.ble i 6965 then (bif Nat.ble i 6962 then (bif Nat.ble i 6960 then .degree 2 2
 else (bif Nat.ble i 6961 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6963 then .degree 2 2
 else (bif Nat.ble i 6964 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 6968 then (bif Nat.ble i 6966 then .degree 2 2
 else (bif Nat.ble i 6967 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6969 then .degree 2 2
 else (bif Nat.ble i 6970 then .degree 2 2
 else .degree 2 2))))
 else (bif Nat.ble i 6977 then (bif Nat.ble i 6974 then (bif Nat.ble i 6972 then .degree 2 2
 else (bif Nat.ble i 6973 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6975 then .degree 2 2
 else (bif Nat.ble i 6976 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 6980 then (bif Nat.ble i 6978 then .degree 2 2
 else (bif Nat.ble i 6979 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6981 then .degree 2 2
 else (bif Nat.ble i 6982 then .degree 2 2
 else .degree 2 2)))))
 else (bif Nat.ble i 6995 then (bif Nat.ble i 6989 then (bif Nat.ble i 6986 then (bif Nat.ble i 6984 then .degree 2 2
 else (bif Nat.ble i 6985 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6987 then .degree 2 2
 else (bif Nat.ble i 6988 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 6992 then (bif Nat.ble i 6990 then .degree 2 2
 else (bif Nat.ble i 6991 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6993 then .degree 2 2
 else (bif Nat.ble i 6994 then .degree 2 2
 else .degree 2 2))))
 else (bif Nat.ble i 7001 then (bif Nat.ble i 6998 then (bif Nat.ble i 6996 then .degree 2 2
 else (bif Nat.ble i 6997 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 6999 then .degree 2 2
 else (bif Nat.ble i 7000 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 7004 then (bif Nat.ble i 7002 then .degree 2 2
 else (bif Nat.ble i 7003 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 7005 then .degree 2 2
 else (bif Nat.ble i 7006 then .degree 2 2
 else .degree 2 2))))))

private def why864 (i : Nat) : Reason :=
 (bif Nat.ble i 7031 then (bif Nat.ble i 7019 then (bif Nat.ble i 7013 then (bif Nat.ble i 7010 then (bif Nat.ble i 7008 then .degree 2 2
 else (bif Nat.ble i 7009 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 7011 then .degree 2 2
 else (bif Nat.ble i 7012 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 7016 then (bif Nat.ble i 7014 then .degree 2 2
 else (bif Nat.ble i 7015 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 7017 then .degree 2 2
 else (bif Nat.ble i 7018 then .degree 2 2
 else .degree 2 2))))
 else (bif Nat.ble i 7025 then (bif Nat.ble i 7022 then (bif Nat.ble i 7020 then .degree 2 2
 else (bif Nat.ble i 7021 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 7023 then .degree 2 2
 else (bif Nat.ble i 7024 then .degree 2 2
 else .degree 2 2)))
 else (bif Nat.ble i 7028 then (bif Nat.ble i 7026 then .degree 2 2
 else (bif Nat.ble i 7027 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 7029 then .degree 2 2
 else (bif Nat.ble i 7030 then .degree 2 2
 else .degree 2 2)))))
 else (bif Nat.ble i 7043 then (bif Nat.ble i 7037 then (bif Nat.ble i 7034 then (bif Nat.ble i 7032 then .degree 2 2
 else (bif Nat.ble i 7033 then .degree 2 2
 else .degree 2 2))
 else (bif Nat.ble i 7035 then .degree 2 3
 else (bif Nat.ble i 7036 then .degree 2 3
 else .degree 2 3)))
 else (bif Nat.ble i 7040 then (bif Nat.ble i 7038 then .degree 2 3
 else (bif Nat.ble i 7039 then .degree 2 3
 else .degree 2 3))
 else (bif Nat.ble i 7041 then .degree 2 3
 else (bif Nat.ble i 7042 then .degree 2 3
 else .degree 2 3))))
 else (bif Nat.ble i 7049 then (bif Nat.ble i 7046 then (bif Nat.ble i 7044 then .degree 2 3
 else (bif Nat.ble i 7045 then .degree 2 3
 else .degree 2 3))
 else (bif Nat.ble i 7047 then .degree 2 3
 else (bif Nat.ble i 7048 then .degree 2 3
 else .degree 2 3)))
 else (bif Nat.ble i 7052 then (bif Nat.ble i 7050 then .degree 2 3
 else (bif Nat.ble i 7051 then .degree 2 3
 else .degree 2 3))
 else (bif Nat.ble i 7053 then .degree 2 3
 else (bif Nat.ble i 7054 then .degree 2 3
 else .degree 2 3))))))

private def why912 (i : Nat) : Reason :=
 (bif Nat.ble i 7079 then (bif Nat.ble i 7067 then (bif Nat.ble i 7061 then (bif Nat.ble i 7058 then (bif Nat.ble i 7056 then .degree 2 3
 else (bif Nat.ble i 7057 then .degree 2 3
 else .degree 2 3))
 else (bif Nat.ble i 7059 then .degree 2 3
 else (bif Nat.ble i 7060 then .degree 2 3
 else .degree 2 3)))
 else (bif Nat.ble i 7064 then (bif Nat.ble i 7062 then .degree 2 3
 else (bif Nat.ble i 7063 then .degree 2 3
 else .degree 2 4))
 else (bif Nat.ble i 7065 then .degree 2 4
 else (bif Nat.ble i 7066 then .degree 2 4
 else .degree 2 4))))
 else (bif Nat.ble i 7073 then (bif Nat.ble i 7070 then (bif Nat.ble i 7068 then .degree 2 4
 else (bif Nat.ble i 7069 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7071 then .degree 2 4
 else (bif Nat.ble i 7072 then .degree 2 4
 else .degree 2 4)))
 else (bif Nat.ble i 7076 then (bif Nat.ble i 7074 then .degree 2 4
 else (bif Nat.ble i 7075 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7077 then .degree 2 4
 else (bif Nat.ble i 7078 then .degree 2 4
 else .degree 2 4)))))
 else (bif Nat.ble i 7091 then (bif Nat.ble i 7085 then (bif Nat.ble i 7082 then (bif Nat.ble i 7080 then .degree 2 4
 else (bif Nat.ble i 7081 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7083 then .degree 2 4
 else (bif Nat.ble i 7084 then .degree 2 4
 else .degree 2 4)))
 else (bif Nat.ble i 7088 then (bif Nat.ble i 7086 then .degree 2 4
 else (bif Nat.ble i 7087 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7089 then .degree 2 4
 else (bif Nat.ble i 7090 then .degree 2 4
 else .degree 2 4))))
 else (bif Nat.ble i 7097 then (bif Nat.ble i 7094 then (bif Nat.ble i 7092 then .degree 2 4
 else (bif Nat.ble i 7093 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7095 then .degree 2 4
 else (bif Nat.ble i 7096 then .degree 2 4
 else .degree 2 4)))
 else (bif Nat.ble i 7100 then (bif Nat.ble i 7098 then .degree 2 4
 else (bif Nat.ble i 7099 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7101 then .degree 2 4
 else (bif Nat.ble i 7102 then .degree 2 4
 else .degree 2 4))))))

private def why960 (i : Nat) : Reason :=
 (bif Nat.ble i 7127 then (bif Nat.ble i 7115 then (bif Nat.ble i 7109 then (bif Nat.ble i 7106 then (bif Nat.ble i 7104 then .degree 2 4
 else (bif Nat.ble i 7105 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7107 then .degree 2 4
 else (bif Nat.ble i 7108 then .degree 2 4
 else .degree 2 4)))
 else (bif Nat.ble i 7112 then (bif Nat.ble i 7110 then .degree 2 4
 else (bif Nat.ble i 7111 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7113 then .degree 2 4
 else (bif Nat.ble i 7114 then .degree 2 4
 else .degree 2 4))))
 else (bif Nat.ble i 7121 then (bif Nat.ble i 7118 then (bif Nat.ble i 7116 then .degree 2 4
 else (bif Nat.ble i 7117 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7119 then .degree 2 4
 else (bif Nat.ble i 7120 then .degree 2 4
 else .degree 2 4)))
 else (bif Nat.ble i 7124 then (bif Nat.ble i 7122 then .degree 2 4
 else (bif Nat.ble i 7123 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7125 then .degree 2 4
 else (bif Nat.ble i 7126 then .degree 2 4
 else .degree 2 4)))))
 else (bif Nat.ble i 7139 then (bif Nat.ble i 7133 then (bif Nat.ble i 7130 then (bif Nat.ble i 7128 then .degree 2 4
 else (bif Nat.ble i 7129 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7131 then .degree 2 4
 else (bif Nat.ble i 7132 then .degree 2 4
 else .degree 2 4)))
 else (bif Nat.ble i 7136 then (bif Nat.ble i 7134 then .degree 2 4
 else (bif Nat.ble i 7135 then .degree 2 4
 else .degree 2 4))
 else (bif Nat.ble i 7137 then .degree 2 4
 else (bif Nat.ble i 7138 then .degree 2 4
 else .orderD 2 3 false))))
 else (bif Nat.ble i 7145 then (bif Nat.ble i 7142 then (bif Nat.ble i 7140 then .exclusive 2
 else (bif Nat.ble i 7141 then .double 2 0 false
 else .double 2 0 false))
 else (bif Nat.ble i 7143 then .double 2 0 false
 else (bif Nat.ble i 7144 then .double 2 0 false
 else .double 2 0 false)))
 else (bif Nat.ble i 7148 then (bif Nat.ble i 7146 then .double 2 0 false
 else (bif Nat.ble i 7147 then .double 2 0 true
 else .double 2 0 true))
 else (bif Nat.ble i 7149 then .double 2 0 true
 else (bif Nat.ble i 7150 then .double 2 1 false
 else .double 2 1 false))))))

private def why1008 (i : Nat) : Reason :=
 (bif Nat.ble i 7175 then (bif Nat.ble i 7163 then (bif Nat.ble i 7157 then (bif Nat.ble i 7154 then (bif Nat.ble i 7152 then .double 2 1 false
 else (bif Nat.ble i 7153 then .double 2 1 false
 else .double 2 1 false))
 else (bif Nat.ble i 7155 then .double 2 1 false
 else (bif Nat.ble i 7156 then .double 2 1 true
 else .double 2 1 true)))
 else (bif Nat.ble i 7160 then (bif Nat.ble i 7158 then .double 2 1 true
 else (bif Nat.ble i 7159 then .double 2 1 true
 else .double 2 2 false))
 else (bif Nat.ble i 7161 then .double 2 2 false
 else (bif Nat.ble i 7162 then .double 2 2 false
 else .double 2 2 false))))
 else (bif Nat.ble i 7169 then (bif Nat.ble i 7166 then (bif Nat.ble i 7164 then .double 2 2 false
 else (bif Nat.ble i 7165 then .double 2 2 false
 else .double 2 2 true))
 else (bif Nat.ble i 7167 then .double 2 2 true
 else (bif Nat.ble i 7168 then .double 2 2 true
 else .double 2 2 true)))
 else (bif Nat.ble i 7172 then (bif Nat.ble i 7170 then .double 2 3 false
 else (bif Nat.ble i 7171 then .double 2 3 false
 else .double 2 3 false))
 else (bif Nat.ble i 7173 then .double 2 3 false
 else (bif Nat.ble i 7174 then .double 2 3 false
 else .double 2 3 false)))))
 else (bif Nat.ble i 7187 then (bif Nat.ble i 7181 then (bif Nat.ble i 7178 then (bif Nat.ble i 7176 then .double 2 3 true
 else (bif Nat.ble i 7177 then .double 2 3 true
 else .double 2 3 true))
 else (bif Nat.ble i 7179 then .double 2 3 true
 else (bif Nat.ble i 7180 then .room 2 0
 else .room 2 0)))
 else (bif Nat.ble i 7184 then (bif Nat.ble i 7182 then .room 2 0
 else (bif Nat.ble i 7183 then .room 2 0
 else .room 2 1))
 else (bif Nat.ble i 7185 then .room 2 1
 else (bif Nat.ble i 7186 then .room 2 1
 else .room 2 1))))
 else (bif Nat.ble i 7193 then (bif Nat.ble i 7190 then (bif Nat.ble i 7188 then .room 2 1
 else (bif Nat.ble i 7189 then .room 2 1
 else .degree 3 0))
 else (bif Nat.ble i 7191 then .degree 3 2
 else (bif Nat.ble i 7192 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7196 then (bif Nat.ble i 7194 then .degree 3 2
 else (bif Nat.ble i 7195 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7197 then .degree 3 2
 else (bif Nat.ble i 7198 then .degree 3 2
 else .degree 3 2))))))

private def why1056 (i : Nat) : Reason :=
 (bif Nat.ble i 7223 then (bif Nat.ble i 7211 then (bif Nat.ble i 7205 then (bif Nat.ble i 7202 then (bif Nat.ble i 7200 then .degree 3 2
 else (bif Nat.ble i 7201 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7203 then .degree 3 2
 else (bif Nat.ble i 7204 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7208 then (bif Nat.ble i 7206 then .degree 3 2
 else (bif Nat.ble i 7207 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7209 then .degree 3 2
 else (bif Nat.ble i 7210 then .degree 3 2
 else .degree 3 2))))
 else (bif Nat.ble i 7217 then (bif Nat.ble i 7214 then (bif Nat.ble i 7212 then .degree 3 2
 else (bif Nat.ble i 7213 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7215 then .degree 3 2
 else (bif Nat.ble i 7216 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7220 then (bif Nat.ble i 7218 then .degree 3 2
 else (bif Nat.ble i 7219 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7221 then .degree 3 2
 else (bif Nat.ble i 7222 then .degree 3 2
 else .degree 3 2)))))
 else (bif Nat.ble i 7235 then (bif Nat.ble i 7229 then (bif Nat.ble i 7226 then (bif Nat.ble i 7224 then .degree 3 2
 else (bif Nat.ble i 7225 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7227 then .degree 3 2
 else (bif Nat.ble i 7228 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7232 then (bif Nat.ble i 7230 then .degree 3 2
 else (bif Nat.ble i 7231 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7233 then .degree 3 2
 else (bif Nat.ble i 7234 then .degree 3 2
 else .degree 3 2))))
 else (bif Nat.ble i 7241 then (bif Nat.ble i 7238 then (bif Nat.ble i 7236 then .degree 3 2
 else (bif Nat.ble i 7237 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7239 then .degree 3 2
 else (bif Nat.ble i 7240 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7244 then (bif Nat.ble i 7242 then .degree 3 2
 else (bif Nat.ble i 7243 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7245 then .degree 3 2
 else (bif Nat.ble i 7246 then .degree 3 2
 else .degree 3 2))))))

private def why1104 (i : Nat) : Reason :=
 (bif Nat.ble i 7271 then (bif Nat.ble i 7259 then (bif Nat.ble i 7253 then (bif Nat.ble i 7250 then (bif Nat.ble i 7248 then .degree 3 2
 else (bif Nat.ble i 7249 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7251 then .degree 3 2
 else (bif Nat.ble i 7252 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7256 then (bif Nat.ble i 7254 then .degree 3 2
 else (bif Nat.ble i 7255 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7257 then .degree 3 2
 else (bif Nat.ble i 7258 then .degree 3 2
 else .degree 3 2))))
 else (bif Nat.ble i 7265 then (bif Nat.ble i 7262 then (bif Nat.ble i 7260 then .degree 3 2
 else (bif Nat.ble i 7261 then .degree 3 2
 else .degree 3 2))
 else (bif Nat.ble i 7263 then .degree 3 2
 else (bif Nat.ble i 7264 then .degree 3 2
 else .degree 3 2)))
 else (bif Nat.ble i 7268 then (bif Nat.ble i 7266 then .degree 3 2
 else (bif Nat.ble i 7267 then .degree 3 2
 else .degree 3 3))
 else (bif Nat.ble i 7269 then .degree 3 3
 else (bif Nat.ble i 7270 then .degree 3 3
 else .degree 3 3)))))
 else (bif Nat.ble i 7283 then (bif Nat.ble i 7277 then (bif Nat.ble i 7274 then (bif Nat.ble i 7272 then .degree 3 3
 else (bif Nat.ble i 7273 then .degree 3 3
 else .degree 3 3))
 else (bif Nat.ble i 7275 then .degree 3 3
 else (bif Nat.ble i 7276 then .degree 3 3
 else .degree 3 3)))
 else (bif Nat.ble i 7280 then (bif Nat.ble i 7278 then .degree 3 3
 else (bif Nat.ble i 7279 then .degree 3 3
 else .degree 3 3))
 else (bif Nat.ble i 7281 then .degree 3 3
 else (bif Nat.ble i 7282 then .degree 3 3
 else .degree 3 3))))
 else (bif Nat.ble i 7289 then (bif Nat.ble i 7286 then (bif Nat.ble i 7284 then .degree 3 3
 else (bif Nat.ble i 7285 then .degree 3 3
 else .degree 3 3))
 else (bif Nat.ble i 7287 then .degree 3 3
 else (bif Nat.ble i 7288 then .degree 3 3
 else .degree 3 3)))
 else (bif Nat.ble i 7292 then (bif Nat.ble i 7290 then .degree 3 3
 else (bif Nat.ble i 7291 then .degree 3 3
 else .degree 3 3))
 else (bif Nat.ble i 7293 then .degree 3 3
 else (bif Nat.ble i 7294 then .degree 3 3
 else .degree 3 3))))))

private def why1152 (i : Nat) : Reason :=
 (bif Nat.ble i 7319 then (bif Nat.ble i 7307 then (bif Nat.ble i 7301 then (bif Nat.ble i 7298 then (bif Nat.ble i 7296 then .degree 3 3
 else (bif Nat.ble i 7297 then .degree 3 3
 else .degree 3 3))
 else (bif Nat.ble i 7299 then .degree 3 3
 else (bif Nat.ble i 7300 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7304 then (bif Nat.ble i 7302 then .degree 3 4
 else (bif Nat.ble i 7303 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7305 then .degree 3 4
 else (bif Nat.ble i 7306 then .degree 3 4
 else .degree 3 4))))
 else (bif Nat.ble i 7313 then (bif Nat.ble i 7310 then (bif Nat.ble i 7308 then .degree 3 4
 else (bif Nat.ble i 7309 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7311 then .degree 3 4
 else (bif Nat.ble i 7312 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7316 then (bif Nat.ble i 7314 then .degree 3 4
 else (bif Nat.ble i 7315 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7317 then .degree 3 4
 else (bif Nat.ble i 7318 then .degree 3 4
 else .degree 3 4)))))
 else (bif Nat.ble i 7331 then (bif Nat.ble i 7325 then (bif Nat.ble i 7322 then (bif Nat.ble i 7320 then .degree 3 4
 else (bif Nat.ble i 7321 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7323 then .degree 3 4
 else (bif Nat.ble i 7324 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7328 then (bif Nat.ble i 7326 then .degree 3 4
 else (bif Nat.ble i 7327 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7329 then .degree 3 4
 else (bif Nat.ble i 7330 then .degree 3 4
 else .degree 3 4))))
 else (bif Nat.ble i 7337 then (bif Nat.ble i 7334 then (bif Nat.ble i 7332 then .degree 3 4
 else (bif Nat.ble i 7333 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7335 then .degree 3 4
 else (bif Nat.ble i 7336 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7340 then (bif Nat.ble i 7338 then .degree 3 4
 else (bif Nat.ble i 7339 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7341 then .degree 3 4
 else (bif Nat.ble i 7342 then .degree 3 4
 else .degree 3 4))))))

private def why1200 (i : Nat) : Reason :=
 (bif Nat.ble i 7367 then (bif Nat.ble i 7355 then (bif Nat.ble i 7349 then (bif Nat.ble i 7346 then (bif Nat.ble i 7344 then .degree 3 4
 else (bif Nat.ble i 7345 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7347 then .degree 3 4
 else (bif Nat.ble i 7348 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7352 then (bif Nat.ble i 7350 then .degree 3 4
 else (bif Nat.ble i 7351 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7353 then .degree 3 4
 else (bif Nat.ble i 7354 then .degree 3 4
 else .degree 3 4))))
 else (bif Nat.ble i 7361 then (bif Nat.ble i 7358 then (bif Nat.ble i 7356 then .degree 3 4
 else (bif Nat.ble i 7357 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7359 then .degree 3 4
 else (bif Nat.ble i 7360 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7364 then (bif Nat.ble i 7362 then .degree 3 4
 else (bif Nat.ble i 7363 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7365 then .degree 3 4
 else (bif Nat.ble i 7366 then .degree 3 4
 else .degree 3 4)))))
 else (bif Nat.ble i 7379 then (bif Nat.ble i 7373 then (bif Nat.ble i 7370 then (bif Nat.ble i 7368 then .degree 3 4
 else (bif Nat.ble i 7369 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7371 then .degree 3 4
 else (bif Nat.ble i 7372 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7376 then (bif Nat.ble i 7374 then .degree 3 4
 else (bif Nat.ble i 7375 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7377 then .degree 3 4
 else (bif Nat.ble i 7378 then .degree 3 4
 else .degree 3 4))))
 else (bif Nat.ble i 7385 then (bif Nat.ble i 7382 then (bif Nat.ble i 7380 then .degree 3 4
 else (bif Nat.ble i 7381 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7383 then .degree 3 4
 else (bif Nat.ble i 7384 then .degree 3 4
 else .degree 3 4)))
 else (bif Nat.ble i 7388 then (bif Nat.ble i 7386 then .degree 3 4
 else (bif Nat.ble i 7387 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7389 then .degree 3 4
 else (bif Nat.ble i 7390 then .degree 3 4
 else .degree 3 4))))))

private def why1248 (i : Nat) : Reason :=
 (bif Nat.ble i 7415 then (bif Nat.ble i 7403 then (bif Nat.ble i 7397 then (bif Nat.ble i 7394 then (bif Nat.ble i 7392 then .degree 3 4
 else (bif Nat.ble i 7393 then .degree 3 4
 else .degree 3 4))
 else (bif Nat.ble i 7395 then .degree 3 4
 else (bif Nat.ble i 7396 then .degree 3 4
 else .orderD 3 4 false)))
 else (bif Nat.ble i 7400 then (bif Nat.ble i 7398 then .exclusive 3
 else (bif Nat.ble i 7399 then .double 3 0 false
 else .double 3 0 false))
 else (bif Nat.ble i 7401 then .double 3 0 false
 else (bif Nat.ble i 7402 then .double 3 0 false
 else .double 3 0 false))))
 else (bif Nat.ble i 7409 then (bif Nat.ble i 7406 then (bif Nat.ble i 7404 then .double 3 0 false
 else (bif Nat.ble i 7405 then .double 3 0 true
 else .double 3 0 true))
 else (bif Nat.ble i 7407 then .double 3 0 true
 else (bif Nat.ble i 7408 then .double 3 0 true
 else .double 3 1 false)))
 else (bif Nat.ble i 7412 then (bif Nat.ble i 7410 then .double 3 1 false
 else (bif Nat.ble i 7411 then .double 3 1 false
 else .double 3 1 false))
 else (bif Nat.ble i 7413 then .double 3 1 false
 else (bif Nat.ble i 7414 then .double 3 1 false
 else .double 3 1 true)))))
 else (bif Nat.ble i 7427 then (bif Nat.ble i 7421 then (bif Nat.ble i 7418 then (bif Nat.ble i 7416 then .double 3 1 true
 else (bif Nat.ble i 7417 then .double 3 1 true
 else .double 3 1 true))
 else (bif Nat.ble i 7419 then .double 3 2 false
 else (bif Nat.ble i 7420 then .double 3 2 false
 else .double 3 2 false)))
 else (bif Nat.ble i 7424 then (bif Nat.ble i 7422 then .double 3 2 false
 else (bif Nat.ble i 7423 then .double 3 2 false
 else .double 3 2 false))
 else (bif Nat.ble i 7425 then .double 3 2 true
 else (bif Nat.ble i 7426 then .double 3 2 true
 else .double 3 2 true))))
 else (bif Nat.ble i 7433 then (bif Nat.ble i 7430 then (bif Nat.ble i 7428 then .double 3 2 true
 else (bif Nat.ble i 7429 then .double 3 3 false
 else .double 3 3 false))
 else (bif Nat.ble i 7431 then .double 3 3 false
 else (bif Nat.ble i 7432 then .double 3 3 false
 else .double 3 3 false)))
 else (bif Nat.ble i 7436 then (bif Nat.ble i 7434 then .double 3 3 false
 else (bif Nat.ble i 7435 then .double 3 3 true
 else .double 3 3 true))
 else (bif Nat.ble i 7437 then .double 3 3 true
 else (bif Nat.ble i 7438 then .room 3 0
 else .room 3 0))))))

private def why1296 (i : Nat) : Reason :=
 (bif Nat.ble i 7463 then (bif Nat.ble i 7451 then (bif Nat.ble i 7445 then (bif Nat.ble i 7442 then (bif Nat.ble i 7440 then .room 3 0
 else (bif Nat.ble i 7441 then .room 3 0
 else .room 3 1))
 else (bif Nat.ble i 7443 then .room 3 1
 else (bif Nat.ble i 7444 then .room 3 1
 else .room 3 1)))
 else (bif Nat.ble i 7448 then (bif Nat.ble i 7446 then .room 3 1
 else (bif Nat.ble i 7447 then .room 3 1
 else .degree 4 2))
 else (bif Nat.ble i 7449 then .degree 4 2
 else (bif Nat.ble i 7450 then .degree 4 2
 else .degree 4 2))))
 else (bif Nat.ble i 7457 then (bif Nat.ble i 7454 then (bif Nat.ble i 7452 then .degree 4 2
 else (bif Nat.ble i 7453 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7455 then .degree 4 2
 else (bif Nat.ble i 7456 then .degree 4 2
 else .degree 4 2)))
 else (bif Nat.ble i 7460 then (bif Nat.ble i 7458 then .degree 4 2
 else (bif Nat.ble i 7459 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7461 then .degree 4 2
 else (bif Nat.ble i 7462 then .degree 4 2
 else .degree 4 2)))))
 else (bif Nat.ble i 7475 then (bif Nat.ble i 7469 then (bif Nat.ble i 7466 then (bif Nat.ble i 7464 then .degree 4 2
 else (bif Nat.ble i 7465 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7467 then .degree 4 2
 else (bif Nat.ble i 7468 then .degree 4 2
 else .degree 4 2)))
 else (bif Nat.ble i 7472 then (bif Nat.ble i 7470 then .degree 4 2
 else (bif Nat.ble i 7471 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7473 then .degree 4 2
 else (bif Nat.ble i 7474 then .degree 4 2
 else .degree 4 2))))
 else (bif Nat.ble i 7481 then (bif Nat.ble i 7478 then (bif Nat.ble i 7476 then .degree 4 2
 else (bif Nat.ble i 7477 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7479 then .degree 4 2
 else (bif Nat.ble i 7480 then .degree 4 2
 else .degree 4 2)))
 else (bif Nat.ble i 7484 then (bif Nat.ble i 7482 then .degree 4 2
 else (bif Nat.ble i 7483 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7485 then .degree 4 2
 else (bif Nat.ble i 7486 then .degree 4 2
 else .degree 4 2))))))

private def why1344 (i : Nat) : Reason :=
 (bif Nat.ble i 7511 then (bif Nat.ble i 7499 then (bif Nat.ble i 7493 then (bif Nat.ble i 7490 then (bif Nat.ble i 7488 then .degree 4 2
 else (bif Nat.ble i 7489 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7491 then .degree 4 2
 else (bif Nat.ble i 7492 then .degree 4 2
 else .degree 4 2)))
 else (bif Nat.ble i 7496 then (bif Nat.ble i 7494 then .degree 4 2
 else (bif Nat.ble i 7495 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7497 then .degree 4 2
 else (bif Nat.ble i 7498 then .degree 4 2
 else .degree 4 2))))
 else (bif Nat.ble i 7505 then (bif Nat.ble i 7502 then (bif Nat.ble i 7500 then .degree 4 2
 else (bif Nat.ble i 7501 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7503 then .degree 4 2
 else (bif Nat.ble i 7504 then .degree 4 2
 else .degree 4 2)))
 else (bif Nat.ble i 7508 then (bif Nat.ble i 7506 then .degree 4 2
 else (bif Nat.ble i 7507 then .degree 4 2
 else .degree 4 2))
 else (bif Nat.ble i 7509 then .degree 4 2
 else (bif Nat.ble i 7510 then .degree 4 3
 else .degree 4 3)))))
 else (bif Nat.ble i 7523 then (bif Nat.ble i 7517 then (bif Nat.ble i 7514 then (bif Nat.ble i 7512 then .degree 4 3
 else (bif Nat.ble i 7513 then .degree 4 3
 else .degree 4 3))
 else (bif Nat.ble i 7515 then .degree 4 3
 else (bif Nat.ble i 7516 then .degree 4 3
 else .degree 4 3)))
 else (bif Nat.ble i 7520 then (bif Nat.ble i 7518 then .degree 4 3
 else (bif Nat.ble i 7519 then .degree 4 3
 else .degree 4 3))
 else (bif Nat.ble i 7521 then .degree 4 3
 else (bif Nat.ble i 7522 then .degree 4 3
 else .degree 4 3))))
 else (bif Nat.ble i 7529 then (bif Nat.ble i 7526 then (bif Nat.ble i 7524 then .degree 4 3
 else (bif Nat.ble i 7525 then .degree 4 3
 else .degree 4 3))
 else (bif Nat.ble i 7527 then .degree 4 3
 else (bif Nat.ble i 7528 then .degree 4 3
 else .degree 4 3)))
 else (bif Nat.ble i 7532 then (bif Nat.ble i 7530 then .degree 4 3
 else (bif Nat.ble i 7531 then .degree 4 3
 else .degree 4 4))
 else (bif Nat.ble i 7533 then .degree 4 4
 else (bif Nat.ble i 7534 then .degree 4 4
 else .degree 4 4))))))

private def why1392 (i : Nat) : Reason :=
 (bif Nat.ble i 7559 then (bif Nat.ble i 7547 then (bif Nat.ble i 7541 then (bif Nat.ble i 7538 then (bif Nat.ble i 7536 then .degree 4 4
 else (bif Nat.ble i 7537 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7539 then .degree 4 4
 else (bif Nat.ble i 7540 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7544 then (bif Nat.ble i 7542 then .degree 4 4
 else (bif Nat.ble i 7543 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7545 then .degree 4 4
 else (bif Nat.ble i 7546 then .degree 4 4
 else .degree 4 4))))
 else (bif Nat.ble i 7553 then (bif Nat.ble i 7550 then (bif Nat.ble i 7548 then .degree 4 4
 else (bif Nat.ble i 7549 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7551 then .degree 4 4
 else (bif Nat.ble i 7552 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7556 then (bif Nat.ble i 7554 then .degree 4 4
 else (bif Nat.ble i 7555 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7557 then .degree 4 4
 else (bif Nat.ble i 7558 then .degree 4 4
 else .degree 4 4)))))
 else (bif Nat.ble i 7571 then (bif Nat.ble i 7565 then (bif Nat.ble i 7562 then (bif Nat.ble i 7560 then .degree 4 4
 else (bif Nat.ble i 7561 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7563 then .degree 4 4
 else (bif Nat.ble i 7564 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7568 then (bif Nat.ble i 7566 then .degree 4 4
 else (bif Nat.ble i 7567 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7569 then .degree 4 4
 else (bif Nat.ble i 7570 then .degree 4 4
 else .degree 4 4))))
 else (bif Nat.ble i 7577 then (bif Nat.ble i 7574 then (bif Nat.ble i 7572 then .degree 4 4
 else (bif Nat.ble i 7573 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7575 then .degree 4 4
 else (bif Nat.ble i 7576 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7580 then (bif Nat.ble i 7578 then .degree 4 4
 else (bif Nat.ble i 7579 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7581 then .degree 4 4
 else (bif Nat.ble i 7582 then .degree 4 4
 else .degree 4 4))))))

private def why1440 (i : Nat) : Reason :=
 (bif Nat.ble i 7607 then (bif Nat.ble i 7595 then (bif Nat.ble i 7589 then (bif Nat.ble i 7586 then (bif Nat.ble i 7584 then .degree 4 4
 else (bif Nat.ble i 7585 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7587 then .degree 4 4
 else (bif Nat.ble i 7588 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7592 then (bif Nat.ble i 7590 then .degree 4 4
 else (bif Nat.ble i 7591 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7593 then .degree 4 4
 else (bif Nat.ble i 7594 then .degree 4 4
 else .degree 4 4))))
 else (bif Nat.ble i 7601 then (bif Nat.ble i 7598 then (bif Nat.ble i 7596 then .degree 4 4
 else (bif Nat.ble i 7597 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7599 then .degree 4 4
 else (bif Nat.ble i 7600 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7604 then (bif Nat.ble i 7602 then .degree 4 4
 else (bif Nat.ble i 7603 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7605 then .degree 4 4
 else (bif Nat.ble i 7606 then .degree 4 4
 else .degree 4 4)))))
 else (bif Nat.ble i 7619 then (bif Nat.ble i 7613 then (bif Nat.ble i 7610 then (bif Nat.ble i 7608 then .degree 4 4
 else (bif Nat.ble i 7609 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7611 then .degree 4 4
 else (bif Nat.ble i 7612 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7616 then (bif Nat.ble i 7614 then .degree 4 4
 else (bif Nat.ble i 7615 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7617 then .degree 4 4
 else (bif Nat.ble i 7618 then .degree 4 4
 else .degree 4 4))))
 else (bif Nat.ble i 7625 then (bif Nat.ble i 7622 then (bif Nat.ble i 7620 then .degree 4 4
 else (bif Nat.ble i 7621 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7623 then .degree 4 4
 else (bif Nat.ble i 7624 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7628 then (bif Nat.ble i 7626 then .degree 4 4
 else (bif Nat.ble i 7627 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7629 then .degree 4 4
 else (bif Nat.ble i 7630 then .degree 4 4
 else .degree 4 4))))))

private def why1488 (i : Nat) : Reason :=
 (bif Nat.ble i 7655 then (bif Nat.ble i 7643 then (bif Nat.ble i 7637 then (bif Nat.ble i 7634 then (bif Nat.ble i 7632 then .degree 4 4
 else (bif Nat.ble i 7633 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7635 then .degree 4 4
 else (bif Nat.ble i 7636 then .degree 4 4
 else .degree 4 4)))
 else (bif Nat.ble i 7640 then (bif Nat.ble i 7638 then .degree 4 4
 else (bif Nat.ble i 7639 then .degree 4 4
 else .degree 4 4))
 else (bif Nat.ble i 7641 then .degree 4 4
 else (bif Nat.ble i 7642 then .degree 4 4
 else .degree 4 4))))
 else (bif Nat.ble i 7649 then (bif Nat.ble i 7646 then (bif Nat.ble i 7644 then .orderD 4 5 false
 else (bif Nat.ble i 7645 then .orderD 4 5 true
 else .exclusive 4))
 else (bif Nat.ble i 7647 then .double 4 0 false
 else (bif Nat.ble i 7648 then .double 4 0 false
 else .double 4 0 false)))
 else (bif Nat.ble i 7652 then (bif Nat.ble i 7650 then .double 4 0 false
 else (bif Nat.ble i 7651 then .double 4 0 false
 else .double 4 0 false))
 else (bif Nat.ble i 7653 then .double 4 0 true
 else (bif Nat.ble i 7654 then .double 4 0 true
 else .double 4 0 true)))))
 else (bif Nat.ble i 7667 then (bif Nat.ble i 7661 then (bif Nat.ble i 7658 then (bif Nat.ble i 7656 then .double 4 0 true
 else (bif Nat.ble i 7657 then .double 4 1 false
 else .double 4 1 false))
 else (bif Nat.ble i 7659 then .double 4 1 false
 else (bif Nat.ble i 7660 then .double 4 1 false
 else .double 4 1 false)))
 else (bif Nat.ble i 7664 then (bif Nat.ble i 7662 then .double 4 1 false
 else (bif Nat.ble i 7663 then .double 4 1 true
 else .double 4 1 true))
 else (bif Nat.ble i 7665 then .double 4 1 true
 else (bif Nat.ble i 7666 then .double 4 1 true
 else .double 4 2 false))))
 else (bif Nat.ble i 7673 then (bif Nat.ble i 7670 then (bif Nat.ble i 7668 then .double 4 2 false
 else (bif Nat.ble i 7669 then .double 4 2 false
 else .double 4 2 false))
 else (bif Nat.ble i 7671 then .double 4 2 false
 else (bif Nat.ble i 7672 then .double 4 2 false
 else .double 4 2 true)))
 else (bif Nat.ble i 7676 then (bif Nat.ble i 7674 then .double 4 2 true
 else (bif Nat.ble i 7675 then .double 4 2 true
 else .double 4 2 true))
 else (bif Nat.ble i 7677 then .double 4 3 false
 else (bif Nat.ble i 7678 then .double 4 3 false
 else .double 4 3 false))))))

private def why1536 (i : Nat) : Reason :=
 (bif Nat.ble i 7703 then (bif Nat.ble i 7691 then (bif Nat.ble i 7685 then (bif Nat.ble i 7682 then (bif Nat.ble i 7680 then .double 4 3 false
 else (bif Nat.ble i 7681 then .double 4 3 false
 else .double 4 3 false))
 else (bif Nat.ble i 7683 then .double 4 3 true
 else (bif Nat.ble i 7684 then .double 4 3 true
 else .room 4 0)))
 else (bif Nat.ble i 7688 then (bif Nat.ble i 7686 then .room 4 0
 else (bif Nat.ble i 7687 then .room 4 0
 else .room 4 1))
 else (bif Nat.ble i 7689 then .room 4 1
 else (bif Nat.ble i 7690 then .room 4 1
 else .room 4 1))))
 else (bif Nat.ble i 7697 then (bif Nat.ble i 7694 then (bif Nat.ble i 7692 then .room 4 1
 else (bif Nat.ble i 7693 then .room 4 1
 else .degree 5 1))
 else (bif Nat.ble i 7695 then .degree 5 2
 else (bif Nat.ble i 7696 then .degree 5 2
 else .degree 5 2)))
 else (bif Nat.ble i 7700 then (bif Nat.ble i 7698 then .degree 5 2
 else (bif Nat.ble i 7699 then .degree 5 2
 else .degree 5 2))
 else (bif Nat.ble i 7701 then .degree 5 2
 else (bif Nat.ble i 7702 then .degree 5 2
 else .degree 5 2)))))
 else (bif Nat.ble i 7715 then (bif Nat.ble i 7709 then (bif Nat.ble i 7706 then (bif Nat.ble i 7704 then .degree 5 2
 else (bif Nat.ble i 7705 then .degree 5 2
 else .degree 5 2))
 else (bif Nat.ble i 7707 then .degree 5 2
 else (bif Nat.ble i 7708 then .degree 5 2
 else .degree 5 2)))
 else (bif Nat.ble i 7712 then (bif Nat.ble i 7710 then .degree 5 2
 else (bif Nat.ble i 7711 then .degree 5 2
 else .degree 5 2))
 else (bif Nat.ble i 7713 then .degree 5 2
 else (bif Nat.ble i 7714 then .degree 5 2
 else .degree 5 2))))
 else (bif Nat.ble i 7721 then (bif Nat.ble i 7718 then (bif Nat.ble i 7716 then .degree 5 2
 else (bif Nat.ble i 7717 then .degree 5 2
 else .degree 5 2))
 else (bif Nat.ble i 7719 then .degree 5 2
 else (bif Nat.ble i 7720 then .degree 5 2
 else .degree 5 2)))
 else (bif Nat.ble i 7724 then (bif Nat.ble i 7722 then .degree 5 2
 else (bif Nat.ble i 7723 then .degree 5 2
 else .degree 5 2))
 else (bif Nat.ble i 7725 then .degree 5 2
 else (bif Nat.ble i 7726 then .degree 5 2
 else .degree 5 2))))))

private def why1584 (i : Nat) : Reason :=
 (bif Nat.ble i 7751 then (bif Nat.ble i 7739 then (bif Nat.ble i 7733 then (bif Nat.ble i 7730 then (bif Nat.ble i 7728 then .degree 5 2
 else (bif Nat.ble i 7729 then .degree 5 2
 else .degree 5 2))
 else (bif Nat.ble i 7731 then .degree 5 3
 else (bif Nat.ble i 7732 then .degree 5 3
 else .degree 5 3)))
 else (bif Nat.ble i 7736 then (bif Nat.ble i 7734 then .degree 5 3
 else (bif Nat.ble i 7735 then .degree 5 3
 else .degree 5 3))
 else (bif Nat.ble i 7737 then .degree 5 3
 else (bif Nat.ble i 7738 then .degree 5 3
 else .degree 5 3))))
 else (bif Nat.ble i 7745 then (bif Nat.ble i 7742 then (bif Nat.ble i 7740 then .degree 5 3
 else (bif Nat.ble i 7741 then .degree 5 3
 else .degree 5 3))
 else (bif Nat.ble i 7743 then .degree 5 3
 else (bif Nat.ble i 7744 then .degree 5 3
 else .degree 5 3)))
 else (bif Nat.ble i 7748 then (bif Nat.ble i 7746 then .degree 5 3
 else (bif Nat.ble i 7747 then .degree 5 3
 else .degree 5 3))
 else (bif Nat.ble i 7749 then .degree 5 3
 else (bif Nat.ble i 7750 then .degree 5 3
 else .degree 5 3)))))
 else (bif Nat.ble i 7763 then (bif Nat.ble i 7757 then (bif Nat.ble i 7754 then (bif Nat.ble i 7752 then .degree 5 3
 else (bif Nat.ble i 7753 then .degree 5 3
 else .degree 5 3))
 else (bif Nat.ble i 7755 then .degree 5 3
 else (bif Nat.ble i 7756 then .degree 5 3
 else .degree 5 3)))
 else (bif Nat.ble i 7760 then (bif Nat.ble i 7758 then .degree 5 3
 else (bif Nat.ble i 7759 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7761 then .degree 5 4
 else (bif Nat.ble i 7762 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7769 then (bif Nat.ble i 7766 then (bif Nat.ble i 7764 then .degree 5 4
 else (bif Nat.ble i 7765 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7767 then .degree 5 4
 else (bif Nat.ble i 7768 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7772 then (bif Nat.ble i 7770 then .degree 5 4
 else (bif Nat.ble i 7771 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7773 then .degree 5 4
 else (bif Nat.ble i 7774 then .degree 5 4
 else .degree 5 4))))))

private def why1632 (i : Nat) : Reason :=
 (bif Nat.ble i 7799 then (bif Nat.ble i 7787 then (bif Nat.ble i 7781 then (bif Nat.ble i 7778 then (bif Nat.ble i 7776 then .degree 5 4
 else (bif Nat.ble i 7777 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7779 then .degree 5 4
 else (bif Nat.ble i 7780 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7784 then (bif Nat.ble i 7782 then .degree 5 4
 else (bif Nat.ble i 7783 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7785 then .degree 5 4
 else (bif Nat.ble i 7786 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7793 then (bif Nat.ble i 7790 then (bif Nat.ble i 7788 then .degree 5 4
 else (bif Nat.ble i 7789 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7791 then .degree 5 4
 else (bif Nat.ble i 7792 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7796 then (bif Nat.ble i 7794 then .degree 5 4
 else (bif Nat.ble i 7795 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7797 then .degree 5 4
 else (bif Nat.ble i 7798 then .degree 5 4
 else .degree 5 4)))))
 else (bif Nat.ble i 7811 then (bif Nat.ble i 7805 then (bif Nat.ble i 7802 then (bif Nat.ble i 7800 then .degree 5 4
 else (bif Nat.ble i 7801 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7803 then .degree 5 4
 else (bif Nat.ble i 7804 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7808 then (bif Nat.ble i 7806 then .degree 5 4
 else (bif Nat.ble i 7807 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7809 then .degree 5 4
 else (bif Nat.ble i 7810 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7817 then (bif Nat.ble i 7814 then (bif Nat.ble i 7812 then .degree 5 4
 else (bif Nat.ble i 7813 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7815 then .degree 5 4
 else (bif Nat.ble i 7816 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7820 then (bif Nat.ble i 7818 then .degree 5 4
 else (bif Nat.ble i 7819 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7821 then .degree 5 4
 else (bif Nat.ble i 7822 then .degree 5 4
 else .degree 5 4))))))

private def why1680 (i : Nat) : Reason :=
 (bif Nat.ble i 7847 then (bif Nat.ble i 7835 then (bif Nat.ble i 7829 then (bif Nat.ble i 7826 then (bif Nat.ble i 7824 then .degree 5 4
 else (bif Nat.ble i 7825 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7827 then .degree 5 4
 else (bif Nat.ble i 7828 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7832 then (bif Nat.ble i 7830 then .degree 5 4
 else (bif Nat.ble i 7831 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7833 then .degree 5 4
 else (bif Nat.ble i 7834 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7841 then (bif Nat.ble i 7838 then (bif Nat.ble i 7836 then .degree 5 4
 else (bif Nat.ble i 7837 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7839 then .degree 5 4
 else (bif Nat.ble i 7840 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7844 then (bif Nat.ble i 7842 then .degree 5 4
 else (bif Nat.ble i 7843 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7845 then .degree 5 4
 else (bif Nat.ble i 7846 then .degree 5 4
 else .degree 5 4)))))
 else (bif Nat.ble i 7859 then (bif Nat.ble i 7853 then (bif Nat.ble i 7850 then (bif Nat.ble i 7848 then .degree 5 4
 else (bif Nat.ble i 7849 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7851 then .degree 5 4
 else (bif Nat.ble i 7852 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7856 then (bif Nat.ble i 7854 then .degree 5 4
 else (bif Nat.ble i 7855 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7857 then .degree 5 4
 else (bif Nat.ble i 7858 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7865 then (bif Nat.ble i 7862 then (bif Nat.ble i 7860 then .degree 5 4
 else (bif Nat.ble i 7861 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7863 then .degree 5 4
 else (bif Nat.ble i 7864 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7868 then (bif Nat.ble i 7866 then .degree 5 4
 else (bif Nat.ble i 7867 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7869 then .degree 5 4
 else (bif Nat.ble i 7870 then .degree 5 4
 else .degree 5 4))))))

private def why1728 (i : Nat) : Reason :=
 (bif Nat.ble i 7895 then (bif Nat.ble i 7883 then (bif Nat.ble i 7877 then (bif Nat.ble i 7874 then (bif Nat.ble i 7872 then .degree 5 4
 else (bif Nat.ble i 7873 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7875 then .degree 5 4
 else (bif Nat.ble i 7876 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7880 then (bif Nat.ble i 7878 then .degree 5 4
 else (bif Nat.ble i 7879 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7881 then .degree 5 4
 else (bif Nat.ble i 7882 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7889 then (bif Nat.ble i 7886 then (bif Nat.ble i 7884 then .degree 5 4
 else (bif Nat.ble i 7885 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7887 then .degree 5 4
 else (bif Nat.ble i 7888 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7892 then (bif Nat.ble i 7890 then .degree 5 4
 else (bif Nat.ble i 7891 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7893 then .degree 5 4
 else (bif Nat.ble i 7894 then .degree 5 4
 else .degree 5 4)))))
 else (bif Nat.ble i 7907 then (bif Nat.ble i 7901 then (bif Nat.ble i 7898 then (bif Nat.ble i 7896 then .degree 5 4
 else (bif Nat.ble i 7897 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7899 then .degree 5 4
 else (bif Nat.ble i 7900 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7904 then (bif Nat.ble i 7902 then .degree 5 4
 else (bif Nat.ble i 7903 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7905 then .degree 5 4
 else (bif Nat.ble i 7906 then .degree 5 4
 else .degree 5 4))))
 else (bif Nat.ble i 7913 then (bif Nat.ble i 7910 then (bif Nat.ble i 7908 then .degree 5 4
 else (bif Nat.ble i 7909 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7911 then .degree 5 4
 else (bif Nat.ble i 7912 then .degree 5 4
 else .degree 5 4)))
 else (bif Nat.ble i 7916 then (bif Nat.ble i 7914 then .degree 5 4
 else (bif Nat.ble i 7915 then .degree 5 4
 else .degree 5 4))
 else (bif Nat.ble i 7917 then .degree 5 5
 else (bif Nat.ble i 7918 then .degree 5 5
 else .degree 5 5))))))

private def why1776 (i : Nat) : Reason :=
 (bif Nat.ble i 7943 then (bif Nat.ble i 7931 then (bif Nat.ble i 7925 then (bif Nat.ble i 7922 then (bif Nat.ble i 7920 then .degree 5 5
 else (bif Nat.ble i 7921 then .degree 5 5
 else .degree 5 5))
 else (bif Nat.ble i 7923 then .degree 5 5
 else (bif Nat.ble i 7924 then .degree 5 5
 else .degree 5 5)))
 else (bif Nat.ble i 7928 then (bif Nat.ble i 7926 then .degree 5 5
 else (bif Nat.ble i 7927 then .degree 5 5
 else .degree 5 5))
 else (bif Nat.ble i 7929 then .degree 5 5
 else (bif Nat.ble i 7930 then .degree 5 5
 else .degree 5 5))))
 else (bif Nat.ble i 7937 then (bif Nat.ble i 7934 then (bif Nat.ble i 7932 then .degree 5 5
 else (bif Nat.ble i 7933 then .orderD 5 6 false
 else .orderD 5 6 true))
 else (bif Nat.ble i 7935 then .exclusive 5
 else (bif Nat.ble i 7936 then .double 5 0 false
 else .double 5 0 false)))
 else (bif Nat.ble i 7940 then (bif Nat.ble i 7938 then .double 5 0 false
 else (bif Nat.ble i 7939 then .double 5 0 false
 else .double 5 0 false))
 else (bif Nat.ble i 7941 then .double 5 0 false
 else (bif Nat.ble i 7942 then .double 5 0 true
 else .double 5 0 true)))))
 else (bif Nat.ble i 7955 then (bif Nat.ble i 7949 then (bif Nat.ble i 7946 then (bif Nat.ble i 7944 then .double 5 0 true
 else (bif Nat.ble i 7945 then .double 5 0 true
 else .double 5 1 false))
 else (bif Nat.ble i 7947 then .double 5 1 false
 else (bif Nat.ble i 7948 then .double 5 1 false
 else .double 5 1 false)))
 else (bif Nat.ble i 7952 then (bif Nat.ble i 7950 then .double 5 1 false
 else (bif Nat.ble i 7951 then .double 5 1 false
 else .double 5 1 true))
 else (bif Nat.ble i 7953 then .double 5 1 true
 else (bif Nat.ble i 7954 then .double 5 1 true
 else .double 5 1 true))))
 else (bif Nat.ble i 7961 then (bif Nat.ble i 7958 then (bif Nat.ble i 7956 then .double 5 2 false
 else (bif Nat.ble i 7957 then .double 5 2 false
 else .double 5 2 false))
 else (bif Nat.ble i 7959 then .double 5 2 false
 else (bif Nat.ble i 7960 then .double 5 2 false
 else .double 5 2 false)))
 else (bif Nat.ble i 7964 then (bif Nat.ble i 7962 then .double 5 2 true
 else (bif Nat.ble i 7963 then .double 5 2 true
 else .double 5 2 true))
 else (bif Nat.ble i 7965 then .double 5 2 true
 else (bif Nat.ble i 7966 then .double 5 3 false
 else .double 5 3 false))))))

private def why1824 (i : Nat) : Reason :=
 (bif Nat.ble i 7991 then (bif Nat.ble i 7979 then (bif Nat.ble i 7973 then (bif Nat.ble i 7970 then (bif Nat.ble i 7968 then .double 5 3 false
 else (bif Nat.ble i 7969 then .double 5 3 false
 else .double 5 3 false))
 else (bif Nat.ble i 7971 then .double 5 3 false
 else (bif Nat.ble i 7972 then .double 5 3 true
 else .double 5 3 true)))
 else (bif Nat.ble i 7976 then (bif Nat.ble i 7974 then .double 5 3 true
 else (bif Nat.ble i 7975 then .room 5 1
 else .room 5 1))
 else (bif Nat.ble i 7977 then .room 5 1
 else (bif Nat.ble i 7978 then .room 5 1
 else .room 5 1))))
 else (bif Nat.ble i 7985 then (bif Nat.ble i 7982 then (bif Nat.ble i 7980 then .room 5 1
 else (bif Nat.ble i 7981 then .room 5 2
 else .room 5 2))
 else (bif Nat.ble i 7983 then .degree 6 1
 else (bif Nat.ble i 7984 then .degree 6 1
 else .degree 6 2)))
 else (bif Nat.ble i 7988 then (bif Nat.ble i 7986 then .degree 6 2
 else (bif Nat.ble i 7987 then .degree 6 2
 else .degree 6 2))
 else (bif Nat.ble i 7989 then .degree 6 2
 else (bif Nat.ble i 7990 then .degree 6 2
 else .degree 6 2)))))
 else (bif Nat.ble i 8003 then (bif Nat.ble i 7997 then (bif Nat.ble i 7994 then (bif Nat.ble i 7992 then .degree 6 2
 else (bif Nat.ble i 7993 then .degree 6 2
 else .degree 6 2))
 else (bif Nat.ble i 7995 then .degree 6 2
 else (bif Nat.ble i 7996 then .degree 6 2
 else .degree 6 2)))
 else (bif Nat.ble i 8000 then (bif Nat.ble i 7998 then .degree 6 2
 else (bif Nat.ble i 7999 then .degree 6 3
 else .degree 6 3))
 else (bif Nat.ble i 8001 then .degree 6 3
 else (bif Nat.ble i 8002 then .degree 6 3
 else .degree 6 3))))
 else (bif Nat.ble i 8009 then (bif Nat.ble i 8006 then (bif Nat.ble i 8004 then .degree 6 3
 else (bif Nat.ble i 8005 then .degree 6 3
 else .degree 6 3))
 else (bif Nat.ble i 8007 then .degree 6 3
 else (bif Nat.ble i 8008 then .degree 6 3
 else .degree 6 3)))
 else (bif Nat.ble i 8012 then (bif Nat.ble i 8010 then .degree 6 3
 else (bif Nat.ble i 8011 then .degree 6 3
 else .degree 6 3))
 else (bif Nat.ble i 8013 then .degree 6 3
 else (bif Nat.ble i 8014 then .degree 6 3
 else .degree 6 3))))))

private def why1872 (i : Nat) : Reason :=
 (bif Nat.ble i 8039 then (bif Nat.ble i 8027 then (bif Nat.ble i 8021 then (bif Nat.ble i 8018 then (bif Nat.ble i 8016 then .degree 6 3
 else (bif Nat.ble i 8017 then .degree 6 3
 else .degree 6 3))
 else (bif Nat.ble i 8019 then .degree 6 3
 else (bif Nat.ble i 8020 then .degree 6 3
 else .degree 6 4)))
 else (bif Nat.ble i 8024 then (bif Nat.ble i 8022 then .degree 6 4
 else (bif Nat.ble i 8023 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8025 then .degree 6 4
 else (bif Nat.ble i 8026 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8033 then (bif Nat.ble i 8030 then (bif Nat.ble i 8028 then .degree 6 4
 else (bif Nat.ble i 8029 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8031 then .degree 6 4
 else (bif Nat.ble i 8032 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8036 then (bif Nat.ble i 8034 then .degree 6 4
 else (bif Nat.ble i 8035 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8037 then .degree 6 4
 else (bif Nat.ble i 8038 then .degree 6 4
 else .degree 6 4)))))
 else (bif Nat.ble i 8051 then (bif Nat.ble i 8045 then (bif Nat.ble i 8042 then (bif Nat.ble i 8040 then .degree 6 4
 else (bif Nat.ble i 8041 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8043 then .degree 6 4
 else (bif Nat.ble i 8044 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8048 then (bif Nat.ble i 8046 then .degree 6 4
 else (bif Nat.ble i 8047 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8049 then .degree 6 4
 else (bif Nat.ble i 8050 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8057 then (bif Nat.ble i 8054 then (bif Nat.ble i 8052 then .degree 6 4
 else (bif Nat.ble i 8053 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8055 then .degree 6 4
 else (bif Nat.ble i 8056 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8060 then (bif Nat.ble i 8058 then .degree 6 4
 else (bif Nat.ble i 8059 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8061 then .degree 6 4
 else (bif Nat.ble i 8062 then .degree 6 4
 else .degree 6 4))))))

private def why1920 (i : Nat) : Reason :=
 (bif Nat.ble i 8087 then (bif Nat.ble i 8075 then (bif Nat.ble i 8069 then (bif Nat.ble i 8066 then (bif Nat.ble i 8064 then .degree 6 4
 else (bif Nat.ble i 8065 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8067 then .degree 6 4
 else (bif Nat.ble i 8068 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8072 then (bif Nat.ble i 8070 then .degree 6 4
 else (bif Nat.ble i 8071 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8073 then .degree 6 4
 else (bif Nat.ble i 8074 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8081 then (bif Nat.ble i 8078 then (bif Nat.ble i 8076 then .degree 6 4
 else (bif Nat.ble i 8077 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8079 then .degree 6 4
 else (bif Nat.ble i 8080 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8084 then (bif Nat.ble i 8082 then .degree 6 4
 else (bif Nat.ble i 8083 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8085 then .degree 6 4
 else (bif Nat.ble i 8086 then .degree 6 4
 else .degree 6 4)))))
 else (bif Nat.ble i 8099 then (bif Nat.ble i 8093 then (bif Nat.ble i 8090 then (bif Nat.ble i 8088 then .degree 6 4
 else (bif Nat.ble i 8089 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8091 then .degree 6 4
 else (bif Nat.ble i 8092 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8096 then (bif Nat.ble i 8094 then .degree 6 4
 else (bif Nat.ble i 8095 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8097 then .degree 6 4
 else (bif Nat.ble i 8098 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8105 then (bif Nat.ble i 8102 then (bif Nat.ble i 8100 then .degree 6 4
 else (bif Nat.ble i 8101 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8103 then .degree 6 4
 else (bif Nat.ble i 8104 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8108 then (bif Nat.ble i 8106 then .degree 6 4
 else (bif Nat.ble i 8107 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8109 then .degree 6 4
 else (bif Nat.ble i 8110 then .degree 6 4
 else .degree 6 4))))))

private def why1968 (i : Nat) : Reason :=
 (bif Nat.ble i 8135 then (bif Nat.ble i 8123 then (bif Nat.ble i 8117 then (bif Nat.ble i 8114 then (bif Nat.ble i 8112 then .degree 6 4
 else (bif Nat.ble i 8113 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8115 then .degree 6 4
 else (bif Nat.ble i 8116 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8120 then (bif Nat.ble i 8118 then .degree 6 4
 else (bif Nat.ble i 8119 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8121 then .degree 6 4
 else (bif Nat.ble i 8122 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8129 then (bif Nat.ble i 8126 then (bif Nat.ble i 8124 then .degree 6 4
 else (bif Nat.ble i 8125 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8127 then .degree 6 4
 else (bif Nat.ble i 8128 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8132 then (bif Nat.ble i 8130 then .degree 6 4
 else (bif Nat.ble i 8131 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8133 then .degree 6 4
 else (bif Nat.ble i 8134 then .degree 6 4
 else .degree 6 4)))))
 else (bif Nat.ble i 8147 then (bif Nat.ble i 8141 then (bif Nat.ble i 8138 then (bif Nat.ble i 8136 then .degree 6 4
 else (bif Nat.ble i 8137 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8139 then .degree 6 4
 else (bif Nat.ble i 8140 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8144 then (bif Nat.ble i 8142 then .degree 6 4
 else (bif Nat.ble i 8143 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8145 then .degree 6 4
 else (bif Nat.ble i 8146 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8153 then (bif Nat.ble i 8150 then (bif Nat.ble i 8148 then .degree 6 4
 else (bif Nat.ble i 8149 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8151 then .degree 6 4
 else (bif Nat.ble i 8152 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8156 then (bif Nat.ble i 8154 then .degree 6 4
 else (bif Nat.ble i 8155 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8157 then .degree 6 4
 else (bif Nat.ble i 8158 then .degree 6 4
 else .degree 6 4))))))

private def why2016 (i : Nat) : Reason :=
 (bif Nat.ble i 8175 then (bif Nat.ble i 8167 then (bif Nat.ble i 8163 then (bif Nat.ble i 8161 then (bif Nat.ble i 8160 then .degree 6 4
 else .degree 6 4)
 else (bif Nat.ble i 8162 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8165 then (bif Nat.ble i 8164 then .degree 6 4
 else .degree 6 4)
 else (bif Nat.ble i 8166 then .degree 6 4
 else .degree 6 4)))
 else (bif Nat.ble i 8171 then (bif Nat.ble i 8169 then (bif Nat.ble i 8168 then .degree 6 4
 else .degree 6 4)
 else (bif Nat.ble i 8170 then .degree 6 4
 else .degree 6 4))
 else (bif Nat.ble i 8173 then (bif Nat.ble i 8172 then .degree 6 4
 else .degree 6 4)
 else (bif Nat.ble i 8174 then .degree 6 4
 else .degree 6 4))))
 else (bif Nat.ble i 8183 then (bif Nat.ble i 8179 then (bif Nat.ble i 8177 then (bif Nat.ble i 8176 then .degree 6 4
 else .degree 6 5)
 else (bif Nat.ble i 8178 then .degree 6 5
 else .degree 6 5))
 else (bif Nat.ble i 8181 then (bif Nat.ble i 8180 then .degree 6 5
 else .degree 6 5)
 else (bif Nat.ble i 8182 then .degree 6 5
 else .degree 6 5)))
 else (bif Nat.ble i 8187 then (bif Nat.ble i 8185 then (bif Nat.ble i 8184 then .degree 6 5
 else .degree 6 5)
 else (bif Nat.ble i 8186 then .degree 6 5
 else .degree 6 5))
 else (bif Nat.ble i 8189 then (bif Nat.ble i 8188 then .degree 6 5
 else .degree 6 5)
 else (bif Nat.ble i 8190 then .degree 6 5
 else .degree 6 5)))))

private def why (i : Nat) : Reason :=
 (bif Nat.ble i 7151 then (bif Nat.ble i 6623 then (bif Nat.ble i 6383 then (bif Nat.ble i 6239 then (bif Nat.ble i 6191 then why0 i
 else why48 i)
 else (bif Nat.ble i 6287 then why96 i
 else (bif Nat.ble i 6335 then why144 i
 else why192 i)))
 else (bif Nat.ble i 6479 then (bif Nat.ble i 6431 then why240 i
 else why288 i)
 else (bif Nat.ble i 6527 then why336 i
 else (bif Nat.ble i 6575 then why384 i
 else why432 i))))
 else (bif Nat.ble i 6863 then (bif Nat.ble i 6719 then (bif Nat.ble i 6671 then why480 i
 else why528 i)
 else (bif Nat.ble i 6767 then why576 i
 else (bif Nat.ble i 6815 then why624 i
 else why672 i)))
 else (bif Nat.ble i 7007 then (bif Nat.ble i 6911 then why720 i
 else (bif Nat.ble i 6959 then why768 i
 else why816 i))
 else (bif Nat.ble i 7055 then why864 i
 else (bif Nat.ble i 7103 then why912 i
 else why960 i)))))
 else (bif Nat.ble i 7679 then (bif Nat.ble i 7391 then (bif Nat.ble i 7247 then (bif Nat.ble i 7199 then why1008 i
 else why1056 i)
 else (bif Nat.ble i 7295 then why1104 i
 else (bif Nat.ble i 7343 then why1152 i
 else why1200 i)))
 else (bif Nat.ble i 7535 then (bif Nat.ble i 7439 then why1248 i
 else (bif Nat.ble i 7487 then why1296 i
 else why1344 i))
 else (bif Nat.ble i 7583 then why1392 i
 else (bif Nat.ble i 7631 then why1440 i
 else why1488 i))))
 else (bif Nat.ble i 7919 then (bif Nat.ble i 7775 then (bif Nat.ble i 7727 then why1536 i
 else why1584 i)
 else (bif Nat.ble i 7823 then why1632 i
 else (bif Nat.ble i 7871 then why1680 i
 else why1728 i)))
 else (bif Nat.ble i 8063 then (bif Nat.ble i 7967 then why1776 i
 else (bif Nat.ble i 8015 then why1824 i
 else why1872 i))
 else (bif Nat.ble i 8111 then why1920 i
 else (bif Nat.ble i 8159 then why1968 i
 else why2016 i))))))

private def step (i : Nat) : Bool := legal (fact i) (why i)
private theorem stepOk6144 : interval step 6144 6176 = true := by decide +kernel
private theorem stepOk6176 : interval step 6176 6208 = true := by decide +kernel
private theorem stepOk6208 : interval step 6208 6240 = true := by decide +kernel
private theorem stepOk6240 : interval step 6240 6272 = true := by decide +kernel
private theorem stepOk6272 : interval step 6272 6304 = true := by decide +kernel
private theorem stepOk6304 : interval step 6304 6336 = true := by decide +kernel
private theorem stepOk6336 : interval step 6336 6368 = true := by decide +kernel
private theorem stepOk6368 : interval step 6368 6400 = true := by decide +kernel
private theorem stepOk6400 : interval step 6400 6432 = true := by decide +kernel
private theorem stepOk6432 : interval step 6432 6464 = true := by decide +kernel
private theorem stepOk6464 : interval step 6464 6496 = true := by decide +kernel
private theorem stepOk6496 : interval step 6496 6528 = true := by decide +kernel
private theorem stepOk6528 : interval step 6528 6560 = true := by decide +kernel
private theorem stepOk6560 : interval step 6560 6592 = true := by decide +kernel
private theorem stepOk6592 : interval step 6592 6624 = true := by decide +kernel
private theorem stepOk6624 : interval step 6624 6656 = true := by decide +kernel
private theorem stepOk6656 : interval step 6656 6688 = true := by decide +kernel
private theorem stepOk6688 : interval step 6688 6720 = true := by decide +kernel
private theorem stepOk6720 : interval step 6720 6752 = true := by decide +kernel
private theorem stepOk6752 : interval step 6752 6784 = true := by decide +kernel
private theorem stepOk6784 : interval step 6784 6816 = true := by decide +kernel
private theorem stepOk6816 : interval step 6816 6848 = true := by decide +kernel
private theorem stepOk6848 : interval step 6848 6880 = true := by decide +kernel
private theorem stepOk6880 : interval step 6880 6912 = true := by decide +kernel
private theorem stepOk6912 : interval step 6912 6944 = true := by decide +kernel
private theorem stepOk6944 : interval step 6944 6976 = true := by decide +kernel
private theorem stepOk6976 : interval step 6976 7008 = true := by decide +kernel
private theorem stepOk7008 : interval step 7008 7040 = true := by decide +kernel
private theorem stepOk7040 : interval step 7040 7072 = true := by decide +kernel
private theorem stepOk7072 : interval step 7072 7104 = true := by decide +kernel
private theorem stepOk7104 : interval step 7104 7136 = true := by decide +kernel
private theorem stepOk7136 : interval step 7136 7168 = true := by decide +kernel
private theorem stepOk7168 : interval step 7168 7200 = true := by decide +kernel
private theorem stepOk7200 : interval step 7200 7232 = true := by decide +kernel
private theorem stepOk7232 : interval step 7232 7264 = true := by decide +kernel
private theorem stepOk7264 : interval step 7264 7296 = true := by decide +kernel
private theorem stepOk7296 : interval step 7296 7328 = true := by decide +kernel
private theorem stepOk7328 : interval step 7328 7360 = true := by decide +kernel
private theorem stepOk7360 : interval step 7360 7392 = true := by decide +kernel
private theorem stepOk7392 : interval step 7392 7424 = true := by decide +kernel
private theorem stepOk7424 : interval step 7424 7456 = true := by decide +kernel
private theorem stepOk7456 : interval step 7456 7488 = true := by decide +kernel
private theorem stepOk7488 : interval step 7488 7520 = true := by decide +kernel
private theorem stepOk7520 : interval step 7520 7552 = true := by decide +kernel
private theorem stepOk7552 : interval step 7552 7584 = true := by decide +kernel
private theorem stepOk7584 : interval step 7584 7616 = true := by decide +kernel
private theorem stepOk7616 : interval step 7616 7648 = true := by decide +kernel
private theorem stepOk7648 : interval step 7648 7680 = true := by decide +kernel
private theorem stepOk7680 : interval step 7680 7712 = true := by decide +kernel
private theorem stepOk7712 : interval step 7712 7744 = true := by decide +kernel
private theorem stepOk7744 : interval step 7744 7776 = true := by decide +kernel
private theorem stepOk7776 : interval step 7776 7808 = true := by decide +kernel
private theorem stepOk7808 : interval step 7808 7840 = true := by decide +kernel
private theorem stepOk7840 : interval step 7840 7872 = true := by decide +kernel
private theorem stepOk7872 : interval step 7872 7904 = true := by decide +kernel
private theorem stepOk7904 : interval step 7904 7936 = true := by decide +kernel
private theorem stepOk7936 : interval step 7936 7968 = true := by decide +kernel
private theorem stepOk7968 : interval step 7968 8000 = true := by decide +kernel
private theorem stepOk8000 : interval step 8000 8032 = true := by decide +kernel
private theorem stepOk8032 : interval step 8032 8064 = true := by decide +kernel
private theorem stepOk8064 : interval step 8064 8096 = true := by decide +kernel
private theorem stepOk8096 : interval step 8096 8128 = true := by decide +kernel
private theorem stepOk8128 : interval step 8128 8160 = true := by decide +kernel
private theorem stepOk8160 : interval step 8160 8192 = true := by decide +kernel
private theorem stepAll : interval step 6144 8192 = true :=
  (intervals (intervals (intervals (intervals (intervals (intervals stepOk6144 stepOk6176) (intervals stepOk6208 stepOk6240)) (intervals (intervals stepOk6272 stepOk6304) (intervals stepOk6336 stepOk6368))) (intervals (intervals (intervals stepOk6400 stepOk6432) (intervals stepOk6464 stepOk6496)) (intervals (intervals stepOk6528 stepOk6560) (intervals stepOk6592 stepOk6624)))) (intervals (intervals (intervals (intervals stepOk6656 stepOk6688) (intervals stepOk6720 stepOk6752)) (intervals (intervals stepOk6784 stepOk6816) (intervals stepOk6848 stepOk6880))) (intervals (intervals (intervals stepOk6912 stepOk6944) (intervals stepOk6976 stepOk7008)) (intervals (intervals stepOk7040 stepOk7072) (intervals stepOk7104 stepOk7136))))) (intervals (intervals (intervals (intervals (intervals stepOk7168 stepOk7200) (intervals stepOk7232 stepOk7264)) (intervals (intervals stepOk7296 stepOk7328) (intervals stepOk7360 stepOk7392))) (intervals (intervals (intervals stepOk7424 stepOk7456) (intervals stepOk7488 stepOk7520)) (intervals (intervals stepOk7552 stepOk7584) (intervals stepOk7616 stepOk7648)))) (intervals (intervals (intervals (intervals stepOk7680 stepOk7712) (intervals stepOk7744 stepOk7776)) (intervals (intervals stepOk7808 stepOk7840) (intervals stepOk7872 stepOk7904))) (intervals (intervals (intervals stepOk7936 stepOk7968) (intervals stepOk8000 stepOk8032)) (intervals (intervals stepOk8064 stepOk8096) (intervals stepOk8128 stepOk8160))))))

theorem valid {p : Nat → Bool} (d : Model p)
    (prior : ∀ i, i < 6144 → Holds (fun v => p v = true) (fact i)) :
    ∀ i, i < 8192 → Holds (fun v => p v = true) (fact i) := by
  intro i hi
  by_cases early : i < 6144
  · exact prior i early
  exact d.sound (List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega)))

end Erdos151.Order67.Master.Priv.Pair.Data.Input3
