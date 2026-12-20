import order67_lean.master.PrivSixCheck
import order67_lean.master.PrivSixData

/-! Graph constraints justifying clauses 6144 to 6960. -/
namespace Erdos151.Order67.Master.Priv.Six.Data.Input3
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def why0 (i : Nat) : Reason :=
 (bif Nat.ble i 6167 then (bif Nat.ble i 6155 then (bif Nat.ble i 6149 then (bif Nat.ble i 6146 then (bif Nat.ble i 6144 then .avoid 18 21 3
 else (bif Nat.ble i 6145 then .avoid 18 21 4
 else .avoid 18 21 6))
 else (bif Nat.ble i 6147 then .avoid 18 21 7
 else (bif Nat.ble i 6148 then .avoid 18 21 8
 else .avoid 18 21 10)))
 else (bif Nat.ble i 6152 then (bif Nat.ble i 6150 then .avoid 18 21 11
 else (bif Nat.ble i 6151 then .avoid 18 21 12
 else .avoid 18 21 13))
 else (bif Nat.ble i 6153 then .avoid 18 21 14
 else (bif Nat.ble i 6154 then .avoid 18 21 15
 else .avoid 18 21 16))))
 else (bif Nat.ble i 6161 then (bif Nat.ble i 6158 then (bif Nat.ble i 6156 then .avoid 18 22 1
 else (bif Nat.ble i 6157 then .avoid 18 22 2
 else .avoid 18 22 4))
 else (bif Nat.ble i 6159 then .avoid 18 22 5
 else (bif Nat.ble i 6160 then .avoid 18 22 8
 else .avoid 18 22 9)))
 else (bif Nat.ble i 6164 then (bif Nat.ble i 6162 then .avoid 18 22 12
 else (bif Nat.ble i 6163 then .avoid 18 22 13
 else .avoid 18 22 14))
 else (bif Nat.ble i 6165 then .avoid 18 22 16
 else (bif Nat.ble i 6166 then .avoid 18 23 0
 else .avoid 18 23 1)))))
 else (bif Nat.ble i 6179 then (bif Nat.ble i 6173 then (bif Nat.ble i 6170 then (bif Nat.ble i 6168 then .avoid 18 23 2
 else (bif Nat.ble i 6169 then .avoid 18 23 3
 else .avoid 18 23 4))
 else (bif Nat.ble i 6171 then .avoid 18 23 6
 else (bif Nat.ble i 6172 then .avoid 18 23 7
 else .avoid 18 23 9)))
 else (bif Nat.ble i 6176 then (bif Nat.ble i 6174 then .avoid 18 23 10
 else (bif Nat.ble i 6175 then .avoid 18 23 11
 else .avoid 18 23 14))
 else (bif Nat.ble i 6177 then .avoid 18 24 0
 else (bif Nat.ble i 6178 then .avoid 18 24 1
 else .avoid 18 24 2))))
 else (bif Nat.ble i 6185 then (bif Nat.ble i 6182 then (bif Nat.ble i 6180 then .avoid 18 24 3
 else (bif Nat.ble i 6181 then .avoid 18 24 4
 else .avoid 18 24 5))
 else (bif Nat.ble i 6183 then .avoid 18 24 9
 else (bif Nat.ble i 6184 then .avoid 18 24 13
 else .avoid 18 24 15)))
 else (bif Nat.ble i 6188 then (bif Nat.ble i 6186 then .avoid 18 25 2
 else (bif Nat.ble i 6187 then .avoid 18 25 3
 else .avoid 18 25 4))
 else (bif Nat.ble i 6189 then .avoid 18 25 7
 else (bif Nat.ble i 6190 then .avoid 18 25 8
 else .avoid 18 25 10))))))

private def why48 (i : Nat) : Reason :=
 (bif Nat.ble i 6215 then (bif Nat.ble i 6203 then (bif Nat.ble i 6197 then (bif Nat.ble i 6194 then (bif Nat.ble i 6192 then .avoid 18 25 12
 else (bif Nat.ble i 6193 then .avoid 18 25 13
 else .avoid 18 25 16))
 else (bif Nat.ble i 6195 then .avoid 18 26 1
 else (bif Nat.ble i 6196 then .avoid 18 26 2
 else .avoid 18 26 3)))
 else (bif Nat.ble i 6200 then (bif Nat.ble i 6198 then .avoid 18 26 4
 else (bif Nat.ble i 6199 then .avoid 18 26 7
 else .avoid 18 26 8))
 else (bif Nat.ble i 6201 then .avoid 18 26 11
 else (bif Nat.ble i 6202 then .avoid 18 26 12
 else .avoid 18 26 16))))
 else (bif Nat.ble i 6209 then (bif Nat.ble i 6206 then (bif Nat.ble i 6204 then .avoid 18 27 0
 else (bif Nat.ble i 6205 then .avoid 18 27 1
 else .avoid 18 27 2))
 else (bif Nat.ble i 6207 then .avoid 18 27 3
 else (bif Nat.ble i 6208 then .avoid 18 27 5
 else .avoid 18 27 6)))
 else (bif Nat.ble i 6212 then (bif Nat.ble i 6210 then .avoid 18 27 9
 else (bif Nat.ble i 6211 then .avoid 18 27 13
 else .avoid 18 27 15))
 else (bif Nat.ble i 6213 then .avoid 18 27 16
 else (bif Nat.ble i 6214 then .avoid 18 28 0
 else .avoid 18 28 1)))))
 else (bif Nat.ble i 6227 then (bif Nat.ble i 6221 then (bif Nat.ble i 6218 then (bif Nat.ble i 6216 then .avoid 18 28 2
 else (bif Nat.ble i 6217 then .avoid 18 28 5
 else .avoid 18 28 9))
 else (bif Nat.ble i 6219 then .avoid 18 28 13
 else (bif Nat.ble i 6220 then .avoid 19 21 2
 else .avoid 19 21 3)))
 else (bif Nat.ble i 6224 then (bif Nat.ble i 6222 then .avoid 19 21 4
 else (bif Nat.ble i 6223 then .avoid 19 21 6
 else .avoid 19 21 8))
 else (bif Nat.ble i 6225 then .avoid 19 21 10
 else (bif Nat.ble i 6226 then .avoid 19 21 12
 else .avoid 19 21 13))))
 else (bif Nat.ble i 6233 then (bif Nat.ble i 6230 then (bif Nat.ble i 6228 then .avoid 19 21 14
 else (bif Nat.ble i 6229 then .avoid 19 21 15
 else .avoid 19 21 16))
 else (bif Nat.ble i 6231 then .avoid 19 22 0
 else (bif Nat.ble i 6232 then .avoid 19 22 1
 else .avoid 19 22 2)))
 else (bif Nat.ble i 6236 then (bif Nat.ble i 6234 then .avoid 19 22 3
 else (bif Nat.ble i 6235 then .avoid 19 22 4
 else .avoid 19 22 5))
 else (bif Nat.ble i 6237 then .avoid 19 22 6
 else (bif Nat.ble i 6238 then .avoid 19 22 9
 else .avoid 19 22 10))))))

private def why96 (i : Nat) : Reason :=
 (bif Nat.ble i 6263 then (bif Nat.ble i 6251 then (bif Nat.ble i 6245 then (bif Nat.ble i 6242 then (bif Nat.ble i 6240 then .avoid 19 22 13
 else (bif Nat.ble i 6241 then .avoid 19 23 0
 else .avoid 19 23 1))
 else (bif Nat.ble i 6243 then .avoid 19 23 2
 else (bif Nat.ble i 6244 then .avoid 19 23 4
 else .avoid 19 23 6)))
 else (bif Nat.ble i 6248 then (bif Nat.ble i 6246 then .avoid 19 23 13
 else (bif Nat.ble i 6247 then .avoid 19 24 0
 else .avoid 19 24 1))
 else (bif Nat.ble i 6249 then .avoid 19 24 2
 else (bif Nat.ble i 6250 then .avoid 19 24 9
 else .avoid 19 25 1))))
 else (bif Nat.ble i 6257 then (bif Nat.ble i 6254 then (bif Nat.ble i 6252 then .avoid 19 25 2
 else (bif Nat.ble i 6253 then .avoid 19 25 3
 else .avoid 19 25 4))
 else (bif Nat.ble i 6255 then .avoid 19 25 5
 else (bif Nat.ble i 6256 then .avoid 19 25 8
 else .avoid 19 25 9)))
 else (bif Nat.ble i 6260 then (bif Nat.ble i 6258 then .avoid 19 25 12
 else (bif Nat.ble i 6259 then .avoid 19 25 16
 else .avoid 19 26 0))
 else (bif Nat.ble i 6261 then .avoid 19 26 1
 else (bif Nat.ble i 6262 then .avoid 19 26 3
 else .avoid 19 26 4)))))
 else (bif Nat.ble i 6275 then (bif Nat.ble i 6269 then (bif Nat.ble i 6266 then (bif Nat.ble i 6264 then .avoid 19 26 5
 else (bif Nat.ble i 6265 then .avoid 19 26 8
 else .avoid 19 26 12))
 else (bif Nat.ble i 6267 then .avoid 19 26 16
 else (bif Nat.ble i 6268 then .avoid 19 27 0
 else .avoid 19 27 1)))
 else (bif Nat.ble i 6272 then (bif Nat.ble i 6270 then .avoid 19 27 5
 else (bif Nat.ble i 6271 then .avoid 19 27 9
 else .avoid 19 27 13))
 else (bif Nat.ble i 6273 then .avoid 19 28 0
 else (bif Nat.ble i 6274 then .avoid 19 28 1
 else .avoid 19 28 13))))
 else (bif Nat.ble i 6281 then (bif Nat.ble i 6278 then (bif Nat.ble i 6276 then .avoid 20 21 2
 else (bif Nat.ble i 6277 then .avoid 20 21 3
 else .avoid 20 21 4))
 else (bif Nat.ble i 6279 then .avoid 20 21 6
 else (bif Nat.ble i 6280 then .avoid 20 21 7
 else .avoid 20 21 10)))
 else (bif Nat.ble i 6284 then (bif Nat.ble i 6282 then .avoid 20 21 11
 else (bif Nat.ble i 6283 then .avoid 20 21 13
 else .avoid 20 21 14))
 else (bif Nat.ble i 6285 then .avoid 20 22 0
 else (bif Nat.ble i 6286 then .avoid 20 22 1
 else .avoid 20 22 2))))))

private def why144 (i : Nat) : Reason :=
 (bif Nat.ble i 6311 then (bif Nat.ble i 6299 then (bif Nat.ble i 6293 then (bif Nat.ble i 6290 then (bif Nat.ble i 6288 then .avoid 20 22 3
 else (bif Nat.ble i 6289 then .avoid 20 22 4
 else .avoid 20 22 5))
 else (bif Nat.ble i 6291 then .avoid 20 22 7
 else (bif Nat.ble i 6292 then .avoid 20 22 9
 else .avoid 20 22 11)))
 else (bif Nat.ble i 6296 then (bif Nat.ble i 6294 then .avoid 20 22 13
 else (bif Nat.ble i 6295 then .avoid 20 22 15
 else .avoid 20 22 25))
 else (bif Nat.ble i 6297 then .avoid 20 23 0
 else (bif Nat.ble i 6298 then .avoid 20 23 1
 else .avoid 20 24 0))))
 else (bif Nat.ble i 6305 then (bif Nat.ble i 6302 then (bif Nat.ble i 6300 then .avoid 20 25 2
 else (bif Nat.ble i 6301 then .avoid 20 25 3
 else .avoid 20 25 4))
 else (bif Nat.ble i 6303 then .avoid 20 25 5
 else (bif Nat.ble i 6304 then .avoid 20 25 6
 else .avoid 20 26 0)))
 else (bif Nat.ble i 6308 then (bif Nat.ble i 6306 then .avoid 20 26 1
 else (bif Nat.ble i 6307 then .avoid 20 26 2
 else .avoid 20 26 5))
 else (bif Nat.ble i 6309 then .avoid 20 26 6
 else (bif Nat.ble i 6310 then .avoid 20 26 9
 else .avoid 20 26 13)))))
 else (bif Nat.ble i 6323 then (bif Nat.ble i 6317 then (bif Nat.ble i 6314 then (bif Nat.ble i 6312 then .avoid 20 27 0
 else (bif Nat.ble i 6313 then .avoid 20 27 2
 else .avoid 20 28 0))
 else (bif Nat.ble i 6315 then .avoid 21 25 7
 else (bif Nat.ble i 6316 then .avoid 21 26 3
 else .avoid 21 26 8)))
 else (bif Nat.ble i 6320 then (bif Nat.ble i 6318 then .avoid 21 26 12
 else (bif Nat.ble i 6319 then .avoid 21 26 16
 else .avoid 21 27 3))
 else (bif Nat.ble i 6321 then .avoid 21 27 4
 else (bif Nat.ble i 6322 then .avoid 21 27 6
 else .avoid 21 27 11))))
 else (bif Nat.ble i 6329 then (bif Nat.ble i 6326 then (bif Nat.ble i 6324 then .avoid 21 28 3
 else (bif Nat.ble i 6325 then .avoid 21 28 6
 else .avoid 21 28 15))
 else (bif Nat.ble i 6327 then .avoid 22 25 8
 else (bif Nat.ble i 6328 then .avoid 22 25 16
 else .avoid 22 25 19)))
 else (bif Nat.ble i 6332 then (bif Nat.ble i 6330 then .avoid 22 26 1
 else (bif Nat.ble i 6331 then .avoid 22 26 2
 else .avoid 22 26 12))
 else (bif Nat.ble i 6333 then .avoid 22 26 16
 else (bif Nat.ble i 6334 then .avoid 22 27 0
 else .avoid 22 27 2))))))

private def why192 (i : Nat) : Reason :=
 (bif Nat.ble i 6359 then (bif Nat.ble i 6347 then (bif Nat.ble i 6341 then (bif Nat.ble i 6338 then (bif Nat.ble i 6336 then .avoid 22 27 4
 else (bif Nat.ble i 6337 then .avoid 22 27 5
 else .avoid 22 27 13))
 else (bif Nat.ble i 6339 then .avoid 22 28 0
 else (bif Nat.ble i 6340 then .avoid 22 28 1
 else .avoid 22 28 2)))
 else (bif Nat.ble i 6344 then (bif Nat.ble i 6342 then .avoid 22 28 5
 else (bif Nat.ble i 6343 then .avoid 23 25 4
 else .avoid 23 26 0))
 else (bif Nat.ble i 6345 then .avoid 23 26 9
 else (bif Nat.ble i 6346 then .avoid 23 26 18
 else .avoid 23 27 0))))
 else (bif Nat.ble i 6353 then (bif Nat.ble i 6350 then (bif Nat.ble i 6348 then .avoid 23 28 0
 else (bif Nat.ble i 6349 then .avoid 24 25 4
 else .avoid 24 26 0))
 else (bif Nat.ble i 6351 then .avoid 24 26 1
 else (bif Nat.ble i 6352 then .avoid 24 26 17
 else .avoid 24 27 0)))
 else (bif Nat.ble i 6356 then (bif Nat.ble i 6354 then .avoid 24 28 0
 else (bif Nat.ble i 6355 then .double 0 0 false
 else .double 0 0 false))
 else (bif Nat.ble i 6357 then .double 0 1 false
 else (bif Nat.ble i 6358 then .double 0 1 false
 else .double 0 1 false)))))
 else (bif Nat.ble i 6371 then (bif Nat.ble i 6365 then (bif Nat.ble i 6362 then (bif Nat.ble i 6360 then .double 0 2 false
 else (bif Nat.ble i 6361 then .double 0 2 false
 else .double 0 2 false))
 else (bif Nat.ble i 6363 then .double 0 3 false
 else (bif Nat.ble i 6364 then .double 0 3 false
 else .double 0 3 false)))
 else (bif Nat.ble i 6368 then (bif Nat.ble i 6366 then .double 0 3 true
 else (bif Nat.ble i 6367 then .double 0 4 false
 else .double 0 4 true))
 else (bif Nat.ble i 6369 then .double 0 5 true
 else (bif Nat.ble i 6370 then .double 0 5 true
 else .room 0))))
 else (bif Nat.ble i 6377 then (bif Nat.ble i 6374 then (bif Nat.ble i 6372 then .room 0
 else (bif Nat.ble i 6373 then .room 0
 else .room 0))
 else (bif Nat.ble i 6375 then .double 1 0 false
 else (bif Nat.ble i 6376 then .double 1 0 false
 else .double 1 0 false)))
 else (bif Nat.ble i 6380 then (bif Nat.ble i 6378 then .double 1 1 false
 else (bif Nat.ble i 6379 then .double 1 1 false
 else .double 1 1 false))
 else (bif Nat.ble i 6381 then .double 1 1 true
 else (bif Nat.ble i 6382 then .double 1 2 false
 else .double 1 2 false))))))

private def why240 (i : Nat) : Reason :=
 (bif Nat.ble i 6407 then (bif Nat.ble i 6395 then (bif Nat.ble i 6389 then (bif Nat.ble i 6386 then (bif Nat.ble i 6384 then .double 1 2 false
 else (bif Nat.ble i 6385 then .double 1 2 true
 else .double 1 3 false))
 else (bif Nat.ble i 6387 then .double 1 3 false
 else (bif Nat.ble i 6388 then .double 1 3 false
 else .double 1 3 false)))
 else (bif Nat.ble i 6392 then (bif Nat.ble i 6390 then .double 1 3 false
 else (bif Nat.ble i 6391 then .double 1 3 true
 else .double 1 3 true))
 else (bif Nat.ble i 6393 then .double 1 4 false
 else (bif Nat.ble i 6394 then .double 1 4 false
 else .double 1 4 false))))
 else (bif Nat.ble i 6401 then (bif Nat.ble i 6398 then (bif Nat.ble i 6396 then .double 1 4 false
 else (bif Nat.ble i 6397 then .double 1 4 false
 else .double 1 4 true))
 else (bif Nat.ble i 6399 then .double 1 4 true
 else (bif Nat.ble i 6400 then .double 1 4 true
 else .double 1 4 true)))
 else (bif Nat.ble i 6404 then (bif Nat.ble i 6402 then .double 1 5 false
 else (bif Nat.ble i 6403 then .double 1 5 false
 else .double 1 5 false))
 else (bif Nat.ble i 6405 then .double 1 5 false
 else (bif Nat.ble i 6406 then .double 1 5 false
 else .double 1 5 true)))))
 else (bif Nat.ble i 6419 then (bif Nat.ble i 6413 then (bif Nat.ble i 6410 then (bif Nat.ble i 6408 then .double 1 5 true
 else (bif Nat.ble i 6409 then .double 1 5 true
 else .double 1 5 true))
 else (bif Nat.ble i 6411 then .room 1
 else (bif Nat.ble i 6412 then .room 1
 else .room 1)))
 else (bif Nat.ble i 6416 then (bif Nat.ble i 6414 then .room 1
 else (bif Nat.ble i 6415 then .room 1
 else .room 1))
 else (bif Nat.ble i 6417 then .room 1
 else (bif Nat.ble i 6418 then .room 1
 else .room 1))))
 else (bif Nat.ble i 6425 then (bif Nat.ble i 6422 then (bif Nat.ble i 6420 then .room 1
 else (bif Nat.ble i 6421 then .room 1
 else .room 1))
 else (bif Nat.ble i 6423 then .room 1
 else (bif Nat.ble i 6424 then .room 1
 else .room 1)))
 else (bif Nat.ble i 6428 then (bif Nat.ble i 6426 then .room 1
 else (bif Nat.ble i 6427 then .room 1
 else .room 1))
 else (bif Nat.ble i 6429 then .room 1
 else (bif Nat.ble i 6430 then .double 2 0 false
 else .double 2 0 false))))))

private def why288 (i : Nat) : Reason :=
 (bif Nat.ble i 6455 then (bif Nat.ble i 6443 then (bif Nat.ble i 6437 then (bif Nat.ble i 6434 then (bif Nat.ble i 6432 then .double 2 0 false
 else (bif Nat.ble i 6433 then .double 2 0 true
 else .double 2 1 false))
 else (bif Nat.ble i 6435 then .double 2 1 false
 else (bif Nat.ble i 6436 then .double 2 1 false
 else .double 2 1 false)))
 else (bif Nat.ble i 6440 then (bif Nat.ble i 6438 then .double 2 1 false
 else (bif Nat.ble i 6439 then .double 2 1 false
 else .double 2 1 true))
 else (bif Nat.ble i 6441 then .double 2 1 true
 else (bif Nat.ble i 6442 then .double 2 2 false
 else .double 2 2 false))))
 else (bif Nat.ble i 6449 then (bif Nat.ble i 6446 then (bif Nat.ble i 6444 then .double 2 2 false
 else (bif Nat.ble i 6445 then .double 2 2 false
 else .double 2 2 false))
 else (bif Nat.ble i 6447 then .double 2 2 false
 else (bif Nat.ble i 6448 then .double 2 2 true
 else .double 2 2 true)))
 else (bif Nat.ble i 6452 then (bif Nat.ble i 6450 then .double 2 2 true
 else (bif Nat.ble i 6451 then .double 2 3 false
 else .double 2 3 false))
 else (bif Nat.ble i 6453 then .double 2 3 false
 else (bif Nat.ble i 6454 then .double 2 3 false
 else .double 2 3 false)))))
 else (bif Nat.ble i 6467 then (bif Nat.ble i 6461 then (bif Nat.ble i 6458 then (bif Nat.ble i 6456 then .double 2 3 false
 else (bif Nat.ble i 6457 then .double 2 3 true
 else .double 2 3 true))
 else (bif Nat.ble i 6459 then .double 2 3 true
 else (bif Nat.ble i 6460 then .double 2 3 true
 else .double 2 4 false)))
 else (bif Nat.ble i 6464 then (bif Nat.ble i 6462 then .double 2 4 false
 else (bif Nat.ble i 6463 then .double 2 4 false
 else .double 2 4 false))
 else (bif Nat.ble i 6465 then .double 2 4 false
 else (bif Nat.ble i 6466 then .double 2 4 false
 else .double 2 4 true))))
 else (bif Nat.ble i 6473 then (bif Nat.ble i 6470 then (bif Nat.ble i 6468 then .double 2 4 true
 else (bif Nat.ble i 6469 then .double 2 4 true
 else .double 2 4 true))
 else (bif Nat.ble i 6471 then .double 2 5 false
 else (bif Nat.ble i 6472 then .double 2 5 false
 else .double 2 5 false)))
 else (bif Nat.ble i 6476 then (bif Nat.ble i 6474 then .double 2 5 false
 else (bif Nat.ble i 6475 then .double 2 5 false
 else .double 2 5 false))
 else (bif Nat.ble i 6477 then .double 2 5 true
 else (bif Nat.ble i 6478 then .double 2 5 true
 else .double 2 5 true))))))

private def why336 (i : Nat) : Reason :=
 (bif Nat.ble i 6503 then (bif Nat.ble i 6491 then (bif Nat.ble i 6485 then (bif Nat.ble i 6482 then (bif Nat.ble i 6480 then .double 2 5 true
 else (bif Nat.ble i 6481 then .room 2
 else .room 2))
 else (bif Nat.ble i 6483 then .room 2
 else (bif Nat.ble i 6484 then .room 2
 else .room 2)))
 else (bif Nat.ble i 6488 then (bif Nat.ble i 6486 then .room 2
 else (bif Nat.ble i 6487 then .room 2
 else .room 2))
 else (bif Nat.ble i 6489 then .room 2
 else (bif Nat.ble i 6490 then .room 2
 else .room 2))))
 else (bif Nat.ble i 6497 then (bif Nat.ble i 6494 then (bif Nat.ble i 6492 then .room 2
 else (bif Nat.ble i 6493 then .room 2
 else .room 2))
 else (bif Nat.ble i 6495 then .room 2
 else (bif Nat.ble i 6496 then .room 2
 else .room 2)))
 else (bif Nat.ble i 6500 then (bif Nat.ble i 6498 then .room 2
 else (bif Nat.ble i 6499 then .room 2
 else .room 2))
 else (bif Nat.ble i 6501 then .room 2
 else (bif Nat.ble i 6502 then .room 2
 else .room 2)))))
 else (bif Nat.ble i 6515 then (bif Nat.ble i 6509 then (bif Nat.ble i 6506 then (bif Nat.ble i 6504 then .room 2
 else (bif Nat.ble i 6505 then .room 2
 else .room 2))
 else (bif Nat.ble i 6507 then .room 2
 else (bif Nat.ble i 6508 then .room 2
 else .room 2)))
 else (bif Nat.ble i 6512 then (bif Nat.ble i 6510 then .room 2
 else (bif Nat.ble i 6511 then .room 2
 else .room 2))
 else (bif Nat.ble i 6513 then .room 2
 else (bif Nat.ble i 6514 then .room 2
 else .room 2))))
 else (bif Nat.ble i 6521 then (bif Nat.ble i 6518 then (bif Nat.ble i 6516 then .room 2
 else (bif Nat.ble i 6517 then .room 2
 else .room 2))
 else (bif Nat.ble i 6519 then .room 2
 else (bif Nat.ble i 6520 then .room 2
 else .double 3 0 false)))
 else (bif Nat.ble i 6524 then (bif Nat.ble i 6522 then .double 3 0 false
 else (bif Nat.ble i 6523 then .double 3 0 false
 else .double 3 0 false))
 else (bif Nat.ble i 6525 then .double 3 0 true
 else (bif Nat.ble i 6526 then .double 3 1 false
 else .double 3 1 false))))))

private def why384 (i : Nat) : Reason :=
 (bif Nat.ble i 6551 then (bif Nat.ble i 6539 then (bif Nat.ble i 6533 then (bif Nat.ble i 6530 then (bif Nat.ble i 6528 then .double 3 1 false
 else (bif Nat.ble i 6529 then .double 3 1 false
 else .double 3 1 false))
 else (bif Nat.ble i 6531 then .double 3 1 true
 else (bif Nat.ble i 6532 then .double 3 1 true
 else .double 3 2 false)))
 else (bif Nat.ble i 6536 then (bif Nat.ble i 6534 then .double 3 2 false
 else (bif Nat.ble i 6535 then .double 3 2 false
 else .double 3 2 false))
 else (bif Nat.ble i 6537 then .double 3 2 false
 else (bif Nat.ble i 6538 then .double 3 2 false
 else .double 3 2 true))))
 else (bif Nat.ble i 6545 then (bif Nat.ble i 6542 then (bif Nat.ble i 6540 then .double 3 2 true
 else (bif Nat.ble i 6541 then .double 3 2 true
 else .double 3 3 false))
 else (bif Nat.ble i 6543 then .double 3 3 false
 else (bif Nat.ble i 6544 then .double 3 3 false
 else .double 3 3 false)))
 else (bif Nat.ble i 6548 then (bif Nat.ble i 6546 then .double 3 3 false
 else (bif Nat.ble i 6547 then .double 3 3 false
 else .double 3 3 true))
 else (bif Nat.ble i 6549 then .double 3 3 true
 else (bif Nat.ble i 6550 then .double 3 3 true
 else .double 3 3 true)))))
 else (bif Nat.ble i 6563 then (bif Nat.ble i 6557 then (bif Nat.ble i 6554 then (bif Nat.ble i 6552 then .double 3 4 false
 else (bif Nat.ble i 6553 then .double 3 4 false
 else .double 3 4 false))
 else (bif Nat.ble i 6555 then .double 3 4 false
 else (bif Nat.ble i 6556 then .double 3 4 false
 else .double 3 4 false)))
 else (bif Nat.ble i 6560 then (bif Nat.ble i 6558 then .double 3 4 true
 else (bif Nat.ble i 6559 then .double 3 4 true
 else .double 3 4 true))
 else (bif Nat.ble i 6561 then .double 3 4 true
 else (bif Nat.ble i 6562 then .double 3 5 false
 else .double 3 5 false))))
 else (bif Nat.ble i 6569 then (bif Nat.ble i 6566 then (bif Nat.ble i 6564 then .double 3 5 false
 else (bif Nat.ble i 6565 then .double 3 5 false
 else .double 3 5 false))
 else (bif Nat.ble i 6567 then .double 3 5 false
 else (bif Nat.ble i 6568 then .double 3 5 true
 else .double 3 5 true)))
 else (bif Nat.ble i 6572 then (bif Nat.ble i 6570 then .double 3 5 true
 else (bif Nat.ble i 6571 then .double 3 5 true
 else .room 3))
 else (bif Nat.ble i 6573 then .room 3
 else (bif Nat.ble i 6574 then .room 3
 else .room 3))))))

private def why432 (i : Nat) : Reason :=
 (bif Nat.ble i 6599 then (bif Nat.ble i 6587 then (bif Nat.ble i 6581 then (bif Nat.ble i 6578 then (bif Nat.ble i 6576 then .room 3
 else (bif Nat.ble i 6577 then .room 3
 else .room 3))
 else (bif Nat.ble i 6579 then .room 3
 else (bif Nat.ble i 6580 then .room 3
 else .room 3)))
 else (bif Nat.ble i 6584 then (bif Nat.ble i 6582 then .room 3
 else (bif Nat.ble i 6583 then .room 3
 else .room 3))
 else (bif Nat.ble i 6585 then .room 3
 else (bif Nat.ble i 6586 then .room 3
 else .room 3))))
 else (bif Nat.ble i 6593 then (bif Nat.ble i 6590 then (bif Nat.ble i 6588 then .room 3
 else (bif Nat.ble i 6589 then .room 3
 else .room 3))
 else (bif Nat.ble i 6591 then .room 3
 else (bif Nat.ble i 6592 then .room 3
 else .room 3)))
 else (bif Nat.ble i 6596 then (bif Nat.ble i 6594 then .room 3
 else (bif Nat.ble i 6595 then .room 3
 else .room 3))
 else (bif Nat.ble i 6597 then .room 3
 else (bif Nat.ble i 6598 then .room 3
 else .room 3)))))
 else (bif Nat.ble i 6611 then (bif Nat.ble i 6605 then (bif Nat.ble i 6602 then (bif Nat.ble i 6600 then .room 3
 else (bif Nat.ble i 6601 then .room 3
 else .room 3))
 else (bif Nat.ble i 6603 then .room 3
 else (bif Nat.ble i 6604 then .room 3
 else .room 3)))
 else (bif Nat.ble i 6608 then (bif Nat.ble i 6606 then .room 3
 else (bif Nat.ble i 6607 then .room 3
 else .room 3))
 else (bif Nat.ble i 6609 then .room 3
 else (bif Nat.ble i 6610 then .room 3
 else .room 3))))
 else (bif Nat.ble i 6617 then (bif Nat.ble i 6614 then (bif Nat.ble i 6612 then .room 3
 else (bif Nat.ble i 6613 then .room 3
 else .room 3))
 else (bif Nat.ble i 6615 then .room 3
 else (bif Nat.ble i 6616 then .room 3
 else .room 3)))
 else (bif Nat.ble i 6620 then (bif Nat.ble i 6618 then .room 3
 else (bif Nat.ble i 6619 then .room 3
 else .room 3))
 else (bif Nat.ble i 6621 then .room 3
 else (bif Nat.ble i 6622 then .room 3
 else .room 3))))))

private def why480 (i : Nat) : Reason :=
 (bif Nat.ble i 6647 then (bif Nat.ble i 6635 then (bif Nat.ble i 6629 then (bif Nat.ble i 6626 then (bif Nat.ble i 6624 then .room 3
 else (bif Nat.ble i 6625 then .room 3
 else .room 3))
 else (bif Nat.ble i 6627 then .room 3
 else (bif Nat.ble i 6628 then .room 3
 else .room 3)))
 else (bif Nat.ble i 6632 then (bif Nat.ble i 6630 then .room 3
 else (bif Nat.ble i 6631 then .room 3
 else .room 3))
 else (bif Nat.ble i 6633 then .room 3
 else (bif Nat.ble i 6634 then .room 3
 else .room 3))))
 else (bif Nat.ble i 6641 then (bif Nat.ble i 6638 then (bif Nat.ble i 6636 then .room 3
 else (bif Nat.ble i 6637 then .room 3
 else .room 3))
 else (bif Nat.ble i 6639 then .room 3
 else (bif Nat.ble i 6640 then .room 3
 else .double 4 0 false)))
 else (bif Nat.ble i 6644 then (bif Nat.ble i 6642 then .double 4 0 false
 else (bif Nat.ble i 6643 then .double 4 0 false
 else .double 4 0 false))
 else (bif Nat.ble i 6645 then .double 4 0 false
 else (bif Nat.ble i 6646 then .double 4 0 true
 else .double 4 0 true)))))
 else (bif Nat.ble i 6659 then (bif Nat.ble i 6653 then (bif Nat.ble i 6650 then (bif Nat.ble i 6648 then .double 4 1 false
 else (bif Nat.ble i 6649 then .double 4 1 false
 else .double 4 1 false))
 else (bif Nat.ble i 6651 then .double 4 1 false
 else (bif Nat.ble i 6652 then .double 4 1 false
 else .double 4 1 true)))
 else (bif Nat.ble i 6656 then (bif Nat.ble i 6654 then .double 4 1 true
 else (bif Nat.ble i 6655 then .double 4 1 true
 else .double 4 2 false))
 else (bif Nat.ble i 6657 then .double 4 2 false
 else (bif Nat.ble i 6658 then .double 4 2 false
 else .double 4 2 false))))
 else (bif Nat.ble i 6665 then (bif Nat.ble i 6662 then (bif Nat.ble i 6660 then .double 4 2 false
 else (bif Nat.ble i 6661 then .double 4 2 true
 else .double 4 2 true))
 else (bif Nat.ble i 6663 then .double 4 2 true
 else (bif Nat.ble i 6664 then .double 4 3 false
 else .double 4 3 false)))
 else (bif Nat.ble i 6668 then (bif Nat.ble i 6666 then .double 4 3 false
 else (bif Nat.ble i 6667 then .double 4 3 false
 else .double 4 3 false))
 else (bif Nat.ble i 6669 then .double 4 3 false
 else (bif Nat.ble i 6670 then .double 4 3 true
 else .double 4 3 true))))))

private def why528 (i : Nat) : Reason :=
 (bif Nat.ble i 6695 then (bif Nat.ble i 6683 then (bif Nat.ble i 6677 then (bif Nat.ble i 6674 then (bif Nat.ble i 6672 then .double 4 3 true
 else (bif Nat.ble i 6673 then .double 4 3 true
 else .double 4 4 false))
 else (bif Nat.ble i 6675 then .double 4 4 false
 else (bif Nat.ble i 6676 then .double 4 4 false
 else .double 4 4 false)))
 else (bif Nat.ble i 6680 then (bif Nat.ble i 6678 then .double 4 4 false
 else (bif Nat.ble i 6679 then .double 4 4 false
 else .double 4 4 true))
 else (bif Nat.ble i 6681 then .double 4 4 true
 else (bif Nat.ble i 6682 then .double 4 4 true
 else .double 4 4 true))))
 else (bif Nat.ble i 6689 then (bif Nat.ble i 6686 then (bif Nat.ble i 6684 then .double 4 5 false
 else (bif Nat.ble i 6685 then .double 4 5 false
 else .double 4 5 false))
 else (bif Nat.ble i 6687 then .double 4 5 false
 else (bif Nat.ble i 6688 then .double 4 5 false
 else .double 4 5 false)))
 else (bif Nat.ble i 6692 then (bif Nat.ble i 6690 then .double 4 5 true
 else (bif Nat.ble i 6691 then .double 4 5 true
 else .double 4 5 true))
 else (bif Nat.ble i 6693 then .double 4 5 true
 else (bif Nat.ble i 6694 then .room 4
 else .room 4)))))
 else (bif Nat.ble i 6707 then (bif Nat.ble i 6701 then (bif Nat.ble i 6698 then (bif Nat.ble i 6696 then .room 4
 else (bif Nat.ble i 6697 then .room 4
 else .room 4))
 else (bif Nat.ble i 6699 then .room 4
 else (bif Nat.ble i 6700 then .room 4
 else .room 4)))
 else (bif Nat.ble i 6704 then (bif Nat.ble i 6702 then .room 4
 else (bif Nat.ble i 6703 then .room 4
 else .room 4))
 else (bif Nat.ble i 6705 then .room 4
 else (bif Nat.ble i 6706 then .room 4
 else .room 4))))
 else (bif Nat.ble i 6713 then (bif Nat.ble i 6710 then (bif Nat.ble i 6708 then .room 4
 else (bif Nat.ble i 6709 then .room 4
 else .room 4))
 else (bif Nat.ble i 6711 then .room 4
 else (bif Nat.ble i 6712 then .room 4
 else .room 4)))
 else (bif Nat.ble i 6716 then (bif Nat.ble i 6714 then .room 4
 else (bif Nat.ble i 6715 then .room 4
 else .room 4))
 else (bif Nat.ble i 6717 then .room 4
 else (bif Nat.ble i 6718 then .room 4
 else .room 4))))))

private def why576 (i : Nat) : Reason :=
 (bif Nat.ble i 6743 then (bif Nat.ble i 6731 then (bif Nat.ble i 6725 then (bif Nat.ble i 6722 then (bif Nat.ble i 6720 then .room 4
 else (bif Nat.ble i 6721 then .room 4
 else .room 4))
 else (bif Nat.ble i 6723 then .room 4
 else (bif Nat.ble i 6724 then .room 4
 else .room 4)))
 else (bif Nat.ble i 6728 then (bif Nat.ble i 6726 then .room 4
 else (bif Nat.ble i 6727 then .room 4
 else .room 4))
 else (bif Nat.ble i 6729 then .room 4
 else (bif Nat.ble i 6730 then .room 4
 else .room 4))))
 else (bif Nat.ble i 6737 then (bif Nat.ble i 6734 then (bif Nat.ble i 6732 then .room 4
 else (bif Nat.ble i 6733 then .room 4
 else .room 4))
 else (bif Nat.ble i 6735 then .room 4
 else (bif Nat.ble i 6736 then .room 4
 else .room 4)))
 else (bif Nat.ble i 6740 then (bif Nat.ble i 6738 then .room 4
 else (bif Nat.ble i 6739 then .room 4
 else .room 4))
 else (bif Nat.ble i 6741 then .room 4
 else (bif Nat.ble i 6742 then .room 4
 else .room 4)))))
 else (bif Nat.ble i 6755 then (bif Nat.ble i 6749 then (bif Nat.ble i 6746 then (bif Nat.ble i 6744 then .room 4
 else (bif Nat.ble i 6745 then .room 4
 else .room 4))
 else (bif Nat.ble i 6747 then .room 4
 else (bif Nat.ble i 6748 then .room 4
 else .room 4)))
 else (bif Nat.ble i 6752 then (bif Nat.ble i 6750 then .room 4
 else (bif Nat.ble i 6751 then .room 4
 else .room 4))
 else (bif Nat.ble i 6753 then .room 4
 else (bif Nat.ble i 6754 then .room 4
 else .room 4))))
 else (bif Nat.ble i 6761 then (bif Nat.ble i 6758 then (bif Nat.ble i 6756 then .room 4
 else (bif Nat.ble i 6757 then .room 4
 else .room 4))
 else (bif Nat.ble i 6759 then .order 5 6 0
 else (bif Nat.ble i 6760 then .order 5 6 1
 else .order 5 6 2)))
 else (bif Nat.ble i 6764 then (bif Nat.ble i 6762 then .order 6 7 0
 else (bif Nat.ble i 6763 then .order 6 7 1
 else .order 6 7 2))
 else (bif Nat.ble i 6765 then .order 6 7 2
 else (bif Nat.ble i 6766 then .order 7 8 0
 else .order 7 8 1))))))

private def why624 (i : Nat) : Reason :=
 (bif Nat.ble i 6791 then (bif Nat.ble i 6779 then (bif Nat.ble i 6773 then (bif Nat.ble i 6770 then (bif Nat.ble i 6768 then .order 9 10 0
 else (bif Nat.ble i 6769 then .order 9 10 1
 else .order 9 10 2))
 else (bif Nat.ble i 6771 then .order 9 10 3
 else (bif Nat.ble i 6772 then .order 9 10 4
 else .order 10 11 0)))
 else (bif Nat.ble i 6776 then (bif Nat.ble i 6774 then .order 10 11 1
 else (bif Nat.ble i 6775 then .order 10 11 2
 else .order 11 12 0))
 else (bif Nat.ble i 6777 then .order 13 14 0
 else (bif Nat.ble i 6778 then .order 13 14 1
 else .order 13 14 2))))
 else (bif Nat.ble i 6785 then (bif Nat.ble i 6782 then (bif Nat.ble i 6780 then .order 13 14 3
 else (bif Nat.ble i 6781 then .order 13 14 3
 else .order 13 14 4))
 else (bif Nat.ble i 6783 then .order 13 14 4
 else (bif Nat.ble i 6784 then .order 14 15 0
 else .order 14 15 1)))
 else (bif Nat.ble i 6788 then (bif Nat.ble i 6786 then .order 14 15 2
 else (bif Nat.ble i 6787 then .order 14 15 3
 else .order 15 16 0))
 else (bif Nat.ble i 6789 then .order 17 18 0
 else (bif Nat.ble i 6790 then .order 17 18 1
 else .order 17 18 2)))))
 else (bif Nat.ble i 6803 then (bif Nat.ble i 6797 then (bif Nat.ble i 6794 then (bif Nat.ble i 6792 then .order 17 18 2
 else (bif Nat.ble i 6793 then .order 17 18 3
 else .order 17 18 3))
 else (bif Nat.ble i 6795 then .order 17 18 3
 else (bif Nat.ble i 6796 then .order 17 18 4
 else .order 17 18 4)))
 else (bif Nat.ble i 6800 then (bif Nat.ble i 6798 then .order 17 18 4
 else (bif Nat.ble i 6799 then .order 18 19 0
 else .order 18 19 1))
 else (bif Nat.ble i 6801 then .order 18 19 2
 else (bif Nat.ble i 6802 then .order 18 19 3
 else .order 18 19 3))))
 else (bif Nat.ble i 6809 then (bif Nat.ble i 6806 then (bif Nat.ble i 6804 then .order 18 19 4
 else (bif Nat.ble i 6805 then .order 19 20 0
 else .order 19 20 1))
 else (bif Nat.ble i 6807 then .order 19 20 2
 else (bif Nat.ble i 6808 then .order 19 20 2
 else .order 19 20 3)))
 else (bif Nat.ble i 6812 then (bif Nat.ble i 6810 then .order 19 20 4
 else (bif Nat.ble i 6811 then .order 19 20 4
 else .order 19 20 4))
 else (bif Nat.ble i 6813 then .order 21 22 0
 else (bif Nat.ble i 6814 then .order 21 22 1
 else .order 21 22 2))))))

private def why672 (i : Nat) : Reason :=
 (bif Nat.ble i 6839 then (bif Nat.ble i 6827 then (bif Nat.ble i 6821 then (bif Nat.ble i 6818 then (bif Nat.ble i 6816 then .order 21 22 2
 else (bif Nat.ble i 6817 then .order 21 22 3
 else .order 21 22 4))
 else (bif Nat.ble i 6819 then .order 22 23 0
 else (bif Nat.ble i 6820 then .order 22 23 1
 else .order 22 23 1)))
 else (bif Nat.ble i 6824 then (bif Nat.ble i 6822 then .order 22 23 2
 else (bif Nat.ble i 6823 then .order 22 23 2
 else .order 22 23 3))
 else (bif Nat.ble i 6825 then .order 22 23 3
 else (bif Nat.ble i 6826 then .order 22 23 4
 else .order 22 23 4))))
 else (bif Nat.ble i 6833 then (bif Nat.ble i 6830 then (bif Nat.ble i 6828 then .order 22 23 4
 else (bif Nat.ble i 6829 then .order 22 23 4
 else .order 22 23 4))
 else (bif Nat.ble i 6831 then .order 23 24 0
 else (bif Nat.ble i 6832 then .order 23 24 1
 else .order 23 24 2)))
 else (bif Nat.ble i 6836 then (bif Nat.ble i 6834 then .order 23 24 2
 else (bif Nat.ble i 6835 then .order 23 24 3
 else .order 23 24 4))
 else (bif Nat.ble i 6837 then .order 23 24 4
 else (bif Nat.ble i 6838 then .order 23 24 4
 else .order 25 26 0)))))
 else (bif Nat.ble i 6851 then (bif Nat.ble i 6845 then (bif Nat.ble i 6842 then (bif Nat.ble i 6840 then .order 25 26 1
 else (bif Nat.ble i 6841 then .order 25 26 2
 else .order 25 26 2))
 else (bif Nat.ble i 6843 then .order 25 26 3
 else (bif Nat.ble i 6844 then .order 25 26 3
 else .order 25 26 3)))
 else (bif Nat.ble i 6848 then (bif Nat.ble i 6846 then .order 25 26 4
 else (bif Nat.ble i 6847 then .order 25 26 4
 else .order 25 26 4))
 else (bif Nat.ble i 6849 then .order 26 27 0
 else (bif Nat.ble i 6850 then .order 26 27 1
 else .order 26 27 1))))
 else (bif Nat.ble i 6857 then (bif Nat.ble i 6854 then (bif Nat.ble i 6852 then .order 26 27 2
 else (bif Nat.ble i 6853 then .order 26 27 2
 else .order 26 27 2))
 else (bif Nat.ble i 6855 then .order 26 27 3
 else (bif Nat.ble i 6856 then .order 26 27 3
 else .order 26 27 4)))
 else (bif Nat.ble i 6860 then (bif Nat.ble i 6858 then .order 26 27 4
 else (bif Nat.ble i 6859 then .order 26 27 4
 else .order 26 27 4))
 else (bif Nat.ble i 6861 then .order 27 28 0
 else (bif Nat.ble i 6862 then .order 27 28 1
 else .order 27 28 2))))))

private def why720 (i : Nat) : Reason :=
 (bif Nat.ble i 6887 then (bif Nat.ble i 6875 then (bif Nat.ble i 6869 then (bif Nat.ble i 6866 then (bif Nat.ble i 6864 then .order 27 28 2
 else (bif Nat.ble i 6865 then .order 27 28 3
 else .order 27 28 4))
 else (bif Nat.ble i 6867 then .order 27 28 4
 else (bif Nat.ble i 6868 then .order 27 28 4
 else .order 0 1 2)))
 else (bif Nat.ble i 6872 then (bif Nat.ble i 6870 then .order 0 1 3
 else (bif Nat.ble i 6871 then .order 0 1 4
 else .order 1 2 0))
 else (bif Nat.ble i 6873 then .order 1 2 3
 else (bif Nat.ble i 6874 then .order 1 2 4
 else .order 1 2 4))))
 else (bif Nat.ble i 6881 then (bif Nat.ble i 6878 then (bif Nat.ble i 6876 then .order 2 3 0
 else (bif Nat.ble i 6877 then .order 2 3 1
 else .order 2 3 1))
 else (bif Nat.ble i 6879 then .order 2 3 4
 else (bif Nat.ble i 6880 then .order 3 4 0
 else .order 3 4 1)))
 else (bif Nat.ble i 6884 then (bif Nat.ble i 6882 then .order 3 4 1
 else (bif Nat.ble i 6883 then .order 3 4 2
 else .order 3 4 2))
 else (bif Nat.ble i 6885 then .order 3 4 2
 else (bif Nat.ble i 6886 then .order 3 4 2
 else .order 29 30 0)))))
 else (bif Nat.ble i 6899 then (bif Nat.ble i 6893 then (bif Nat.ble i 6890 then (bif Nat.ble i 6888 then .order 29 30 1
 else (bif Nat.ble i 6889 then .order 29 30 2
 else .order 29 30 3))
 else (bif Nat.ble i 6891 then .order 29 30 3
 else (bif Nat.ble i 6892 then .order 29 30 4
 else .order 29 30 4)))
 else (bif Nat.ble i 6896 then (bif Nat.ble i 6894 then .order 29 30 4
 else (bif Nat.ble i 6895 then .order 29 30 4
 else .order 30 31 0))
 else (bif Nat.ble i 6897 then .order 30 31 1
 else (bif Nat.ble i 6898 then .order 30 31 2
 else .order 30 31 2))))
 else (bif Nat.ble i 6905 then (bif Nat.ble i 6902 then (bif Nat.ble i 6900 then .order 30 31 3
 else (bif Nat.ble i 6901 then .order 30 31 3
 else .order 30 31 3))
 else (bif Nat.ble i 6903 then .order 30 31 3
 else (bif Nat.ble i 6904 then .order 30 31 4
 else .order 30 31 4)))
 else (bif Nat.ble i 6908 then (bif Nat.ble i 6906 then .order 30 31 4
 else (bif Nat.ble i 6907 then .order 30 31 4
 else .order 30 31 4))
 else (bif Nat.ble i 6909 then .order 30 31 4
 else (bif Nat.ble i 6910 then .order 30 31 4
 else .order 30 31 4))))))

private def why768 (i : Nat) : Reason :=
 (bif Nat.ble i 6935 then (bif Nat.ble i 6923 then (bif Nat.ble i 6917 then (bif Nat.ble i 6914 then (bif Nat.ble i 6912 then .order 31 32 0
 else (bif Nat.ble i 6913 then .order 31 32 1
 else .order 31 32 2))
 else (bif Nat.ble i 6915 then .order 31 32 2
 else (bif Nat.ble i 6916 then .order 31 32 3
 else .order 31 32 3)))
 else (bif Nat.ble i 6920 then (bif Nat.ble i 6918 then .order 31 32 3
 else (bif Nat.ble i 6919 then .order 31 32 3
 else .order 31 32 4))
 else (bif Nat.ble i 6921 then .order 31 32 4
 else (bif Nat.ble i 6922 then .order 31 32 4
 else .order 31 32 4))))
 else (bif Nat.ble i 6929 then (bif Nat.ble i 6926 then (bif Nat.ble i 6924 then .order 31 32 4
 else (bif Nat.ble i 6925 then .order 31 32 4
 else .order 32 33 0))
 else (bif Nat.ble i 6927 then .order 32 33 1
 else (bif Nat.ble i 6928 then .order 32 33 1
 else .order 32 33 2)))
 else (bif Nat.ble i 6932 then (bif Nat.ble i 6930 then .order 32 33 2
 else (bif Nat.ble i 6931 then .order 32 33 2
 else .order 32 33 2))
 else (bif Nat.ble i 6933 then .order 32 33 3
 else (bif Nat.ble i 6934 then .order 32 33 3
 else .order 32 33 3)))))
 else (bif Nat.ble i 6947 then (bif Nat.ble i 6941 then (bif Nat.ble i 6938 then (bif Nat.ble i 6936 then .order 32 33 3
 else (bif Nat.ble i 6937 then .order 32 33 3
 else .order 32 33 4))
 else (bif Nat.ble i 6939 then .order 32 33 4
 else (bif Nat.ble i 6940 then .order 32 33 4
 else .order 32 33 4)))
 else (bif Nat.ble i 6944 then (bif Nat.ble i 6942 then .order 32 33 4
 else (bif Nat.ble i 6943 then .order 32 33 4
 else .order 32 33 4))
 else (bif Nat.ble i 6945 then .order 32 33 4
 else (bif Nat.ble i 6946 then .order 33 34 0
 else .order 33 34 1))))
 else (bif Nat.ble i 6953 then (bif Nat.ble i 6950 then (bif Nat.ble i 6948 then .order 33 34 1
 else (bif Nat.ble i 6949 then .order 33 34 2
 else .order 33 34 2))
 else (bif Nat.ble i 6951 then .order 33 34 2
 else (bif Nat.ble i 6952 then .order 33 34 2
 else .order 33 34 3)))
 else (bif Nat.ble i 6956 then (bif Nat.ble i 6954 then .order 33 34 3
 else (bif Nat.ble i 6955 then .order 33 34 3
 else .order 33 34 3))
 else (bif Nat.ble i 6957 then .order 33 34 4
 else (bif Nat.ble i 6958 then .order 33 34 4
 else .order 33 34 4))))))

private def why816 (_i : Nat) : Reason :=
 .order 33 34 4

private def why (i : Nat) : Reason :=
 (bif Nat.ble i 6575 then (bif Nat.ble i 6335 then (bif Nat.ble i 6239 then (bif Nat.ble i 6191 then why0 i
 else why48 i)
 else (bif Nat.ble i 6287 then why96 i
 else why144 i))
 else (bif Nat.ble i 6431 then (bif Nat.ble i 6383 then why192 i
 else why240 i)
 else (bif Nat.ble i 6479 then why288 i
 else (bif Nat.ble i 6527 then why336 i
 else why384 i))))
 else (bif Nat.ble i 6767 then (bif Nat.ble i 6671 then (bif Nat.ble i 6623 then why432 i
 else why480 i)
 else (bif Nat.ble i 6719 then why528 i
 else why576 i))
 else (bif Nat.ble i 6863 then (bif Nat.ble i 6815 then why624 i
 else why672 i)
 else (bif Nat.ble i 6911 then why720 i
 else (bif Nat.ble i 6959 then why768 i
 else why816 i)))))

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
private theorem stepOk6944 : interval step 6944 6961 = true := by decide +kernel
private theorem stepAll : interval step 6144 6961 = true :=
  (intervals (intervals (intervals (intervals stepOk6144 (intervals stepOk6176 stepOk6208)) (intervals stepOk6240 (intervals stepOk6272 stepOk6304))) (intervals (intervals stepOk6336 (intervals stepOk6368 stepOk6400)) (intervals (intervals stepOk6432 stepOk6464) (intervals stepOk6496 stepOk6528)))) (intervals (intervals (intervals stepOk6560 (intervals stepOk6592 stepOk6624)) (intervals stepOk6656 (intervals stepOk6688 stepOk6720))) (intervals (intervals stepOk6752 (intervals stepOk6784 stepOk6816)) (intervals (intervals stepOk6848 stepOk6880) (intervals stepOk6912 stepOk6944)))))

theorem valid {p : Nat → Bool} (d : Model p)
    (prior : ∀ i, i < 6144 → Holds (fun v => p v = true) (fact i)) :
    ∀ i, i < 6961 → Holds (fun v => p v = true) (fact i) := by
  intro i hi
  by_cases early : i < 6144
  · exact prior i early
  exact d.sound (List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega)))

end Erdos151.Order67.Master.Priv.Six.Data.Input3
